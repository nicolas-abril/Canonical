//! Usage counting, for problems from languages whose binders carry a quantity
//! (linear and erased variables).
//!
//! A `Decl` has a `quantity`: how often the variable it declares may be used
//! where uses count. As a parameter of a symbol's type, the same quantity
//! says whether the argument in that position counts: an argument of an
//! `ERASED` parameter is dead, and nothing inside it is a use.
//!
//! A position of the term is live when no argument on the path to it from the
//! root is dead. A variable is used once by each live position it heads.
//! An `ERASED` variable admits no use and a `LINEAR` one at most one; nothing
//! scales a use, so a live position is live once.
//!
//! Refining a metavariable only adds uses, so a partial term that already
//! breaks a quantity has no completion, and `admits` refuses the assignment
//! that would break one. Where the declarations do not say whether a position
//! counts, no use is assumed, so nothing is refused on a guess. With no
//! restricted quantity in the problem (`ACTIVE` unset) nothing is checked.

use crate::core::*;
use crate::memory::W;
use std::sync::atomic::{AtomicBool, Ordering};

pub const ERASED: u8 = 0;
pub const LINEAR: u8 = 1;
pub const MANY: u8 = 2;

/// Whether the problem at hand restricts any quantity.
pub static ACTIVE: AtomicBool = AtomicBool::new(false);

/// A variable: the entry that binds it and its position among the entry's params.
type Variable = (u64, usize);

/// Whether the argument `i` of a symbol declared by `decl` counts, if the declaration says.
fn counts(decl: &Decl, i: usize) -> Option<bool> {
    let param = &decl.typ.as_ref()?.borrow().bindings.borrow().params;
    Some(param.get(i)?.borrow().quantity != ERASED)
}

/// Whether `meta` is at a live position of the term it is part of.
/// A position the declarations do not describe is not known to be live.
fn live(meta: &W<Meta>) -> bool {
    let mut curr = meta.clone();
    while let Some(parent) = curr.borrow().parent.clone() {
        let counted = parent.borrow().assignment.as_ref().and_then(|assn|
            assn.args.iter().position(|arg| curr.points_to(arg)).and_then(|i| counts(assn.decl.borrow(), i)));
        if counted != Some(true) { return false }
        curr = parent;
    }
    true
}

/// Whether a position below `meta` that is known to be live uses one of `targets`.
fn occurs(meta: &W<Meta>, targets: &[Variable]) -> bool {
    let Some(assn) = &meta.borrow().assignment else { return false };
    let entry = meta.borrow().gamma.sub_es(assn.head.0).linked.unwrap().borrow().node.entry.params_id;
    if let Index::Param(i) = assn.head.1 {
        if targets.contains(&(entry, i)) { return true }
    }
    let decl = assn.decl.borrow();
    if decl.uses.iter().any(|&j| targets.contains(&(entry, j))) { return true }
    assn.args.iter().enumerate().any(|(i, arg)| counts(decl, i) == Some(true) && occurs(&arg.downgrade(), targets))
}

/// Whether assigning `head`, bound at `curr`, to `meta` keeps every quantity.
pub fn admits(head: DeBruijnIndex, curr: &W<Linked>, meta: &W<Meta>) -> bool {
    if !ACTIVE.load(Ordering::Relaxed) { return true }
    let node = &curr.borrow().node;
    let Some(context) = node.entry.context.as_ref() else { return true };
    let bindings = context.0.borrow().typ.as_ref().unwrap().borrow().bindings.borrow();
    let decl = bindings[head.1].borrow();
    let own = matches!(head.1, Index::Param(_)) && decl.quantity != MANY;
    if !own && decl.uses.is_empty() { return true }
    if !live(meta) { return true }

    // The restricted variables this use consumes: the head itself, and the ones a use of it uses.
    let entry = node.entry.params_id;
    let mut targets: Vec<Variable> = Vec::new();
    if let (true, Index::Param(i)) = (own, head.1) {
        if decl.quantity == ERASED { return false }
        targets.push((entry, i));
    }
    for &j in &decl.uses {
        match bindings.params[j].borrow().quantity {
            MANY => {}
            ERASED => return false,
            _ => {
                if targets.contains(&(entry, j)) { return false }
                targets.push((entry, j));
            }
        }
    }
    if targets.is_empty() { return true }

    let mut root = meta.clone();
    while let Some(parent) = root.borrow().parent.clone() { root = parent }
    !occurs(&root, &targets)
}

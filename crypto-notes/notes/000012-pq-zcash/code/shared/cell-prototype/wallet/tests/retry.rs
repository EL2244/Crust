#![cfg(not(feature = "crates"))]
use wallet::{prim::OFF, retry::*};
fn twice(ev: usize, log: bool, off: &[&str]) -> usize { OFF.set(off.iter().map(|x| x.to_string()).collect()); (0..40).filter_map(|s| trial(s, ev, log, true)).map(|x| x[3]).sum() }
/// With the log, no case pays twice except 1 (restore, mempool unread) and 5 (clone before the approval), where the host has no entry for the first payment. cases.out has their rates.
#[test] fn cases() { for ev in (0..EV.len()).filter(|e| ![1, 5].contains(e)) { assert_eq!(twice(ev, true, &[]), 0, "{}", EV[ev]); } assert!(twice(1, true, &[]) > 0 && twice(0, false, &[]) > 0 && twice(3, true, &["ask.pend", "ask.un.pend", "ask.seen"]) > 0); }
fn viol(off: &str) -> usize { walks(10, &[off.into()]).iter().flatten().filter(|x| x.0.starts_with("viol")).map(|x| x.1).sum() }
#[test] fn histories() { assert_eq!(viol(""), 0); for m in ["tie.wait", "nodel", "prove.left"] { assert!(viol(m) > 0, "{m}"); } }

//! Steps of the forger, for the cases of in_forger.rs.
use sylvanite_core::params::HW;
use crate::act::Msg;
use crate::cosim::walk::put_act;
use crate::forger::{step, ForgerPhase};
use alloc::vec::Vec;
use sylvanite_core::params_ctx::Ctx;

pub fn go(cx: &Ctx, p: ForgerPhase, op: u8, msg: Msg, out: &mut Vec<u64>) -> ForgerPhase {
    let (q, a) = step(cx, 3, p, op, msg, alloc::vec![op as u64; HW]);
    put_act(&a, out);
    q
}

/// A call and n more steps, each with the answer ans.
pub fn more(cx: &Ctx, p: ForgerPhase, op: u8, msg: Msg, ans: Msg, n: usize, out: &mut Vec<u64>) -> ForgerPhase {
    let mut q = go(cx, p, op, msg, out);
    let mut i = 0;
    while i < n {
        q = go(cx, q, 0, ans.clone(), out);
        i += 1;
    }
    q
}

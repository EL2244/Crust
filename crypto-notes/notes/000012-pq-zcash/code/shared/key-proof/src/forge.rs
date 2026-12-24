//! For tests: attempts to pass Chk without the secret. Each one meets all tests of Chk but one.
use crate::field::*;
use crate::format::*;
use crate::hash::*;
use crate::joint::*;
use crate::prove::*;
use crate::text::Check;
use crate::verify::*;

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Forgery {
    /// an honest run on a false trace
    Plain,
    /// the last message is changed so that the sum holds, and the true columns are shown
    LastMessage,
    /// the same, with the columns that the messages determine
    DerivedColumns,
    /// the claim on the weights is false
    Weights,
    /// and a false root hides that
    Root,
}

impl Forgery {
    pub const ALL: [Forgery; 5] =
        [Forgery::Plain, Forgery::LastMessage, Forgery::DerivedColumns, Forgery::Weights, Forgery::Root];
    /// the test that stops it
    pub fn stopped_by(self, slot: usize) -> Check {
        [Check::Sum, Check::Columns, Check::Cap, Check::Weights, Check::Roots][self as usize](slot)
    }
}

/// The values of Chk's variables, with a forgery on (u, f) in the given slot. seed varies the trace and the masks.
pub fn forge(fmt: &Format, how: Forgery, f: &Word, u: &Word, seed: u64, mut proofs: Vec<Parsed>, slot: usize) -> Vec<u64> {
    let (s, nw) = (&fmt.shape, fmt.program.nw);
    let mut x = fmt.program.trace(&fmt.chain, &[[seed; 4], [1; 4]], &[2; 4]);
    x[nw..nw + 4].copy_from_slice(u);
    let table = Table::new(fmt, &x, &[[seed; 4], [3; 4]], &[4; 4]);
    let run = |tamper: crate::prove::Tamper| parse(fmt, f, u, &prove_tampered(fmt, &x, f, &table, tamper).unwrap()).unwrap();
    let mut bad = run(&mut |_, _| false);
    let c = bad.coins.clone();
    let symbols = c.symbol_weights(&bad.mu);
    let gap = bad.claim + c.be * dot(&c.over_rows(s, &symbols), bad.data(s));
    if matches!(how, Forgery::LastMessage | Forgery::DerivedColumns) {
        let pads = c.pads(s);
        let weight = c.be * c.over_rows(s, &c.data_weights(s, &symbols, &pads))[0] + c.pad_row(s, &pads)[0];
        let last = s.messages().len() - 1;
        bad = run(&mut |j, m| {
            m[if j == last { s.h() } else { 0 }] += if j == last { gap * weight.inv() } else { E::ZERO };
            false
        });
        if how == Forgery::LastMessage {
            let columns = table.columns(s);
            bad.columns = bad.positions.iter().map(|&i| columns[i]).collect();
        }
    }
    let data = bad.data(s).to_vec();
    proofs[slot] = bad;
    // after six rounds the running value is off by the gap times the coins, and a false value v makes up for it
    let mut lie = E::ZERO;
    let mut tamper = |coins: &[E], m: &mut [Vec<E>]| {
        if coins.len() == 6 && matches!(how, Forgery::Weights | Forgery::Root) {
            lie = coins.iter().fold(gap, |g, &r| g * r) * (c.be * dot(&eq(coins), &data)).inv();
            m[slot][0] += lie;
        }
        false
    };
    let mut a = advice_tampered(fmt, &proofs, &mut tamper).unwrap();
    if how == Forgery::Root {
        a.roots[slot].0[0] += lie * a.coins[12].inv();
    }
    assignment(&proofs, &a)
}

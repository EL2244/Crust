//! Sample payments with real wallet proofs, for tests and benchmarks.
use crate::trees::Target;
use authority::{chain::Prover, sample::*, Wallet};
use base::{bytes, words, Dg, Rng};
use mldsa::MlDsa;
use rayon::prelude::*;
use std::sync::Arc;
use step::{Coins, Object, Registry};

#[derive(Clone)]
pub struct Payment { pub txid: Dg, pub values: Vec<Object>, pub authority: Object }
pub fn target(p: &[Payment]) -> Target { Target::sorted(p.iter().map(|p| (bytes(&p.txid), p.values.iter().map(|o| o.root).collect(), p.authority.root)).collect()) }

/// n payments of c cells, each from its own single account.
pub fn sealed(r: &Registry, w: &Wallet, n: usize, c: usize) -> Vec<Payment> {
    let prover = std::sync::OnceLock::new();
    stored(r, n, c, |i| {
        let (mut g, coins) = (Rng::new(1000 * i as u64 + c as u64), Coins::default());
        let a = Account::new(&w.auth, &mut g, 1, 1);
        let cells = values::sample::cells(&w.value, &mut g, &vec![[a.pol(); 2]; c], 7);
        let s = subject(&mut g, &cells);
        let m = masked(&w.auth, &s, &cells, &(0..c).collect::<Vec<_>>(), 0, &[(&a, &[0])]);
        let values = cells.iter().map(|x| r.step(authority::P, 0, &[], x, &coins).unwrap()).collect();
        Payment { txid: g.dg(), values, authority: prover.get_or_init(|| Prover::new(r, w.auth)).prove(&s, &[m], &coins).unwrap() }
    })
}
/// Payment i is made once for each registry and kept in the folder that the variable PAYMENTS names, if it is set.
pub fn stored(r: &Registry, n: usize, c: usize, make: impl Fn(usize) -> Payment + Sync) -> Vec<Payment> {
    let dir = std::env::var("PAYMENTS").ok();
    let pool = rayon::ThreadPoolBuilder::new().num_threads(std::env::var("MAKERS").map_or(0, |x| x.parse().unwrap())).build().unwrap();
    pool.install(|| (0..n).into_par_iter().map(|i| {
        let Some(file) = dir.as_ref().map(|d| format!("{d}/{:016x}-{c}-{i}", r.reg[0])) else { return make(i) };
        if let Ok(b) = std::fs::read(&file) {
            let mut rest = &b[32..];
            let mut objects: Vec<Object> = (0..=c).map(|_| {
                let (root, n) = (words(&rest[..32]).try_into().unwrap(), r.size(rest[32] as usize));
                let o = r.decode(&rest[32..32 + n], &root).unwrap(); rest = &rest[32 + n..]; o }).collect();
            return Payment { txid: words(&b[..32]).try_into().unwrap(), authority: objects.pop().unwrap(), values: objects };
        }
        let p = make(i);
        let body: Vec<u8> = p.values.iter().chain([&p.authority]).flat_map(|o| [bytes(&o.root), o.encode()].concat()).collect();
        std::fs::write(format!("{file}.new"), [bytes(&p.txid), body].concat()).and_then(|_| std::fs::rename(format!("{file}.new"), &file)).unwrap();
        p
    }).collect())
}

/// The wallet circuits of the standard-parts design: P, and A with r checks of ML-DSA-87.
pub fn standard_wallet(shape_p: &str, r: usize, shape_a: &str) -> (Vec<step::Entry>, Arc<MlDsa>) {
    let w = Wallet { value: values::value::Params::standard(15), shape_p: shape_p.into(), ..Wallet::new(15, values::signature::Scheme::Ap) };
    let (a, s) = mldsa::entry(flat::ID, mldsa::Ring::Product, r, shape_a);
    (vec![w.entry_p(), a], s)
}
/// n payments of c cells, each from its own single account.
pub fn standard(r: &Registry, s: &MlDsa, n: usize, c: usize) -> Vec<Payment> {
    use flat::{sample, Form, Opening};
    let (vp, form) = (values::value::Params::standard(15), Form::standard(s.r));
    stored(r, n, c, |i| {
        let (mut g, coins) = (Rng::new(1000 * i as u64 + c as u64), Coins::default());
        let a = sample::Account::new(vp.suite, s, &mut g, 1, 1);
        let cells = values::sample::cells(&vp, &mut g, &vec![[a.policy.pol; 2]; c], 7);
        let p = sample::Payment { m: [g.dg(), g.dg(), g.dg()], rk: cells.iter().map(|w| w.fact.rk).collect(),
            cells: cells.iter().map(|w| Some(Opening { pol: [a.policy.pol; 2], mask: w.rk_mask })).collect() };
        let w = p.assemble(&form, s, &[a.sign(s, 0, &p.m, 0, p.all())]).ok().unwrap();
        let values = cells.iter().map(|x| r.step(authority::P, 0, &[], x, &coins).unwrap()).collect();
        Payment { txid: g.dg(), values, authority: r.step(flat::ID, 0, &[], &w, &coins).unwrap() }
    })
}

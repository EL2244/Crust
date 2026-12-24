//! Changes to proofs: after the fact, and by a prover that continues from the new challenges.
use crate::copy;
use prover::{circuit::*, prove::*, verify::verify};
use proving::bridge::Second;
use rayon::prelude::*;
use reference::verify::Options;

/// Changes each word in turn, of those that the stride selects. Returns how many were tried, and how many each verifier accepted.
pub fn flips(c: &Circuit, second: &Second, x: &[u64; 8], proof: &[u64], stride: usize) -> [usize; 3] {
    let words: Vec<usize> = (0..proof.len() + 7).step_by(stride).collect();
    let passed: Vec<[bool; 2]> = words.par_iter().map(|&i| {
        let (mut p, mut y) = (proof.to_vec(), *x);
        // the rank stays among those that have keys
        if i < p.len() { p[i] ^= 1 << (7 * i % 64) } else { y[1 + i - p.len()] ^= 1 }
        [verify(c, &y, &p).0, second.accepts(&y, &p)]
    }).collect();
    [words.len(), passed.iter().filter(|p| p[0]).count(), passed.iter().filter(|p| p[1]).count()]
}

/// The proof of a prover that changes absorbed word i and goes on honestly from the challenges that follow.
/// It grinds again if the message ends in a nonce.
pub fn altered(c: &Circuit, w: &Witness, honest: &[u64], messages: &[(usize, usize)], ground: &[(usize, u32)], i: usize) -> Option<Vec<u64>> {
    let &(from, to) = messages.iter().find(|m| m.0 <= i && i < m.1)?;
    let mut prefix = honest[..to].to_vec();
    prefix[i] ^= 1 << (7 * i % 64);
    if let Some(&(_, bits)) = ground.iter().find(|g| g.0 == to) {
        let (mut cx, mut tr) = oracle(c, &c.vk, w.x[6]);
        tr.fresh(&mut cx, &w.x);
        for m in messages.iter().take_while(|m| m.0 < from) { tr.fresh(&mut cx, &prefix[m.0..m.1]); }
        let least = if i == to - 1 { honest[i] + 1 } else { 0 };
        prefix[to - 1] = tr.grind_from(&prefix[from..to - 1], bits, least)?;
    }
    let mut p = prove_dbg(c, &c.vk, copy(w), &[1; 4], false, &mut Dbg { replay: prefix.clone(), force: true, ..Default::default() })?;
    p[from..to].copy_from_slice(&prefix[from..]);
    Some(p)
}
#[derive(Default, Debug)]
pub struct Adaptive { pub tried: usize, pub first: usize, pub second: usize, pub nonces: usize, pub nonces_accepted: usize, pub without: Vec<(&'static str, usize)> }
/// Every absorbed word that the stride selects. A later nonce that passes the grinding test gives another valid proof,
/// and is counted apart. For each check of the second verifier, the count of proofs that pass once it is left out.
pub fn adaptive(c: &Circuit, second: &Second, w: &Witness, stride: usize) -> Adaptive {
    let honest = prove_dbg(c, &c.vk, copy(w), &[1; 4], false, &mut Dbg::default()).unwrap();
    let run = second.summed(&w.x, &honest, &Options::default());
    assert!(run.accepts());
    let ends = run.absorbed.windows(2).filter(|m| m[0].1 < m[1].0).map(|m| m[0].1);
    let ground: Vec<(usize, u32)> = ends.zip(&c.sh.lv).map(|(e, v)| (e, v.g)).collect();
    let is_nonce = |i: usize| ground.iter().any(|g| g.0 == i + 1);
    let words: Vec<usize> = run.absorbed.iter().flat_map(|m| m.0..m.1).filter(|i| i % stride == 0 || is_nonce(*i)).collect();
    let checks = ["roots", "pin", "closing"];
    let seen: Vec<(bool, bool, bool, Vec<bool>)> = words.par_iter().map(|&i| {
        let p = altered(c, w, &honest, &run.absorbed, &ground, i).unwrap();
        let r = second.summed(&w.x, &p, &Options::default());
        (is_nonce(i), verify(c, &w.x, &p).0, r.accepts(), checks.iter().map(|k| r.accepts_without(&[k])).collect())
    }).collect();
    let count = |f: &dyn Fn(&(bool, bool, bool, Vec<bool>)) -> bool| seen.iter().filter(|s| f(s)).count();
    Adaptive { tried: count(&|s| !s.0), first: count(&|s| !s.0 && s.1), second: count(&|s| !s.0 && s.2), nonces: count(&|s| s.0),
        nonces_accepted: count(&|s| s.0 && s.1 && s.2), without: checks.iter().enumerate().map(|(k, n)| (*n, count(&|s| !s.0 && s.3[k]))).collect() }
}

/// Proofs that fail one test only: a nonce that does not pass at each level, and, in a pinned shape, a last vector that
/// meets a false claim and disagrees with g2.
pub fn spoiled(c: &Circuit, second: &Second, w: &Witness) -> Vec<([u64; 8], Vec<u64>)> {
    let prove = |w: &Witness, d: &mut Dbg| prove_dbg(c, &c.vk, copy(w), &[1; 4], false, d).unwrap();
    let honest = prove(w, &mut Dbg::default());
    let messages = second.summed(&w.x, &honest, &Options::default()).absorbed;
    let mut bad: Vec<_> = messages.windows(2).filter(|m| m[0].1 < m[1].0).map(|m| {
        let mut prefix = honest[..m[0].1].to_vec();
        prefix[m[0].1 - 1] += 1;
        let mut p = prove(w, &mut Dbg { replay: prefix.clone(), ..Default::default() });
        p[m[0].1 - 1] = prefix[m[0].1 - 1];
        (w.x, p)
    }).collect();
    if c.sh.pin.is_some() {
        let mut other = copy(w);
        other.x[1] ^= 1;
        let p = prove(&other, &mut Dbg::default());
        let mut n = Cx::native();
        let (key, x) = (n.cd(&c.vk), std::array::from_fn(|i| n.ck(other.x[i + 1])));
        prover::verify::verify_in(&mut n, c, key, &x, &p);
        bad.push((other.x, prove(&other, &mut Dbg { cheat: (2, n.mark), ..Default::default() })));
    }
    bad
}

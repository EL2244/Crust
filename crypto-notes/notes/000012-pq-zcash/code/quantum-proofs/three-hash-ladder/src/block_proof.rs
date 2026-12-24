//! The one-layer seal over the ladder's wallet proofs. Its circuit evaluates BLAKE3, and its oracle is SHA-256.
use crate::{bench::Case, format::keys_are_distinct};
use base::{Dg, Rng};
use seal::seal::{Lane, Rules};
use seal::{layout::Layout, sample::search, sealer::*};

/// The rules for 8 * a * 2^g value proofs and, if there is a second case, as many authority proofs.
/// Both formats take one circuit digest, so their shapes must give them different keys. The shape of the seal has the least log(bytes) + weight log(time).
pub fn rules(value: &mut Case, mut authority: Option<&mut Case>, g: usize, a: usize, weight: f64) -> Rules {
    if let Some(x) = &mut authority {
        x.format.reg = prover::hash::plain(&[value.format.circuit.vk, x.format.circuit.vk].concat());
        value.format.reg = x.format.reg;
        assert!(keys_are_distinct(&[&value.format, &x.format]), "rule L3");
    }
    let a = [a, a * authority.is_some() as usize];
    let lanes = [&*value, authority.map_or(&*value, |x| x)]
        .map(|x| Lane::direct(&x.format.circuit));
    let p = lanes.each_ref().map(|l| &l.program);
    let layout = Layout { g, a, c: p.map(|p| p.tiles()), h: p.map(|p| p.quarters()) };
    let format = search(g, a, 4, false, &layout, weight);
    Rules::new(value.format.reg, values::NET, 1, lanes, &[(format, 256)])
}
/// n proofs of the case, of which at most eight differ.
pub fn proofs(x: &Case, n: usize, r: &mut Rng) -> Vec<(Dg, Vec<u64>)> {
    let few: Vec<_> = (0..n.min(8)).map(|_| x.prove(r)).collect();
    few.iter().cycle().take(n).cloned().collect()
}
/// The work that is done as each proof arrives.
pub fn receive(r: &Rules, lane: usize, proofs: &[(Dg, Vec<u64>)]) -> Vec<Ready> {
    proofs.iter().map(|x| ready(r, lane, &x.0, &x.1)).collect()
}
pub fn seal(s: &mut Sealer, lists: &[Vec<Ready>; 2]) -> Vec<u8> {
    let refs = lists.each_ref().map(|v| v.iter().collect::<Vec<_>>());
    s.seal([&refs[0], &refs[1]], &[1; 32])
}
pub fn check(r: &Rules, seal: &[u8], lists: &[Vec<Ready>; 2]) -> bool {
    let facts = lists.each_ref().map(|v| v.iter().map(|x| x.fact).collect::<Vec<_>>());
    r.check(seal, [&facts[0], &facts[1]])
}

//! PK: the base's relation P on H_g, with the digest d as public input.
use crate::format::*;
use crate::hash::{self, SHAKE};
use base::{val, with_hash, Dg, Rng};
use prover::circuit::*;
use values::value::{relation, Params, Witness};
use values::{sample, Suite};

pub const ID: u64 = 8;

/// Rule L2: the suite whose expansions and constants are BLAKE2b-512. The base's 48 binary levels are 24 here.
pub const PARAMS: Params = Params { suite: Suite::Standard, d: 15, trapdoor: None };

pub fn circuit(c: &mut Cx, w: &Witness) -> Dg {
    let d = with_hash(&SHAKE, || relation(c, &PARAMS, w).digest);
    publish(c, &d);
    val(&d)
}
pub fn format(shape: &Shape) -> Format {
    Format::new(shape, ID, |c| {
        circuit(c, &Witness::default());
    })
}
/// The digest d of a cell's public values.
pub fn digest(w: &Witness) -> Dg {
    with_hash(&SHAKE, || w.fact.digest())
}
/// Evaluates every constraint without proving. Err names the checks that fail.
pub fn check(w: &Witness) -> Result<Dg, Vec<&'static str>> {
    with_hash(&SHAKE, || values::value::check(&PARAMS, w))
}

/// The base's sample transaction, with its inputs at random places in one 4-ary tree.
pub fn cells(r: &mut Rng, policies: &[[Dg; 2]], out: u64) -> Vec<Witness> {
    with_hash(&SHAKE, || {
        let mut v = sample::cells(&PARAMS, r, policies, out);
        // (value, indices of the inputs below it)
        let mut row: Vec<(Dg, Vec<usize>)> = v.iter().flat_map(|w| &w.input).enumerate()
            .map(|(i, x)| (x.leaf(PARAMS.suite), vec![i])).collect();
        let mut path = vec![vec![]; row.len()];
        for l in 0..hash::LEVELS {
            // the lower levels hold one known child, and the upper ones join two
            row = row.chunks(if l < hash::LEVELS / 2 { 1 } else { 2 }).map(|known| {
                let (mut m, p) = ([r.dg(), r.dg(), r.dg(), r.dg()], r.below(4) as usize);
                let at = [p, (p + 1 + r.below(3) as usize) % 4];
                known.iter().zip(at).for_each(|(k, q)| m[q] = k.0);
                for (k, q) in known.iter().zip(at) {
                    for &i in &k.1 {
                        path[i].extend((0..4).filter(|&s| s != q).map(|s| (q as u8, m[s])));
                    }
                }
                (hash::node(&m), known.iter().flat_map(|k| k.1.clone()).collect())
            }).collect();
        }
        for (i, w) in v.iter_mut().enumerate() {
            w.fact.root = row[0].0;
            (0..2).for_each(|j| w.input[j].path = path[2 * i + j].clone());
        }
        v
    })
}

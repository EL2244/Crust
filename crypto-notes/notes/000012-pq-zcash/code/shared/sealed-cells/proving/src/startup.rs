//! Start-up tests that rest on the second verifier: shapes, evaluators of the matrices, and stored proofs changed at
//! places that only one test reads.
use crate::bridge::*;
use base::need;
use prover::{circuit::*, hash::prg, verify::verify_in};
use rayon::prelude::*;
use reference::{field::F, verify::*};
use step::{Object, Registry};

/// No glue entry reads the zone of a hiding shape.
pub fn zone_is_free(c: &Circuit) -> bool { c.rep.iter().chain(&c.top).all(|m| m.ent.iter().all(|e| e.0 as usize / 256 >= c.sh.zb())) }

/// On a junk proof, the verifier's last state and its four hints equal the second verifier's.
pub fn agree(c: &Circuit, second: &Second, x: &[u64; 8], proof: &[u64]) -> bool {
    let mut n = Cx::native();
    let (key, xs) = (n.cd(&c.vk), std::array::from_fn(|i| n.ck(x[i + 1])));
    let k = verify_in(&mut n, c, key, &xs, proof);
    let word = |v: &[Kv; 3]| F([v[0].v(), v[1].v(), v[2].v()]);
    let region = k.reg.as_ref().map_or([F::ZERO; 2], |g| [word(&g.v3), g.product.as_ref().map_or(F::ZERO, |p| word(&p.v4))]);
    let b = second.summed(x, proof, &Options::default());
    base::val(&k.st) == b.state && [word(&k.v1), word(&k.v2), region[0], region[1]] == b.hints && n.ok == b.accepts()
}
/// The verifier of every narrow circuit, against sums taken term by term, on a junk proof drawn from reg.
pub fn evaluators(r: &Registry) -> bool {
    r.c.par_iter().flatten().filter(|c| !c.sh.wide() && c.nnz() > 0).all(|c| {
        let second = Second::of(c);
        agree(c, &second, &[1, r.reg[0], r.reg[1], r.reg[2], r.reg[3], c.id, 0, 0], &prg(&r.reg, 1, length(&second.shape)))
    })
}
/// Places in a proof that only one test reads: a sibling at each level, the first message, and the last.
fn places(sh: &Shape, len: usize, second: Option<&Run>) -> Vec<usize> {
    let mut at = vec![0, len - 1];
    if let Some(run) = second { at.extend(run.absorbed.windows(2).filter(|w| w[0].1 < w[1].0).flat_map(|w| [w[0].1 - 1, w[0].1, w[1].0 - 1])); }
    else { at.extend((1..sh.lv.len() * 8).map(|i| i * len / (sh.lv.len() * 8))); }
    at
}
/// A stored object passes the given Check, and fails it under another root, another accumulator or one changed word.
pub fn vectors(r: &Registry, stored: &[Object], check: &(dyn Fn(&Object) -> bool + Sync)) -> bool {
    stored.iter().all(|o| {
        let c = r.c[o.id].as_ref().unwrap();
        let run = (!c.sh.wide()).then(|| run(&shape(c), keys(c, 0), &[0; 7], &[], Hints::Given([F::ZERO; 4]), &Options::default()));
        let changed = |f: &dyn Fn(&mut Object)| { let mut b = o.clone(); f(&mut b); check(&b) };
        need("start.accept", check(o)) && need("start.refuse", !changed(&|b| b.root[0] ^= 1)
            && (o.acc.is_empty() || !changed(&|b| *b.acc.last_mut().unwrap() ^= 1))
            && places(&c.sh, o.proof.len(), run.as_ref()).iter().all(|i| !changed(&|b| b.proof[*i] ^= 1)))
    })
}
/// All of them. stored holds an object of each shape that the node checks.
pub fn start(r: &Registry, stored: &[Object]) -> bool {
    need("start.form", r.c.iter().flatten().all(|c| c.sh.wide() || shape(c).violations().is_empty()))
        && need("start.zone", r.c.iter().flatten().all(zone_is_free)) && need("start.second", evaluators(r)) && vectors(r, stored, &|o| r.check(o))
}

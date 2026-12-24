//! Every public BLAKE3 key of the standard mode is distinct: proof and fold keys of all 16 registries, domain keys and the signature's keys.
//! In the keyed-data mode, the calls of a cell lie in the families of A.12.
#![allow(unexpected_cfgs)]
use base::kdom;
#[cfg(not(keyed))]
use prover::hash::*;

#[cfg(not(keyed))]
const DOMAINS: [&str; 19] = ["pl", "pn0", "pn1", "pn2", "pn3", "pol", "msg", "ow", "pk", "lk", "cm", "leaf", "nf", "nt", "td", "st", "agg", "qt", "kd"];

#[cfg(not(keyed))]
#[test]
fn all_keys_distinct() {
    // Keys whose first words differ are distinct, so the first word of each is enough.
    let mut first: Vec<u64> = vec![];
    for gen in 0..16 {
        for geometry in 0..128u64 {
            for level in 0..16u64 {
                let [tree, transcript] = keys(tweak(T_TR, gen, 0, geometry << 32 | level << 28));
                first.extend((0..32).map(|i| kx(&tree, i)[0]));
                first.extend((0..1024).map(|i| kx(&transcript, i)[0]));
            }
        }
        for id in 0..256u64 {
            let fold = keys(tweak(T_ACC, gen, 0, id << 32))[1];
            first.extend((0..1024).map(|i| kx(&fold, i)[0]));
        }
    }
    first.extend(DOMAINS.map(|d| kdom(d)[0]));
    for queries in [23, 24] {
        for kind in 0..4 {
            first.extend((0..64).map(|n| kdom(format!("ap.{queries}.{kind}.{n}").leak())[0]));
        }
    }
    let n = first.len();
    first.sort_unstable();
    first.dedup();
    assert_eq!(first.len(), n);
    println!("{n} keys, all distinct");
}

#[cfg(keyed)]
#[test]
fn families() {
    use cell::{kit::*, objects::*, relation::*, signature::*};
    use prover::{block::*, circuit::*};
    use std::collections::{BTreeMap, BTreeSet};
    let (p, sh) = (Params::new(1, false), Shape::parse(SHAPE_SMALL));
    let mut c = Cx::new(Mode::Witness, &sh);
    cell(&mut c, &p, &Sigs::new("ap"), &Wit::default());
    let (n, w) = (c.n.hash, c.finish().0);
    let lengths = [("pl", 64), ("pn0", 64), ("pn1", 64), ("pn2", 64), ("pn3", 64), ("pol", 48), ("msg", 48), ("ow", 64), ("pk", 64), ("cm", 112), ("leaf", 64), ("nf", 128), ("lk", 96), ("td", 64)];
    let (mut seen, mut count, mut open) = (BTreeSet::new(), BTreeMap::new(), None);
    for b in w.w.chunks(sh.stride()).skip(sh.zb() + 1).take(n) {
        let (t, len, flags) = (b[J_T], b[J_LF] & 255, b[J_LF] >> 32 & 255);
        *count.entry(t >> 54).or_insert(0) += 1;
        if t > 0 {
            assert!((len, flags) == (64, 27));
            seen.insert(t);
            continue;
        }
        // a domain hash starts under its own key and has that domain's length
        let (domain, done) = if flags & 1 == 1 { (lengths.iter().find(|d| kdom(d.0) == b[J_K..J_K + 4]).unwrap(), 0) } else { open.take().unwrap() };
        if flags & 2 == 2 { assert_eq!(done + len, domain.1) } else { open = Some((domain, done + len)) }
    }
    assert_eq!(count.into_iter().collect::<Vec<_>>(), [(0, 37), (3, 60), (4, 5), (11, 532)]);
    let family = |f: u64| seen.iter().filter(move |t| *t >> 54 == f).map(|t| t & ((1 << 54) - 1));
    assert!(family(3).eq(1..=30) && family(4).eq([0, 1, 2, 3, 4 | 1 << 16].map(|i| 1 << 50 | i)) && family(11).all(|t| t >> 44 == 0));
    let keys: BTreeSet<_> = lengths.iter().map(|d| d.0).chain(["plf", "empty", "stmt", "agg", "sn", "cl", "U", "kd"]).map(kdom).collect();
    assert_eq!(keys.len(), lengths.len() + 8);
}

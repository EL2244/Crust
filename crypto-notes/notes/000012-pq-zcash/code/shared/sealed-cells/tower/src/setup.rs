//! The assertions of set-up and the tests of start-up (A.1 and A.3).
use crate::{Kind::*, Layout, KINDS};
use base::{kdom, need, Dg};
use prover::{block::lagrange, circuit::*, fast::Pv, field::*, hash::*, second, verify::*};
use rayon::prelude::*;
use step::{fold, Registry};

/// The table and its slots are those of A.3.
pub fn assert_table(r: &Registry, l: &Layout) {
    let all: Vec<&step::Entry> = r.e.iter().flatten().collect();
    let (tower, wallet): (Vec<&step::Entry>, Vec<&step::Entry>) = all.iter().partition(|e| l.kind(e.id).is_some());
    assert!(!r.p.cyclic && tower.len() == 12);
    for e in &wallet {
        assert!(e.id < l.first && e.band.1 <= l.a_rank, "wallet ranks stop at the rank of release");
        assert!(e.slots.iter().all(|s| s.ids.iter().all(|i| *i < l.p)), "no wallet circuit takes P or a tower object");
        assert!(e.ib.is_some() || e.id == l.p || e.id == l.a && l.a_rank == 0, "a circuit without accumulator");
    }
    assert!(all.iter().all(|e| e.region.is_none() || e.id == l.a && l.a_rank == 0 && l.p < l.a), "only a flat authority proof has a region");
    let (p, a) = (r.entry(l.p), r.entry(l.a));
    assert!(l.a_rank > 0 || wallet.len() == 2 && a.ib.is_none(), "two flat wallet circuits");
    assert!(p.ib.is_none() && p.band == (0, 0) && all.iter().all(|e| e.id == p.id || e.shape != p.shape));
    for e in [p, a, r.entry(l.id(Rel)), r.entry(l.id(Top))] { assert!(e.shape.zk && e.trapdoor == l.trapdoor && e.padded >= !e.slots.is_empty(), "{} is hiding", e.name); }
    for k in KINDS {
        let e = r.entry(l.id(k));
        assert!(e.band.0 > l.a_rank && e.band.1 <= l.seal() && wallet.iter().all(|w| w.shape != e.shape));
        assert!(e.children() <= if e.slots[0].ids[0] < l.first { 64 } else { 8 });
        for s in &e.slots {
            match s.ids[0] {
                i if i == l.p => assert!(s.ids.len() == 1 && s.exact == Some(0) && !s.bind),
                i if i == l.a => assert!(s.ids.len() == 1 && s.exact == Some(l.a_rank) && s.bind != l.joined),
                i if i == l.id(Top) => assert!(k == Seal && s.ids.len() == 1 && s.exact == Some(l.top())),
                i if i == l.id(Rel) => assert!(s.ids.len() == 1 && s.least == l.grades[0]),
                _ => assert!(s.least == l.inner.0 && s.ids.iter().all(|i| l.kind(*i).is_some_and(|c| c.wide() || c.small()))),
            }
        }
    }
}

pub const NAMED: [&str; 24] = ["st", "agg", "fp", "fc", "fb", "td", "pol", "pl", "pn0", "pn1", "pn2", "pn3", "ow", "pk", "cm", "leaf", "nf", "nt", "nr", "rk", "lk", "fg", "sc", "R"];
/// The keys named in A.11, with those of the preimage-proof signature's parameter sets and the key of the ML-DSA key digest.
pub fn named_keys() -> Vec<Dg> {
    let signature = (23..=24).flat_map(|set| (0..256).map(move |i| kdom(format!("ap.{set}.{}.{}", i / 64, i % 64).leak())));
    NAMED.into_iter().chain(["msg", "mlk"]).map(kdom).chain(signature).collect()
}
/// Every class key of the proofs and folds of a registry, over all ranks up to the seal's.
pub fn class_keys(r: &Registry, l: &Layout) -> Vec<Dg> {
    let derive = |tag, name, rank| { let mut c = Cx::native(); let (k, n) = (c.cd(&r.reg), c.ck(rank)); Tr::derive(&mut c, r.p.kdf, k, tag, name, &n).keys() };
    let mut shapes: Vec<u64> = r.e.iter().flatten().map(|e| e.shape.sid() >> 32).collect();
    shapes.sort(); shapes.dedup();
    let mut out = vec![];
    for rank in 0..=l.seal() {
        for s in &shapes { let [tree, tr] = derive(T_TR, *s, rank); out.extend((0..32).map(|i| kx(&tree, i))); out.extend((1..1024).map(|i| kx(&tr, i))); }
        for e in r.e.iter().flatten() { let tr = derive(T_ACC, e.id as u64, rank)[1]; out.extend((1..1024).map(|i| kx(&tr, i))); }
    }
    out
}
/// No key occurs twice among the named keys and the class keys of all listed registries.
pub fn keys_distinct(registries: &[(&Registry, &Layout)], named: &[Dg]) -> bool {
    let mut k = named.to_vec();
    for (r, l) in registries { k.extend(class_keys(r, l)); }
    k.par_sort_unstable();
    k.windows(2).all(|w| w[0] != w[1])
}

/// Hypothesis K6 of Theorem C: (most words drawn in a round, transcript steps at most, the verifier's queries, twice the leaves).
pub fn oracle_counts(ci: &Circuit) -> [usize; 4] {
    let sh = &ci.sh;
    let drawn = sh.lv.iter().map(|v| (v.g as usize + v.t * v.d).div_ceil(64) + 3).chain(sh.pin.map(|p| 2 * p.rho)).max().unwrap();
    let openings: usize = sh.lv.iter().map(|v| v.t * v.d + 1).sum();
    let steps = verify_in(&mut Cx::native(), &Circuit { reg: ci.reg.clone(), ..Circuit::empty(sh) }, Default::default(), &Default::default(), &[]).steps;
    [drawn, steps, steps + openings, 2 * sh.lv.iter().map(|v| v.t << v.d).sum::<usize>()]
}
pub fn meets_k6(ci: &Circuit) -> bool { let [w, s, k, n] = oracle_counts(ci); w <= 236 && s <= 1023 && k < 1 << 13 && n <= 1 << 21 && ci.sh.lv.iter().all(|v| v.d <= 24) }

/// The compiled tables of each loaded circuit, of the region and of the two kinds of block, against the matrices entry by entry, at a point drawn from reg.
/// A verifier reads one circuit's tables, and a decider those of all circuits at once.
pub fn tables_agree(r: &Registry) -> bool {
    let point = |stream, n| fold::elems(&prg(&r.reg, stream, 3 * n));
    let glue = r.c.par_iter().flatten().filter(|c| c.nnz() > 0).all(|c| {
        let (row, word, blk, coef) = (point(1, c.sh.ng().max(14)), point(2, 8), point(3, c.sh.nb), point(4, NS));
        let tab = |x: &[F]| eq_table(x, F::ONE);
        Pv::at(&row, &word, &blk).glue(0, c, &coef).val() == Mv::glue(c, &tab(&word), &tab(&blk)).dot(&coef, &tab(&row))
    });
    let (d, none) = (step::Format { ng: 14, ib: 0, nb: 6, n2: 0 }, vec![None; 1]);
    let p = point(5, d.len());
    let region = r.c.iter().flatten().filter_map(|c| c.reg.as_ref()).all(|q| { let p = point(6, second::vars(q)); q.digest() == q.dg && second::value(q, &p) == second::value_from_text(q, &p) });
    // the hint v1, whose third matrix has weight 1
    let (x, word, s, a) = (point(7, 14), point(8, 8), point(9, 64), [point(10, 1)[0], point(11, 1)[0], F::ONE]);
    let blocks = Mv::blocks(&eq_table(&word, F::ONE), &s, 3);
    let narrow = Pv::new(eq_table(&x[..8], F::ONE), lagrange(x[8]), &word, &[]).raw(s.clone()).block(0, a).val() == blocks.dot(&[a, [F::ZERO; 3]].concat(), &skip_rows(x[8], &x[..8]));
    let wide = Pv::at(&x, &word, &[]).raw(s).block(1, a).val() == blocks.dot(&[[F::ZERO; 3], a].concat(), &eq_table(&x, F::ONE));
    glue && region && narrow && wide && r.deciders_agree() && fold::tables(&none, d, &p.iter().flat_map(|x| x.0).collect::<Vec<_>>()).val() == fold::evaluate(&none, d, &p)
}
/// A stored object is accepted, and is refused with another root and with a bit flipped at any of sixteen places.
pub fn vector_holds(r: &Registry, bytes: &[u8], root: &Dg) -> bool {
    let flipped = |i: usize| { let mut b = bytes.to_vec(); b[3 + (bytes.len() - 4) * i / 15] ^= 1; b };
    r.check_bytes(bytes, root) && !r.check_bytes(bytes, &[!root[0], root[1], root[2], root[3]]) && (0..16).into_par_iter().all(|i| !r.check_bytes(&flipped(i), root))
}
/// The tests of start-up. branch is the branch's value of reg, and vectors holds stored objects with their roots.
pub fn start(r: &Registry, l: &Layout, branch: &Dg, vectors: &[(Vec<u8>, Dg)]) -> bool {
    need("start.reg", r.reg == *branch) && need("start.keys", keys_distinct(&[(r, l)], &named_keys()))
        && need("start.shapes", r.c.iter().flatten().all(|c| c.sh.bits() >= 132. && meets_k6(c)))
        && need("start.region", fold::region(&r.c).is_none_or(mldsa::stored_values_hold))
        && need("start.tables", tables_agree(r)) && need("start.vectors", vectors.iter().all(|v| vector_holds(r, &v.0, &v.1)))
}

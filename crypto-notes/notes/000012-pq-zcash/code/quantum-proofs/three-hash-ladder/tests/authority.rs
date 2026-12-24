//! AK: honest proofs in both classes, and false ones.
use base::{Dg, Z};
use ladder::hash::{with_fault, Fault};
use ladder::{authority::*, format::*};

/// Small, insecure shapes with room for two checks.
const QUICK: [(Ring, &str); 2] = [
    (Ring::Shared, "11,48,1,1,8,1,288,6,9,24,2,4,7,10,2/4,300,4@91"),
    (Ring::Product, "12,48,1,1,8,1,464,6,11,24,2,5,7,10,2/4,500,4@92"),
];
fn table(f: &Format, a: &Authority, w: &Witness) -> prover::circuit::Witness {
    f.witness(|c| {
        a.circuit(c, w);
    })
}
fn accepted(f: &Format, t: prover::circuit::Witness) -> bool {
    let b: Dg = t.x[1..5].try_into().unwrap();
    f.force(t, &[7; 4]).is_some_and(|p| f.verify(&b, &p))
}

#[test]
fn honest_proofs_verify() {
    let mut formats = vec![];
    for (name, ring, r) in
        [("AK-F2", Ring::Product, 2), ("AK-F4", Ring::Product, 4), ("AK-S2", Ring::Shared, 2), ("AK-S4", Ring::Shared, 4)]
    {
        let (f, a) = Authority::new(ring, r, shape(name));
        let s = f.shape();
        assert!(s.bits() >= 132. && last_words(s) == 3 && tree_compressions(s) + f.verifier().hash <= 1 << 24);
        for (t, n, cells) in [(1, 1, 1), (r as u64, 15, 32)] {
            let (p, w) = a.sample(1, t, n, cells);
            assert_eq!(a.holds(&w), Ok(digest(&p)));
            let mut proof = f.prove(table(&f, &a, &w), &[1; 4]).unwrap();
            assert!(f.verify(&digest(&p), &proof) && !f.verify(&Z, &proof));
            for i in (0..proof.len()).step_by(211) {
                proof[i] ^= 1 << (i % 64);
                assert!(!f.verify(&digest(&p), &proof), "{name} word {i}");
                proof[i] ^= 1 << (i % 64);
            }
        }
        formats.push(f);
    }
    formats.push(ladder::value::format(&keccak_shape(shape("PK"))));
    assert!(keys_are_distinct(&formats.iter().collect::<Vec<_>>()));
}

#[test]
fn the_shared_seed_is_a_blake3_digest() {
    assert_eq!(&rows::RHO0, blake3::hash(rows::SEED_TAG).as_bytes());
}

/// PK and AK open the same rk.
#[test]
fn both_proofs_open_one_commitment() {
    let (_, a) = Authority::new(QUICK[0].0, 2, QUICK[0].1);
    let (p, _) = a.sample(2, 1, 1, 1);
    let opening = p.cells[0].as_ref().unwrap();
    let mut cell = ladder::value::cells(&mut base::Rng::new(3), &[opening.pol], 9).remove(0);
    cell.rk_mask = opening.mask;
    base::with_hash(&ladder::hash::SHAKE, || cell.seal_fact(ladder::value::PARAMS.suite));
    assert!(cell.fact.rk == p.rk[0] && ladder::value::check(&cell).is_ok());
}

#[test]
fn false_witnesses_fail() {
    for (ring, s) in QUICK {
        let (f, a) = Authority::new(ring, 2, s);
        let (p, given) = a.payment(4, 2, 3, 2);
        let good = a.assemble(&p, &given).unwrap();
        assert!(accepted(&f, table(&f, &a, &good)));
        assert!(a.assemble(&p, &given[..1]).is_err());
        let stranger = a.sample(5, 2, 3, 2).1;
        let flip = |w: &mut Witness, i: usize| {
            let mut x = w.checks[1].sig.words.to_vec();
            x[i] ^= 1;
            w.checks[1].sig = mldsa::Witness::of(x);
        };
        let g = ring.single();
        let cases: Vec<(&str, Box<dyn Fn(&mut Witness)>)> = vec![
            ("a.order", Box::new(|w| w.checks[1] = flat::Check { nw: 0, nm: 0, ..w.checks[0].clone() })),
            ("a.need", Box::new(|w| w.checks[1].nw = 1)),
            ("ml.msg", Box::new(|w| w.m[0][0] ^= 1)),
            ("ml.key", Box::new(|w| w.checks[1].sig = stranger.checks[1].sig.clone())),
            ("ml.key", Box::new(|w| flip(w, g.tr as usize))),
            ("ml.key", Box::new(|w| flip(w, *g.hashed().last().unwrap() as usize))),
            ("ml.region", Box::new(|w| flip(w, g.z[3][1].w as usize))),
            ("ml.region", Box::new(|w| flip(w, g.v[7][2].w as usize + 5))),
            ("ml.ctx", Box::new(|w| flip(w, g.usew() as usize))),
            ("sig.leaf", Box::new(|w| w.checks[0].path[2][0] ^= 1)),
            ("cl.rk", Box::new(|w| w.rk[1][0] ^= 1)),
            ("a.cov", Box::new(|w| w.slots[1].covered = 0)),
        ];
        for (name, change) in cases {
            let mut w = good.clone();
            change(&mut w);
            assert!(a.holds(&w).unwrap_err().contains(&name), "{name}");
            assert!(!accepted(&f, table(&f, &a, &w)), "{name}");
        }
        for name in ["keccak.link", "keccak.control", "hash.capacity", "hash.tag", "hash.zero", "hash.input"] {
            for at in [3, 20, 70] {
                let t = with_fault(Fault { name, at, delta: 1 << 20 }, || table(&f, &a, &good));
                assert!(!accepted(&f, t), "{name} {at}");
            }
        }
    }
}

/// A node of a key tree has the current value among its children, on the side that the seat's bit names.
#[test]
fn the_key_tree_selects_a_child() {
    let (f, a) = Authority::new(QUICK[0].0, 2, QUICK[0].1);
    let mut w = a.sample(6, 1, 3, 1).1;
    let other = a.sample(7, 1, 3, 1);
    // a stranger's key and signature, with both children of the top node given freely
    let (tree, mine) = (w.checks[0].clone(), &other.1.checks[0]);
    let account = a.payment(6, 1, 3, 1).1.remove(0).policy;
    w.m = other.0.m;
    for c in &mut w.checks {
        *c = flat::Check { kd: mine.kd, sig: mine.sig.clone(), raw: Some([account.tree.0[3][0], account.tree.0[3][1]]), nm: c.nm, ..tree.clone() };
    }
    assert_eq!(a.holds(&w), Err(vec![]));
    assert!(!accepted(&f, table(&f, &a, &w)));
}

/// The same with a top child that differs from the signer's value in one word, under a policy that commits to it.
#[test]
fn the_selection_binds_every_word() {
    let (f, a) = Authority::new(QUICK[0].0, 2, QUICK[0].1);
    for (word, delta) in [(0, 0), (0, 1), (1, 1), (2, 1), (3, 1)] {
        let (mut p, mut given) = a.payment(8, 1, 3, 1);
        let (su, x) = (a.form.suite, &mut given[0].policy);
        x.tree.0[3][0][word] ^= delta;
        let top = [x.tree.0[3][0], x.tree.0[3][1]];
        x.tree.0[4][0] = ladder::hash::h("pn3", &top.concat());
        base::with_hash(&ladder::hash::SHAKE, || {
            x.pol = values::policy(su, x.alg, x.t, &x.tree.root(), &x.mask);
            let o = p.cells[0].as_mut().unwrap();
            o.pol = [x.pol; 2];
            p.rk[0] = o.rk(su);
        });
        let mut w = a.assemble(&p, &given).unwrap();
        w.checks.iter_mut().for_each(|c| c.raw = Some(top));
        assert_eq!(a.holds(&w), if delta == 0 { Ok(digest(&p)) } else { Err(vec![]) });
        assert_eq!(accepted(&f, table(&f, &a, &w)), delta == 0);
    }
}

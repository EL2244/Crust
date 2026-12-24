//! PK and B3: honest proofs, the rules on formats, planted faults and false statements.
use base::{without, Dg, Rng};
use ladder::hash::{with_fault, with_faults, Fault};
use ladder::block::{control, left, mats, right, state, trace, ADDER, CONTROL, FREE, IN, OUT};
use ladder::{format::*, mirror, value::*};
use prover::circuit::*;
use values::value::Witness as Cell;

/// A small, insecure shape with PK's table, for tests that make many proofs.
const QUICK: &str = "9,23,1,1,8,1,184,5,8,24,2,4,7,10,2/4,200,3@90";

fn sample(seed: u64, n: usize) -> Vec<Cell> {
    let mut r = Rng::new(seed);
    let p: Vec<[Dg; 2]> = (0..n).map(|_| [r.dg(), r.dg()]).collect();
    cells(&mut r, &p, 9)
}
/// Proves whatever table the circuit code leaves, and asks the verifier about the digest that it published.
fn accepted(f: &Format, w: Witness) -> bool {
    let d: Dg = w.x[1..5].try_into().unwrap();
    f.force(w, &[7; 4]).is_some_and(|p| f.verify(&d, &p))
}
fn table(f: &Format, w: &Cell) -> Witness {
    f.witness(|c| {
        circuit(c, w);
    })
}

#[test]
fn honest_proofs_verify() {
    for (name, bytes) in [("PK", 47_728), ("PK-unseeded", 55_480)] {
        let f = format(&keccak_shape(shape(name)));
        assert_eq!(f.gates.hash, 4 * 82);
        assert!(f.shape().bits() >= 132.);
        for w in sample(1, 3) {
            assert_eq!(check(&w), Ok(digest(&w)));
            let p = f.prove(table(&f, &w), &[1; 4]).unwrap();
            assert_eq!(8 * p.len(), bytes);
            assert!(f.verify(&digest(&w), &p) && !f.verify(&[0; 4], &p));
        }
    }
}

#[test]
fn the_mirror_proof_verifies() {
    let f = mirror::format(&Shape::parse(shape("B3")));
    let mut r = Rng::new(2);
    let p = [[r.dg(), r.dg()], [r.dg(), r.dg()]];
    for w in values::sample::cells(&mirror::PARAMS, &mut r, &p, 9) {
        let t = f.witness(|c| {
            mirror::circuit(c, &w);
        });
        let (d, mut p) = (w.fact.digest(), f.prove(t, &[1; 4]).unwrap());
        assert!(f.verify(&d, &p) && !f.verify(&[0; 4], &p));
        for i in (0..p.len()).step_by(3) {
            p[i] ^= 1 << (i % 64);
            assert!(!f.verify(&d, &p), "word {i}");
            p[i] ^= 1 << (i % 64);
        }
    }
}

#[test]
fn the_oracle_of_the_mirror_is_keccak() {
    let mut a: [u64; 25] = std::array::from_fn(|i| (i as u64 + 1) << i);
    let mut b = a;
    prover::sponge::permute(&mut a);
    tiny_keccak::keccakf(&mut b);
    assert_eq!(a, b);
}

#[test]
fn every_word_of_the_proof_matters() {
    let (f, w) = (format(&keccak_shape(shape("PK"))), &sample(3, 1)[0]);
    let mut p = f.prove(table(&f, w), &[1; 4]).unwrap();
    for i in 0..p.len() {
        p[i] ^= 1 << (i % 64);
        assert!(!f.verify(&digest(w), &p), "word {i}");
        p[i] ^= 1 << (i % 64);
    }
    p.push(0);
    assert!(!f.verify(&digest(w), &p));
}

#[test]
fn rules_on_formats() {
    let f = ["PK", "PK-unseeded"].map(|s| format(&keccak_shape(shape(s))));
    assert!(keys_are_distinct(&[&f[0], &f[1]]) && !keys_are_distinct(&[&f[0], &f[0]]));
    for f in &f {
        assert_eq!(last_words(f.shape()), 2);
        assert!(tree_compressions(f.shape()) + f.verifier().hash <= 1 << 22);
        assert!(f.shape().lv[0].t << f.shape().lv[0].d <= 1 << 18);
    }
}

/// L5: under the rule, seeds and keys do not depend on the second half of an output. The words after the digest
/// are the first halves of the next counter values.
#[test]
fn outputs_are_first_halves() {
    let f = format(&keccak_shape(QUICK));
    let (mut c, mut tr) = prover::prove::oracle(&f.circuit, &f.circuit.vk, 0);
    let (start, key) = (base::val(&tr.st), prover::hash::kx(&tr.keys()[1], 1));
    tr.fresh(&mut c, &[5, 6]);
    let got: Vec<u64> = tr.squeeze(&mut c, 12).iter().map(Kv::v).collect();
    let m = [start[0], start[1], start[2], start[3], 5, 6, 0, 0];
    let want = [0, 1, 2].map(|t| prover::hash::compress(&key, &m, t, prover::hash::lfk(0, 6))).concat();
    assert_eq!(got, want);
}

/// Each kind of tie, broken at several places: refused, and accepted by the circuit without that check.
#[test]
fn planted_faults_in_the_wiring() {
    let (s, w) = (keccak_shape(QUICK), &sample(4, 1)[0]);
    let f = format(&s);
    assert!(accepted(&f, table(&f, w)));
    for name in ["keccak.link", "keccak.control", "hash.capacity", "hash.tag", "hash.zero", "hash.input"] {
        for at in [0, 1, 7, 30, 55, 80] {
            for delta in [1, 1 << 41, 1 << 63] {
                let t = with_fault(Fault { name, at, delta }, || table(&f, w));
                assert!(!t.ok && !accepted(&f, t), "{name} {at}");
            }
        }
    }
    // A fault inside d changes only the published digest, so nothing else can catch it.
    for (name, at) in [("keccak.link", 30), ("keccak.control", 2), ("hash.capacity", 9), ("hash.tag", 0)] {
        let g = without(&[name], || format(&s));
        let t = without(&[name], || with_fault(Fault { name, at, delta: 4 }, || table(&g, w)));
        assert!(t.x[1..5] != digest(w) && accepted(&g, t), "{name}");
    }
}

/// A note that is not in the tree. The path is one for another leaf, and one selection is broken to reach it.
#[test]
fn membership_needs_the_selection() {
    let s = keccak_shape(QUICK);
    let f = format(&s);
    for (name, delta) in [("path.select.low", 1), ("path.select.high", 1), ("path.product", 1), ("path.bit", 2)] {
        for at in [0, 5, 23, 40] {
            let w = &sample(5, 1)[0];
            let t = with_fault(Fault { name, at, delta }, || table(&f, w));
            assert!(!accepted(&f, t), "{name} {at}");
        }
    }
    for (name, word) in [("path.select.low", 0), ("path.select.high", 3)] {
        let mut w = sample(6, 1).remove(0);
        w.input[1].meta = values::Meta::mint(0, 0, 0);
        (w.input[1].v, w.output[1].v, w.output[0].v) = (0, 0, 1000 - 9);
        let mut other = base::with_hash(&ladder::hash::SHAKE, || {
            w.seal_fact(PARAMS.suite);
            w.input[0].leaf(PARAMS.suite)
        });
        other[word] ^= 1;
        w.fact.root = ladder::hash::climb(&other, &w.input[0].path);
        assert_eq!(check(&w), Err(vec!["member"]));
        let fault = Fault { name, at: 0, delta: 1 };
        assert_eq!(with_fault(fault, || check(&w)), Err(vec![name]));
        let g = without(&[name], || format(&s));
        assert!(accepted(&g, without(&[name], || with_fault(fault, || table(&g, &w)))));
    }
}

/// The same with a position that is not two bits and their product. The siblings are chosen so that the weighted
/// sum of four children, none of which is the leaf, equals the leaf.
#[test]
fn membership_needs_the_bits() {
    use prover::field::{kinv, kmul};
    let s = keccak_shape(QUICK);
    let f = format(&s);
    for (name, delta) in [("path.bit", 2), ("path.product", 1)] {
        let mut w = sample(6, 1).remove(0);
        w.input[1].meta = values::Meta::mint(0, 0, 0);
        (w.input[1].v, w.output[1].v, w.output[0].v) = (0, 0, 1000 - 9);
        let leaf = base::with_hash(&ladder::hash::SHAKE, || {
            w.seal_fact(PARAMS.suite);
            w.input[0].leaf(PARAMS.suite)
        });
        let (mut other, path) = (leaf, &mut w.input[0].path);
        other[0] ^= 1;
        (0..3).for_each(|i| path[i].0 = 0);
        if name == "path.bit" {
            // weights 3, 2, 0, 0
            path[0].1 = leaf;
            path[0].1[0] ^= kmul(3, kinv(2));
        } else {
            // weights 0, 1, 1, 1
            path[2].1 = std::array::from_fn(|i| leaf[i] ^ path[0].1[i] ^ path[1].1[i]);
        }
        w.fact.root = ladder::hash::climb(&other, path);
        assert_eq!(check(&w), Err(vec!["member"]));
        let faults = [Fault { name, at: 0, delta }, Fault { name: "path.select.low", at: 0, delta: 1 }];
        assert_eq!(with_faults(&faults, || check(&w)), Err(vec![name]));
        assert!(!accepted(&f, with_faults(&faults, || table(&f, &w))));
        let g = without(&[name], || format(&s));
        assert!(accepted(&g, without(&[name], || with_faults(&faults, || table(&g, &w)))));
    }
}

/// A second nullifier for one note, from a call of f_0 with one word of its first state changed.
#[test]
fn one_nullifier_needs_the_sponge() {
    let (s, su) = (keccak_shape(QUICK), PARAMS.suite);
    let f = format(&s);
    for (name, word) in [("hash.input", 0), ("hash.zero", 8), ("hash.tag", 16), ("hash.capacity", 17)] {
        let mut w = sample(11, 1).remove(0);
        let (x, o) = (w.input[0].clone(), w.output[0].clone());
        base::with_hash(&ladder::hash::SHAKE, || {
            let lam = x.leaf(su);
            let mut a = [0; 25];
            a[..8].copy_from_slice(&[x.nk.x, lam].concat());
            a[16] = ladder::hash::tag("kn", 0, 8) | 0x9f << 56;
            a[word] ^= 4;
            let y = [ladder::block::permute(&a).to_vec(), ladder::hash::f(1, &x.rcm.x, &lam), ladder::hash::f(2, &x.bl.x, &lam)];
            w.fact.nf[0] = su.com("nf", &lam, &std::array::from_fn(|i| y[0][i] ^ y[1][i] ^ y[2][i]));
            w.fact.cm[0] = values::commitment_x(su, o.v, &w.fact.nf[0], &o.rcm, &o.pk);
        });
        assert_eq!(check(&w), Err(vec!["spend.nf"]));
        let fault = (0..200).map(|at| Fault { name, at, delta: 4 })
            .find(|&f| with_fault(f, || check(&w)) == Err(vec![name])).expect(name);
        assert!(!accepted(&f, with_fault(fault, || table(&f, &w))));
        let g = without(&[name], || format(&s));
        assert!(accepted(&g, without(&[name], || with_fault(fault, || table(&g, &w)))), "{name}");
    }
}

#[test]
#[should_panic(expected = "rule L4")]
fn set_up_refuses_a_last_block_without_masked_words() {
    keccak_shape("9,29,1,1,8,1,184,5,8,24,2,4,7,10,2/4,200,3@90");
}

/// Faults inside a block: the prover's trace flips a bit of a middle state, and goes on from there or not.
#[test]
fn planted_faults_in_a_block() {
    use prover::block::{Kind, RW};
    fn flipped(z: &mut [u64], a: &mut [u64; RW], b: &mut [u64; RW]) {
        trace(z, a, b);
        if z[CONTROL] == control(1) {
            z[state(3) + 7] ^= 1 << 9;
        }
    }
    fn wrong_constant(z: &mut [u64], a: &mut [u64; RW], b: &mut [u64; RW]) {
        let k = z[CONTROL];
        z[CONTROL] ^= (k == control(3)) as u64;
        let out: [u64; 25] = z[OUT..OUT + 25].try_into().unwrap();
        trace(z, a, b);
        z[CONTROL] = k;
        if k != 0 {
            z[OUT..OUT + 25].copy_from_slice(&out);
        }
    }
    static BAD: [Kind; 2] = [
        Kind { trace: flipped, name: "keccak", io: IN, public: 128, adder: ADDER, aux: FREE, mats, left, right },
        Kind { trace: wrong_constant, name: "keccak", io: IN, public: 128, adder: ADDER, aux: FREE, mats, left, right },
    ];
    let (f, w) = (format(&keccak_shape(QUICK)), &sample(7, 1)[0]);
    for kind in &BAD {
        let mut g = format(&keccak_shape(QUICK));
        g.circuit.sh.block = kind;
        let p = g.force(table(&f, w), &[1; 4]);
        assert!(!p.is_some_and(|p| f.verify(&digest(w), &p)));
    }
}

/// Any change to a wired word of the table is refused. Words that nothing reads are in idle adders and spare places.
#[test]
fn altered_tables_fail() {
    let (f, w) = (format(&keccak_shape(QUICK)), &sample(8, 1)[0]);
    let (first, stride) = (f.shape().zb() + 1, f.shape().stride());
    for blk in (0..328).step_by(13) {
        for j in [IN, IN + 16, IN + 24, CONTROL] {
            let mut t = table(&f, w);
            t.w[(first + blk) * stride + j] ^= 2;
            assert!(!accepted(&f, t), "block {blk} word {j}");
        }
    }
}

/// False statements about value, nullifiers, links and policies.
#[test]
fn false_cells_fail() {
    let f = format(&keccak_shape(QUICK));
    let reseal = |w: &mut Cell| base::with_hash(&ladder::hash::SHAKE, || w.seal_fact(PARAMS.suite));
    let cases: Vec<(&str, Box<dyn Fn(&mut Cell)>)> = vec![
        ("end.sum", Box::new(|w| { w.output[0].v += 1; reseal(w) })),
        ("member", Box::new(|w| { w.input[0].v += 1; w.output[0].v += 1; reseal(w) })),
        ("member", Box::new(|w| w.fact.root[2] ^= 1)),
        ("spend.nf", Box::new(|w| { w.fact.nf[0][1] ^= 1; })),
        ("out.cm", Box::new(|w| w.fact.cm[1][0] ^= 1)),
        ("rk.open", Box::new(|w| w.fact.rk[3] ^= 1)),
        ("in.gates", Box::new(|w| w.fact.lk[0] ^= 1)),
        ("end.zero", Box::new(|w| w.fact.lk_next[0] ^= 1)),
        ("out.v", Box::new(|w| { w.output[0].v += 1 << 51; w.output[1].v -= 1 << 51; reseal(w) })),
    ];
    for (name, change) in cases {
        let mut w = sample(9, 1).remove(0);
        change(&mut w);
        assert!(check(&w).unwrap_err().contains(&name), "{name}");
        assert!(f.prove(table(&f, &w), &[1; 4]).is_none() && !accepted(&f, table(&f, &w)), "{name}");
    }
}

/// The nullifier depends on each of the three secrets and on the leaf, and the bits first and last are in d.
#[test]
fn the_values_of_the_page() {
    use ladder::hash::{f, h, shake, tag};
    let w = &sample(10, 2)[1];
    let (su, x) = (PARAMS.suite, &w.input[0]);
    let lam = base::with_hash(&ladder::hash::SHAKE, || x.leaf(su));
    let y = [f(0, &x.nk.x, &lam), f(1, &x.rcm.x, &lam), f(2, &x.bl.x, &lam)];
    let mask: [u64; 12] = std::array::from_fn(|i| y[0][i] ^ y[1][i] ^ y[2][i]);
    assert_eq!(w.fact.nf[0], h("nf", &[&su.shifted(&lam, &mask)[..], &mask].concat()));
    assert_eq!(digest(w)[..], shake(tag("d", 2, 33), &w.fact.words()[1..], 4));
    assert_eq!(x.path.len(), 3 * 24);
    assert_eq!(ladder::hash::climb(&lam, &x.path), w.fact.root);
}

//! Honest proofs verify, and planted faults are refused.
use prover::{circuit::*, field::*, hash::*};
use skew::{demo::*, prove::*, verify::*, Front};

const FRONTS: [Front; 2] = [Front::Skew, Front::Control];
fn small(nb: usize, zk: bool, k0: usize, lanes: usize) -> Shape {
    Shape {
        nb,
        rows: 200 >> (8 - k0),
        lanes,
        zk,
        ns: if zk { 8 } else { 0 },
        bin: k0 % 2,
        nfin: 29 >> (k0 - 5),
        dom: 1,
        lv: vec![
            Level { k: k0, d: nb, t: 20, g: 4 },
            Level { k: 2, d: 6, t: 11, g: 3 },
            Level { k: nb - 4, d: 5, t: 9, g: 0 },
        ],
    }
}
fn shapes() -> Vec<Shape> {
    vec![
        small(6, false, 5, 2),
        small(7, false, 5, 2),
        small(7, true, 5, 1),
        small(8, true, 6, 2),
        small(9, false, 6, 1),
        small(9, true, 6, 1),
    ]
}
/// A circuit with constraints of every kind. Fault f from 1 to 4 breaks one of them in the witness.
fn circuit(c: &mut Cx, f: u64) {
    let mut acc = c.digest(&[1, 2, 3, 4]);
    let bad = |k| (f == k) as u64;
    for i in 0..40 {
        let (e1, e2, t) = (c.bit(false), c.bit(i == 7 && f == 1), c.ck(tweak(T_APP, 0, 0, i)));
        let lf = c.ck(LF);
        let mut e = c.ck(3);
        e.acc_bit(&e1, 15);
        e.acc_bit(&e2, 51);
        acc = c
            .compress(&t, &lf, &std::array::from_fn(|j| In::New(if j < 4 { acc[j].v() } else { i })), Some((&acc, e)))
            .1;
    }
    let a = Fv::pack(&acc);
    let b = c.mul(&a, &a);
    let p = c.elem(a.v * b.v + F::k(bad(2)));
    c.enforce(&a, &b, &p);
    let d = c.elem(a.v * b.v + p.v * p.v + F::k(bad(3)));
    c.dot_eq(&[(&a, &b), (&p, &p)], &d);
    let e = c.elem(d.v + F::k(bad(4)));
    c.eq(&d, &e);
    let (s, z) = (c.word(5), c.ck(0));
    let s = c.alu(&s, &acc[3], &z).0;
    for i in 0..3 {
        c.public(1 + i, &acc[i]);
    }
    c.public(4, &s);
}
fn setup(s: &Shape) -> Circuit {
    let mut c = Cx::new(Mode::Setup, s);
    circuit(&mut c, 0);
    assert!(c.ok);
    c.finish().1.unwrap()
}
fn witness(s: &Shape, f: u64) -> Witness {
    let mut c = Cx::new(Mode::Witness, s);
    circuit(&mut c, f);
    c.finish().0
}

#[test]
fn honest_proofs_verify_and_changed_ones_do_not() {
    for fe in FRONTS {
        for s in shapes() {
            let (ci, w) = (setup(&s), witness(&s, 0));
            let x = w.x;
            let mut p = prove(fe, &ci, &fe.key(&ci.vk), w, &[3; 4], &mut Trace::default()).unwrap();
            assert!(verify(fe, &ci, &x, &p).0);
            for i in (0..400).chain((400..p.len()).step_by(11)) {
                p[i] ^= 1 << (i % 64);
                assert!(!verify(fe, &ci, &x, &p).0, "word {i}");
                p[i] ^= 1 << (i % 64);
            }
            for i in 0..8 {
                let mut y = x;
                y[i] ^= 1;
                assert!(!verify(fe, &ci, &y, &p).0);
            }
            p.push(0);
            assert!(!verify(fe, &ci, &x, &p).0);
            p.truncate(p.len() - 2);
            assert!(!verify(fe, &ci, &x, &p).0);
        }
    }
}

#[test]
fn invalid_witnesses_are_refused() {
    for fe in FRONTS {
        for s in shapes() {
            let ci = setup(&s);
            let key = fe.key(&ci.vk);
            for f in 1..=5 {
                // a bit constraint, a product, a dot product, a linear constraint, a public word
                let make = || {
                    let mut w = witness(&s, f);
                    if f == 5 {
                        w.x[2] ^= 1;
                        w.ok = false;
                    }
                    w
                };
                assert!(prove(fe, &ci, &key, make(), &[3; 4], &mut Trace::default()).is_none());
                let w = make();
                let x = w.x;
                let p = prove_unchecked(fe, &ci, &key, w, &[3; 4], &mut Trace::default()).unwrap();
                assert!(!verify(fe, &ci, &x, &p).0, "fault {f}");
            }
        }
    }
}

#[test]
fn proofs_of_work_are_checked() {
    for fe in FRONTS {
        let mut s = small(8, true, 6, 2);
        for l in s.lv.iter_mut() {
            l.g = 14;
        }
        let ci = setup(&s);
        let x = witness(&s, 0).x;
        for idle in [None, Some(0), Some(1), Some(2)] {
            let p = prove_unchecked(
                fe,
                &ci,
                &fe.key(&ci.vk),
                witness(&s, 0),
                &[3; 4],
                &mut Trace { idle, ..Default::default() },
            )
            .unwrap();
            assert_eq!(verify(fe, &ci, &x, &p).0, idle.is_none());
        }
    }
}

#[test]
fn front_ends_share_no_key_and_no_randomness() {
    let s = small(8, true, 6, 2);
    let ci = setup(&s);
    assert!(Front::Skew.key(&ci.vk) != Front::Control.key(&ci.vk) && Front::Skew.key(&ci.vk) != ci.vk);
    let g = FRONTS.map(|fe| {
        let mut t = Trace::default();
        prove_unchecked(fe, &ci, &ci.vk, witness(&s, 0), &[3; 4], &mut t).unwrap();
        t.g
    });
    assert!(g[0][0] != g[1][0]);
}

#[test]
fn every_message_of_steps_1_to_5_has_its_own_pad() {
    let s = wallet_shape();
    let ci = wallet_circuit(&s);
    let mut t = Trace::default();
    prove_unchecked(Front::Skew, &ci, &ci.vk, wallet_witness(&s, 1), &[3; 4], &mut t).unwrap();
    let first = 4 + 49 + 3 + 8 - 1;
    assert_eq!(t.pads.len(), 77);
    for (i, p) in t.pads.iter().enumerate() {
        assert_eq!(*p, (first + 3 * i, 97 + i));
    }
}

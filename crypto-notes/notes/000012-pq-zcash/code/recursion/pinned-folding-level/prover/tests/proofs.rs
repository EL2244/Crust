//! Honest proofs verify under every option, and altered proofs, false witnesses and false pins do not. The shapes are small and insecure.
use pinned::{circuit::*, commit, merge::*, prove::*, shape::Shape, verify::verify};
use prover::circuit::{Cx, Mode};

fn demo(c: &mut Cx, sh: &Shape, s: u64) {
    let id = c.id;
    stamp::demo(c, 0, (sh.cap() - sh.zb() - 1) * 3 / 4, s);
    c.id = id;
}
fn proof(s: &str, fault: Fault) -> (Circuit, [u64; 8], Vec<u64>) {
    let sh = Shape::parse(s);
    let ci = setup(&sh, 1, |c| demo(c, &sh, 0)).0;
    let w = witness(&ci, |c| demo(c, &sh, 5)).0;
    assert!(w.ok);
    let x = w.x;
    let p = attempt(&ci, &ci.vk, w, &[1; 4], false, &mut Hooks { fault, ..Default::default() }).unwrap();
    (ci, x, p)
}
const HIDING: &str = "8,53,1,1,8,0,48,6,8,8,2,4,6,6,3";
const PINNED: [&str; 13] = [
    "B:8,53,1,1,8,0,48,6,8,8,2,4,6,6,3/5,70,2",
    "F:8,53,1,1,8,0,48,6,8,8,2,4,6,6,3/5,70,2",
    "F:8,53,1,0,0,1,64,6,7,10,2,4,7,6,3/5,90,3",
    "F:9,53,2,1,8,0,16,6,9,8,0,3,7,5,0,3,5,6,3/4,40,1",
    "F:8,53,1,1,8,0,512,6,8,8,2/9,560,3",
    "L:8,80,1,1,8,0,48,6,8,8,2,3,6,6,3/5,70,2",
    "L:8,79,1,1,8,0,24,7,7,8,2,3,6,6,3/5,50,2",
    "L:9,79,1,1,8,0,28,8,7,8,2,3,6,6,3/5,50,2",
    "L:9,79,1,1,8,0,100,9,6,8,2/9,130,2",
    "L:8,79,1,1,8,1,200,7,7,8,2/9,230,3",
    "L:8,80,2,0,0,0,128,5,8,9,2,3,7,6,3/5,150,2",
    "L:8,79,1,0,0,1,64,9,6,8,2/9,100,2",
    "L:8,79,1,1,8,0,24,7,7,8,2,3,6,6,3",
];
fn shapes() -> Vec<String> {
    ["B", "1", "2", "3", "4", "F"].iter().map(|o| format!("{o}:{HIDING}")).chain(PINNED.map(String::from)).collect()
}

#[test]
fn baseline_verifier_accepts() {
    for s in [HIDING, "8,53,1,0,0,1,64,6,7,10,2,4,7,6,3"] {
        let (ci, x, p) = proof(&format!("B:{s}"), Fault::None);
        let mut c = Cx::new(Mode::Setup, &prover::circuit::Shape::parse(s));
        c.id = 1;
        demo(&mut c, &ci.sh, 0);
        assert!(prover::verify::verify(&c.finish().1.unwrap(), &x, &p).0);
    }
}
#[test]
fn honest_and_altered() {
    for s in shapes() {
        let (ci, x, p) = proof(&s, Fault::None);
        let ((ok, n), (least, most)) = (verify(&ci, &x, &p), ci.sh.proof_words());
        assert!(ok && n.hash == ci.sh.verifier_calls() && least <= p.len() && p.len() <= most, "{s}");
        for i in 0..p.len() {
            let mut q = p.clone();
            q[i] ^= 1 << (i % 64);
            assert!(!verify(&ci, &x, &q).0, "{s}: word {i}");
        }
        let mut y = x;
        y[1] ^= 1;
        assert!(!verify(&ci, &y, &p).0 && !verify(&ci, &x, &p[..p.len() - 1]).0 && !verify(&ci, &x, &[&p[..], &[0]].concat()).0);
    }
}
#[test]
fn false_witness() {
    for s in shapes() {
        let sh = Shape::parse(&s);
        // intermediate or advice words, inputs, outputs and the adder, in the first and a later call
        for (blk, word) in [(1, 0), (1, 43), (9, 20), (9, sh.first_glue() + 4), (9, sh.first_glue() + 21), (3, sh.first_glue() + 25)] {
            let (ci, x, p) = proof(&s, Fault::Bit(sh.zb() + blk, word, 5));
            assert!(!verify(&ci, &x, &p).0, "{s}: block {blk}, word {word}");
        }
    }
}
/// A false g or g2 agrees with the true one on as many points as its degree allows. A false h meets the claim:
/// only the check at zeta refuses it, or the second equation at the queries once g2 is changed to pass that check.
#[test]
fn false_pin() {
    for s in &PINNED[..12] {
        for fault in [Fault::FalsePin, Fault::WrongSecondPolynomial, Fault::FalseFold(false), Fault::FalseFold(true)] {
            let (ci, x, p) = proof(s, fault);
            assert!(!verify(&ci, &x, &p).0, "{s}");
        }
    }
}
/// All grinding bits but the last are zero.
#[test]
fn short_grinding() {
    for s in shapes() {
        for (l, _) in Shape::parse(&s).lv.iter().enumerate().filter(|v| v.1.g > 0) {
            let (ci, x, p) = proof(&s, Fault::NoGrinding(l));
            assert!(!verify(&ci, &x, &p).0, "{s}: level {l}");
        }
    }
}
/// Tweaks have four bits for the level and ten for the squeeze counter.
#[test]
fn shapes_fit_the_tweak() {
    let levels = format!("L:15,80,1,0,0,1,1,5,20,2,0{}", ",1,20,2,0".repeat(16));
    for s in [&levels[..], "B:16,53,1,0,0,1,4096,6,20,8,2,6,12,6,3/2050,10300,2"] {
        assert!(std::panic::catch_unwind(|| Shape::parse(s).check()).is_err(), "{s}");
    }
}
#[test]
fn transforms_agree() {
    for (w, m) in [(1, 5), (3, 8), (53, 7), (48, 4), (9, 1)] {
        let msg = prover::hash::prg(&[3; 4], 0, w << m);
        let slow = commit::values(&msg, w, m);
        commit::use_fast_transform(true);
        let fast = commit::values(&msg, w, m);
        let s = "F:8,53,1,0,0,1,56,6,7,10,2,4,7,6,3/5,90,3";
        let p = proof(s, Fault::None).2;
        commit::use_fast_transform(false);
        assert!(slow == fast && p == proof(s, Fault::None).2);
    }
}
#[test]
fn recursion() {
    let full = [
        "8,53,1,1,8,0,48,6,8,8,2,4,6,6,3/5,70,2@1",
        "11,64,1,0,0,0,64,6,11,5,0,6,6,4,0/5,90,3",
        "10,64,1,0,0,1,32,6,10,5,0,6,6,4,0/5,60,2",
    ];
    let layered = [
        "8,79,1,1,8,0,24,7,7,8,2,3,6,6,3/5,50,2@1",
        "11,128,1,0,0,0,64,7,10,4,0,5,6,4,0/5,90,3",
        "10,128,1,0,0,1,32,7,9,4,0,5,6,4,0/5,60,2",
    ];
    for (o, s) in [("B", full), ("F", full), ("L", layered)] {
        let sh = |i: usize, d: &str| Shape::parse(&format!("{o}:{}{d}", s[i]));
        let leaves = (1..3).map(|id| setup(&sh(0, ""), id, |c| demo(c, &sh(0, ""), 0)).0).collect();
        let r = tower(leaves, [sh(1, "@2"), sh(2, "@3"), sh(2, "@4"), sh(2, "@5")]);
        let leaf = |id: usize, v: u64| {
            let w = witness(r.circuit(id), |c| demo(c, &sh(0, ""), v)).0;
            Registry::leaf(id, w.x[1..5].try_into().unwrap(), prove(r.circuit(id), &r.key, w, &[v; 4], false).unwrap())
        };
        let (a, b) = (leaf(1, 5), leaf(2, 6));
        assert!(r.verify(&a) && r.verify(&b) && r.step(PAIR_OF[0], &[&b], false).is_none());
        let (p, q) = (r.step(PAIR_OF[0], &[&a, &leaf(1, 7)], false).unwrap(), r.step(PAIR_OF[1], &[&b], false).unwrap());
        let m = r.step(MERGE, &[&p, &q], false).unwrap();
        let m = r.step(MERGE, &[&m, &p], false).unwrap();
        let (fast, deep) =
            (r.step(FAST_FINAL, &[&m], false).unwrap(), r.step(DEEP_FINAL, &[&r.step(SHRINK, &[&m], false).unwrap()], false).unwrap());
        for s in [&p, &q, &m, &fast, &deep] {
            assert!(r.verify(s));
            for i in 0..s.agg.acc.len() {
                let mut t = s.clone();
                t.agg.acc[i] ^= 1;
                assert!(!r.verify(&t));
            }
            let mut t = s.clone();
            t.agg.height += 1;
            assert!(!r.verify(&t));
        }
        // a proof for another circuit passes as a child on false hints, and every accumulator above it is then false
        let mut forged = Registry { circuits: r.circuits.clone(), steps: r.steps.clone(), counts: vec![], key: r.key };
        let weak = |c: &mut Cx| (1..5).for_each(|i| c.public(i, &c.ck(9)));
        forged.circuits[1] = Some(setup(&sh(0, ""), 1, weak).0);
        let w = witness(forged.circuit(1), weak).0;
        let mut s = Registry::leaf(1, [9; 4], prove(forged.circuit(1), &r.key, w, &[0; 4], false).unwrap());
        for id in [0, PAIR_OF[0], MERGE, SHRINK, DEEP_FINAL] {
            if id > 0 {
                assert!(r.step(id, &[&s], false).is_none_or(|t| !r.verify(&t)));
                s = forged.step(id, &[&s], false).unwrap();
            }
            assert!(forged.verify(&s) && !r.verify(&s));
        }
        // an altered child gives no witness; a child whose accumulator is false has another header
        for child in [&a, &m] {
            for i in (0..child.agg.proof.len()).step_by(97) {
                let mut t = child.clone();
                t.agg.proof[i] ^= 4;
                assert!(r.step(if child.agg.id == 1 { PAIR_OF[0] } else { FAST_FINAL }, &[&t], false).is_none_or(|s| !r.verify(&s)));
            }
        }
    }
}

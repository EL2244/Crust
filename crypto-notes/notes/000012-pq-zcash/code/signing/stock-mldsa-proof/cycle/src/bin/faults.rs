//! faults FORM DIR: planted faults, each with the outcome that it must have, on the circuits in DIR.
use ledger::fixture::Fixture;
use ledger::stamp::{Host, Prover};
use ledger::witness::Witness;
use ml_cycle::{ml::*, *};
use mldsa::native::{self, Sg, P, Q, S87};
use prover::cx::{Cx, Mode};
use prover::field::F;
use prover::hash::{bytes_of, words_from};
use prover::node::*;
use prover::prove::Coins;
use prover::verify::RingClaim;
use std::sync::Arc;

/// Keeps the children and the witness of the last step.
struct Keeping<'a>(&'a St<'a>, Option<(Vec<Object>, Witness)>);
impl Prover for Keeping<'_> {
    type Object = Object;
    fn step(&mut self, children: &[&Object], wit: &Witness) -> Object {
        self.1 = Some((children.iter().map(|a| (*a).clone()).collect(), wit.clone()));
        self.0.step(children, wit).unwrap()
    }
    fn bytes(&self, o: &Object) -> Vec<u8> {
        o.bytes()
    }
}

/// A prover that chooses the two values at the end of the fold so that the fold's last equation holds, or changes a hint.
#[derive(Clone, Copy)]
enum Lie {
    /// both values false
    Both,
    /// the value with this number true, and the whole error in the other
    Keep(usize),
    /// the hint on the region's table that comes after this many is false
    Hint(usize),
}
struct Liar<'a>(Box<dyn Oracle + 'a>, Lie);
impl Oracle for Liar<'_> {
    fn value(&mut self, c: &Claim) -> F {
        self.0.value(c)
    }
    fn fold(&mut self, d: Dims, c: &[Claim], mu: &[F], round: &mut dyn FnMut([F; 2]) -> F) -> F {
        self.0.fold(d, c, mu, round)
    }
    fn ring(&mut self, c: &RingClaim) -> F {
        let Lie::Hint(n) = &mut self.1 else { return self.0.ring(c) };
        *n = n.wrapping_sub(1);
        self.0.ring(c) + F::k((*n == usize::MAX) as u64)
    }
    fn fold_with(
        &mut self,
        d: Dims,
        c: (&[Claim], &[F], usize),
        r: &[(RingClaim, F)],
        n: usize,
        round: &mut dyn FnMut([F; 2], [F; 2]) -> F,
    ) -> Vec<F> {
        self.0.fold_with(d, c, r, n, round)
    }
    fn settle(&mut self, w: &[F], last: F, v: &mut [F]) {
        match self.1 {
            Lie::Both => (v[0], v[1]) = (v[0] + w[1], v[1] + w[0]),
            Lie::Keep(i) => v[1 - i] = (last + w[i] * v[i]) * w[1 - i].inv(),
            Lie::Hint(_) => (),
        }
    }
}
/// The table of a step, filled whether or not its checks pass.
fn filled(st: &St, children: &[&Object], wit: &Witness, oracle: &mut dyn Oracle) -> (Cx, Object) {
    let (s, id) = (&st.host.proofs, wit.id as u64);
    let (spec, app) = (s.frames.spec(id), st.host.relations.filling(wit));
    let coins = vec![7; if spec.shape.zk { s.frames.dims(spec.iota).coins() } else { 0 }];
    let inp = Inputs { key: s.key, children, root: wit.out, trapdoor: None, coins: &coins };
    let (mut c, ports, a) = s.frames.witness(id, &inp, oracle);
    app.fill(&mut c, &ports);
    (c, a)
}
/// A step by that prover, without the final check.
fn cheat(st: &St, children: &[&Object], wit: &Witness, lie: Lie) -> Object {
    let (s, id) = (&st.host.proofs, wit.id as u64);
    let (spec, (c, a)) = (s.frames.spec(id), filled(st, children, wit, &mut Liar(s.oracle(), lie)));
    assert!(c.ok);
    let table = c.finish(id).0;
    let attempt = |i: u64| s.prove(id, table.clone(), spec.shape.zk.then(|| Coins::from_key(&spec.shape, &[i; 8])), i).ok();
    Object { proof: (0..8).find_map(attempt).unwrap(), ..a }
}

/// A signature under a key with t1 = 0, which anyone can make: z, with one entry set to e, and n hints.
fn unkeyed(pk: &[u8], tr: &[u8], ctx: &[u8], y: &[u64; 4], e: i64, n: usize) -> Sg {
    let key = native::key(&S87, pk);
    let mut z: Vec<P> = (0..7).map(|i| (0..256).map(|j| (977 * i + 31 * j) % 1001 - 500).collect()).collect();
    z[3][17] = e;
    let h: Vec<Vec<bool>> = (0..8).map(|i| (0..256).map(|j| (256 * i + j) * 37 % 2048 < n).collect()).collect();
    let w = native::wapprox(&key, &z, &vec![0; 256]).concat();
    let w1: P = w.iter().zip(h.concat()).map(|(r, h)| native::use_hint(h, *r)).collect();
    Sg { ct: native::h(&[native::mu(tr, ctx, bytes_of(y)), native::pack(&w1, 4)].concat(), 64), z, h }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let ml = Arc::new(Ml::new(if a[1] == "X" { Form::X } else { Form::Y }));
    let net = network(&ml, &a[2]);
    let mut st = St::load(&ml, &net, &a[2]);
    st.host.proofs.narrow.iter_mut().filter(|p| p.circuit.id == ID).for_each(|p| p.force = true);
    let (st, stock) = (&st, net.stock.as_ref().unwrap());
    let mut wrong = 0;
    let mut show = |what: &str, accepted: bool, want: bool| {
        wrong += (accepted != want) as usize;
        println!("{what}: {}", if accepted { "accepted" } else { "refused" });
    };
    println!("form {}", a[1]);
    let (mut h, mut f) = (Host::new(&net, Keeping(st, None)), Fixture::new(&net, 1, 0, 0));
    let p = f.payments(&net).remove(0);
    let value = f.before(&mut h, &p);
    let stamp = f.after(&mut h, &p, &value);
    let (kids, rl) = h.prover.1.take().unwrap();
    let (msg, reply) = (p.approval.msg, &p.approval.sig);
    let verify = |x: &Object| st.host.proofs.frames.verify(&st.host.proofs.key, x, &mut *st.host.proofs.oracle());
    let release = |x: &Object| st.host.step(&[&kids[0], x], &rl).is_ok();
    let good = st.prove_ml(&msg, reply).unwrap();
    show("control: the payment", st.host.proofs.check(&stamp.node.object), true);
    show("control: ml, and rl on it", verify(&good) && release(&good), true);

    // valid proofs of ml for other statements
    let mut salted = reply.clone();
    salted[0] ^= 1;
    show("rl on the same signature under another salt", release(&st.prove_ml(&msg, &salted).unwrap()), false);
    let other = stock.reply(&[5; 4], reply[..4].try_into().unwrap(), &msg, &[0; 4]);
    show("rl on another key's signature", release(&st.prove_ml(&msg, &other).unwrap()), false);
    show("rl on the filler", release(&st.prove_ml(&[0; 4], &stock.reply(&[0; 4], &[0; 4], &[0; 4], &[0; 4])).unwrap()), false);
    show("rl on a claimed output", release(&Object { out: good.out, ..st.prove_ml(&msg, &other).unwrap() }), false);
    show("rl with its children exchanged", st.host.step(&[&good, &kids[0]], &rl).is_ok(), false);
    show("ml as the root", st.host.proofs.check(&good), false);

    // proofs of ml forced on tables that fail the region's constraints
    let (b, salt) = (&bytes_of(reply)[32..], reply[..4].try_into().unwrap());
    let w = ml.words(&b[..PK_BYTES], &msg, &b[PK_BYTES..][..SIG_BYTES]).unwrap();
    let mut places = vec![("the message", ml.q.msg), ("z", ml.q.z[2][1].w), ("v", ml.q.v[5][3].w + 2), ("the marks", ml.q.rej)];
    places.extend([("tr", ml.q.tr), ("the expanded key", ml.q.key[9][2].w + 1), ("the last word", w.len() as u32 - 1)]);
    for (name, at) in places {
        for again in [false, true] {
            let mut bad = w.clone();
            bad[at as usize] ^= 1 << 7;
            if again {
                ml.region.run(&mut bad);
            }
            if ml.region.holds(&bad) {
                continue;
            }
            let x = st.prove_words(bad, salt).unwrap();
            show(
                &format!("ml with a bit of {name} changed{}", if again { ", derived words remade" } else { "" }),
                verify(&x) || release(&x),
                false,
            );
        }
    }
    // the bounds of the standard, met exactly and missed by one
    let (mut weak, z) = (vec![0; PK_BYTES], S87.zmax());
    weak[0] = 1;
    let tr = native::h(&weak, 64);
    for (name, e, n, want) in [
        ("z at its largest", z, 0, true),
        ("z at its least", -z, 0, true),
        ("z above its bound", z + 1, 0, false),
        ("z below its bound", -z - 1, 0, false),
        ("75 hints", 0, 75, true),
        ("76 hints", 0, 76, false),
    ] {
        let w = ml.words_of(&weak, &msg, &unkeyed(&weak, &tr, CTX, &msg, e, n)).unwrap();
        show(&format!("ml with {name}"), verify(&st.prove_words(w, salt).unwrap()), want);
    }
    // one coefficient of v takes its representative below zero, which is a hint, or a third one, at q or more
    for (name, by, want) in [("a hint by v - q", -Q, true), ("a third representative v + q", Q, false)] {
        let (key, mut sg) = (native::key(&S87, &weak), unkeyed(&weak, &tr, CTX, &msg, 0, 0));
        let r = native::wapprox(&key, &sg.z, &vec![0; 256]);
        let mut v: Vec<P> = r.iter().map(|r| r.iter().map(|r| native::vrep(false, *r)).collect()).collect();
        *v.iter_mut().flatten().find(|v| (0..8191).contains(*v)).unwrap() += by;
        let w1: P = v.iter().flatten().map(|v| v & 15).collect();
        sg.ct = native::h(&[native::mu(&tr, CTX, bytes_of(&msg)), native::pack(&w1, 4)].concat(), 64);
        let (mut w, c) = (ml.words_of(&weak, &msg, &sg).unwrap(), native::ball(60, &native::h(&sg.ct, 136)).unwrap().0);
        ml.q.x.as_ref().unwrap().fill(&mut w, &[&sg.z[..], &[c]].concat(), &v, &ml.q.export(&key));
        ml.region.run(&mut w);
        show(&format!("ml with {name}"), verify(&st.prove_words(w, salt).unwrap()), want);
    }
    // the device's tr on that key: form X refuses it, and in form Y it opens another leaf word
    let theirs = native::h(&b[..PK_BYTES], 64);
    let mut mixed = ml.words_of(&weak, &msg, &unkeyed(&weak, &theirs, CTX, &msg, 0, 0)).unwrap();
    mixed[ml.q.tr as usize..][..8].copy_from_slice(&words_from(&theirs));
    ml.region.run(&mut mixed);
    let x = st.prove_words(mixed, salt).unwrap();
    show("ml with the device's tr on a key under which anyone signs", verify(&x), ml.form == Form::Y);
    show("rl on it", release(&x), false);
    // tables that fail one row of the glue
    let mut foreign = ml.words_of(&weak, &msg, &unkeyed(&weak, &tr, b"pq-ml", &msg, 0, 0)).unwrap();
    foreign[ml.q.usew() as usize] = cx_word(b"pq-ml");
    ml.region.run(&mut foreign);
    assert!(ml.region.holds(&foreign));
    show("ml on a signature under another context", verify(&st.prove_words(foreign, salt).unwrap()), false);
    let glue = |w: Vec<u64>| {
        let table = leaf(&st.host.proofs.frames, &ml, &net, Mode::Witness, &st.host.proofs.key, w, salt).0.finish(ID).0;
        st.host.proofs.narrow.iter().find(|p| p.circuit.id == ID).unwrap().circuit.failures(&table).is_empty()
    };
    show("control: the glue of ml", glue(w.clone()), true);
    show("the glue of ml, with the word of ones set to zero", glue([&[0], &w[1..]].concat()), false);
    let mut frames = st.host.proofs.frames.clone();
    frames.specs.iter_mut().filter(|s| s.id == ID).for_each(|s| s.rank = 1);
    let (c, a) = leaf(&frames, &ml, &net, Mode::Witness, &st.host.proofs.key, w.clone(), salt);
    let x = Object { proof: st.host.proofs.prove(ID, c.finish(ID).0, None, 0).unwrap(), ..a };
    show("ml with the rank 1", verify(&x) || release(&x), false);
    let mut x = good.clone();
    x.proof[700] ^= 1;
    show("ml with a changed proof", verify(&x) || release(&x), false);
    let rows = |x: &Object| {
        let table = filled(st, &[&kids[0], x], &rl, &mut *st.host.proofs.oracle()).0.finish(11).0;
        st.host.proofs.narrow.iter().find(|p| p.circuit.id == 11).unwrap().circuit.failures(&table).is_empty()
    };
    let changed = |i: usize| {
        let mut x = good.clone();
        x.proof[i] ^= 1 << (i % 64);
        x
    };
    show("control: the glue of rl", rows(&good), true);
    show(
        "the glue of rl, on any of every 97th word of ml changed",
        (0..good.proof.len()).step_by(97).any(|i| rows(&changed(i))),
        false,
    );
    show("the glue of rl, on another key's signature", rows(&st.prove_ml(&msg, &other).unwrap()), false);

    let point = |n| filled(st, &[&kids[0], &good], &rl, &mut Liar(st.host.proofs.oracle(), Lie::Hint(n))).1.acc[..3].to_vec();
    show("the same point of rl's fold under another v3 or v4", point(0) == point(2) || point(1) == point(2), false);

    // the two values
    let n = stamp.node.object.acc.len();
    for (name, at) in [("v", n - 6), ("v'", n - 3)] {
        let mut x = (*stamp.node.object).clone();
        x.acc[at] ^= 1;
        show(&format!("the payment with {name} changed"), st.host.proofs.check(&x), false);
    }
    let master = |x: &Object| st.host.proofs.frames.check_master(&st.host.proofs.key, x, &mut *st.host.proofs.oracle());
    let seal = Witness::new(65, rl.out, vec![]);
    let both = cheat(st, &[&kids[0], &good], &rl, Lie::Both);
    show("rl with two false values that meet the fold's equation", st.host.proofs.check(&both), false);
    let (moved, back) = (cheat(st, &[&both], &seal, Lie::Keep(0)), cheat(st, &[&both], &seal, Lie::Keep(1)));
    show("its block proof, with the whole error in v'", st.host.proofs.check(&moved), false);
    show("the same, if Check left out the region's table", master(&moved), true);
    show("its block proof, with the whole error in v", st.host.proofs.check(&back), false);
    show(
        "control: that prover on true claims",
        st.host.proofs.check(&cheat(st, &[&stamp.node.object], &seal, Lie::Keep(0))),
        true,
    );
    println!("{wrong} outcomes differ from those wanted");
    std::process::exit((wrong > 0) as i32);
}

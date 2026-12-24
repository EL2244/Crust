//! The circuit builder: its three modes agree, and its constraints fix every word that a gadget computes.
use prover::cx::*;
use prover::field::F;
use prover::hash::compress64;
use prover::matrix::{Circuit, Table};
use prover::shape::{Ring, Shape};
use std::collections::BTreeSet;

/// Eight blocks and 32 rows a lane.
fn small() -> Shape {
    Shape::from_words(&[3, 52, 1, 0, 0, 1, 3 << 32 | 32, 1, 6, 4, 4, 0])
}
/// The circuit, the table, what set-up took, and what the code returns in set-up mode. The modes must give the same table and verdict.
fn build<T>(sh: &Shape, f: impl Fn(&mut Cx) -> T) -> (Circuit, Table, Trace, T, bool) {
    let run = |mode| {
        let mut c = Cx::new(mode, sh);
        c.trace.on = mode == Mode::Setup;
        let r = f(&mut c);
        let (trace, ok) = (c.trace.clone(), c.ok);
        let (t, circuit) = c.finish(5);
        (circuit, t, trace, r, ok)
    };
    let (s, mut w, n) = (run(Mode::Setup), run(Mode::Witness), run(Mode::Native));
    assert!(s.1.w == w.1.w && s.4 == w.4 && s.4 == n.4);
    // a wide call's upper half is left to the prover, unless it is read
    for &u in &s.2.calls {
        computed(&w.1, u, sh.wide()).iter().for_each(|&(x, v)| w.1.set(x, if w.1.get(x) == 0 { v } else { w.1.get(x) }));
    }
    (s.0.unwrap(), w.1, s.2, s.3, s.4)
}
/// The words that the bit constraints of a block compute from the others (Lemma 1 of the format).
fn computed(t: &Table, u: u32, wide: bool) -> Vec<(u32, u64)> {
    let w = |j: usize| t.get(256 * u + j as u32);
    let (ctl, mut o) = (w(J_LF), vec![]);
    if ctl >> CTL & 1 == 1 {
        let h =
            compress64(&std::array::from_fn(|i| w(J_CV + i)), &std::array::from_fn(|i| w(J_M + i)), w(J_T), ctl & 0xff_0000_00ff);
        let upper = if wide { Some(J_HI) } else { (ctl >> 63 == 1).then_some(J_CUR) };
        o.extend((0..4).map(|i| (J_OUT + i, h[0][i])).chain(upper.iter().flat_map(|j| (0..4).map(move |i| (j + i, h[1][i])))));
    }
    if !wide {
        let (x, y, cin) = (w(J_X), w(J_Y), w(J_CO) & 2);
        let s = x as u128 + y as u128 + cin as u128 / 2;
        o.extend([(J_C, s as u64 ^ x ^ y), (J_CO, (s >> 64) as u64 | cin), (J_AND, x & y)]);
    }
    o.iter().map(|&(j, v)| (256 * u + j as u32, v)).collect()
}
/// Whether the glue and these blocks hold.
fn holds(c: &Circuit, t: &Table, blocks: &[u32]) -> bool {
    let block = |&u: &u32| {
        let w = |j: usize| t.get(256 * u + j as u32);
        let piece = |i: usize| if i < 4 { J_CV + i } else { J_M + i - 4 };
        let selects = (0..12).all(|i| w(J_LF) >> (CTL as usize + 1 + i / 2) & 1 == 0 || w(piece(i)) == w(J_CUR + i % 4));
        selects && computed(t, u, c.sh.wide()).iter().all(|&(col, v)| t.get(col) == v)
    };
    blocks.iter().all(block) && c.failures(t).is_empty()
}
fn col(k: &Kv) -> u32 {
    k.column().unwrap()
}
/// The table with these words changed, and the outputs of their blocks computed again.
fn changed(c: &Circuit, t: &Table, words: &[(u32, u64)]) -> Table {
    let mut t = t.clone();
    words.iter().for_each(|&(x, v)| t.set(x, v));
    for &(x, _) in words {
        let redo = computed(&t, x / 256, c.sh.wide());
        redo.iter().filter(|r| r.0 != x || x as usize % 256 == J_CO).for_each(|&(y, v)| t.set(y, v));
    }
    t
}

/// Every gadget once, with an output that nothing else reads. Returns the words that may change alone.
fn gadgets(c: &mut Cx) -> Vec<u32> {
    let word = |c: &mut Cx, v: u64| {
        let w = c.word(v);
        c.eqk(&w, &c.ck(v));
        w
    };
    let k: Vec<Kv> = (0..12).map(|i| word(c, 0x9e3779b97f4a7c15u64.wrapping_mul(i + 1))).collect();
    let e: Vec<Fv> = k.chunks(3).map(Fv::pack).collect();
    c.mul(&e[0], &e[1]);
    c.mul_add(&e[0], &e[1], &e[2]);
    c.dot((0..19).map(|i| (&e[i % 4], &e[i / 5])), &e[3]);
    c.div(&e[0], &e[1]);
    (1..5).for_each(|i| _ = c.mulk(&k[0], &k[i]));
    (1..5).for_each(|i| _ = c.mulk(&k[i + 1], &k[7]));
    let p = c.elem(e[2].v * e[3].v);
    c.enforce(&e[2], &e[3], &p);
    let p = c.elem(e[0].v * e[3].v + e[1].v * e[1].v);
    c.dot_is(&[(&e[0], &e[3]), (&e[1], &e[1])], &p);
    let p = c.elem(e[1].v);
    c.eq(&p, &e[1]);
    let low = word(c, 0x1234);
    let b = c.bits(&low, 2, 14);
    c.selk(&b[0], &k[0], &k[1]);
    let (x, y) = (word(c, 7), word(c, 9));
    for (x, y) in [(&x, &y), (&y, &x), (&x, &x)] {
        let (l, want) = (c.less(&[x.clone()], &[y.clone()]), c.ck((x.v() < y.v()) as u64));
        c.eqk(&l, &want);
    }
    let mut free = vec![];
    if !c.wide() {
        let l = c.less(&k[..2], &k[2..4]);
        assert_eq!(l.v() == 1, (k[1].v(), k[0].v()) < (k[3].v(), k[2].v()));
        for cin in &b[..2] {
            let (s, co, and) = c.alu(&k[0], &k[1], cin);
            let sum = k[0].v() as u128 + k[1].v() as u128 + cin.v() as u128;
            assert_eq!([s.v(), co.v(), and.v()], [sum as u64, (sum >> 64) as u64, k[0].v() & k[1].v()]);
        }
        // an adder that serves for its AND leaves the carry in free
        free.extend(c.and(&k[2], &k[3]).column().map(|x| x - (J_AND - J_CO) as u32));
    }
    let (t, lf) = (c.ck(3), c.ck(40 | 27 << 32));
    let input = std::array::from_fn(|i| if i < 9 { In::Wire(&k[i]) } else { In::Zero });
    c.compress(&t, &lf, &input, None);
    c.compress64(&t, lf.v(), &input);
    let fresh = c.compress(&t, &lf, &std::array::from_fn(|i| if i == 5 { In::New(1) } else { input[i] }), None).0;
    free.extend(fresh[5].column());
    for (side, b) in [(1, &b[0]), (0, &b[1])] {
        let o = c.node(&t, 64 | 27 << 32, &dv(&k), &dv(&k[4..]), b, &[1, 2, 3, 4]);
        free.extend(o[0].column().iter().flat_map(|x| (0..4).map(move |i| x - (J_OUT - J_M) as u32 + 4 * (1 - side) + i)));
    }
    c.public(2, &k[5]);
    free
}
/// Changes each word that the code took, one at a time. Returns those that can change.
fn loose(c: &Circuit, t: &Table, trace: &Trace) -> BTreeSet<u32> {
    let zb = c.sh.zb() as u32;
    let cur = |u: &u32| if t.get(256 * u + J_LF as u32) >> (CTL + 1) != 0 { J_CUR..J_OUT } else { 0..0 };
    let calls =
        trace.calls.iter().flat_map(|u| (J_T..J_CUR).chain(cur(u)).chain(J_OUT..J_OUT + 4).map(move |j| 256 * u + j as u32));
    let adders = trace.adders.iter().flat_map(|u| (J_X..J_AND + 1).map(move |j| 256 * u + j as u32));
    let upper = trace.upper.iter().flat_map(|u| (0..4).map(move |i| 256 * u + if c.sh.wide() { J_HI } else { J_CUR } as u32 + i));
    let blocks: Vec<u32> = trace.calls.iter().chain(&trace.adders).copied().collect();
    assert!(holds(c, t, &blocks));
    let all =
        trace.words.iter().copied().chain(calls).chain(upper).chain(adders).chain((2..3).map(|i| 256 * zb + J_M as u32 + i));
    let moves = |x: &u32| {
        let other = |d: u64| changed(c, t, &[(*x, t.get(*x) ^ d)]);
        [1, 2, 1 << 9, 1 << 56, 1 << 58, 1 << 63].map(other).iter().any(|u| u.get(*x) != t.get(*x) && holds(c, u, &blocks))
    };
    all.filter(moves).collect()
}

#[test]
fn every_computed_word_is_fixed() {
    for sh in [Shape::seal(), Shape::pool(), Shape::mid()] {
        let (c, t, trace, free, ok) = build(&sh, gadgets);
        assert!(ok);
        assert_eq!(loose(&c, &t, &trace), free.into_iter().collect());
    }
}

#[test]
fn copies_share_their_constraints() {
    for sh in [Shape::seal(), Shape::mid()] {
        let (c, t, trace, free, ok) = build(&sh, |c| {
            c.parallel(30, 4);
            let s = c.word(5);
            c.eqk(&s, &c.ck(5));
            let each = |c: &mut Cx| {
                c.mulk(&s, &s);
                gadgets_inside(c)
            };
            (0..4).flat_map(|i| c.copy(i, each)).collect::<Vec<_>>()
        });
        assert!(ok && c.kb == 2 && c.rows(0) > 0);
        assert_eq!(loose(&c, &t, &trace), free.into_iter().collect());
    }
}
fn gadgets_inside(c: &mut Cx) -> Vec<u32> {
    let (t, lf, w) = (c.ck(0), c.ck(8 | 11 << 32), c.word(77));
    c.bits(&w, 0, 7);
    let (i, o) = c.compress(&t, &lf, &std::array::from_fn(|i| if i == 4 { In::Wire(&w) } else { In::Zero }), None);
    c.mul(&Fv::pack(&o), &Fv::pack(&i[3..]));
    vec![]
}
#[test]
#[should_panic(expected = "the copies differ")]
fn copies_that_differ() {
    let mut c = Cx::new(Mode::Setup, &Shape::seal());
    c.parallel(8, 2);
    (0..2).for_each(|i| c.copy(i, |c| (0..=i).for_each(|_| _ = c.bit(false))));
    c.finish(5);
}

#[test]
#[should_panic(expected = "glue may not read")]
fn rows_stay_outside_the_mask_zone() {
    let mut c = Cx::new(Mode::Setup, &Shape::pool());
    c.eqk(&c.at(256 * 63 + 200), &c.ck(0));
    c.finish(5);
}

#[test]
#[should_panic(expected = "without its form")]
fn values_have_forms() {
    let mut c = Cx::new(Mode::Setup, &Shape::seal());
    let (a, mut b) = (c.elem(F::Y), Fv::default());
    b.v = F::ONE;
    c.mul(&a, &b);
}

/// Changes of several words at once, which a sum alone would let through.
#[test]
fn forgeries() {
    let sh = Shape::seal();
    // 2 = 2 * 1 + 0 * 2, with a first bit that is no bit
    let (c, t, _, b, _) = build(&sh, |c| {
        let w = c.ck(2);
        c.bits(&w, 0, 2)
    });
    assert!(holds(&c, &t, &[]) && !holds(&c, &changed(&c, &t, &[(col(&b[0]), 2), (col(&b[1]), 0)]), &[]));
    // equal errors in constraints that share a row
    type Code = fn(&mut Cx, &[Kv], usize) -> Kv;
    let kinds: [Code; 4] = [
        |c, k, i| {
            let w = c.word(k[i].v());
            c.eqk(&w, &k[i]);
            w
        },
        |c, k, i| c.mulk(&k[3], &k[i]),
        |c, k, i| c.mulk(&k[i], &k[3]),
        |c, k, i| c.mulk(&k[i], &k[i + 1]),
    ];
    for f in kinds {
        let (c, t, _, o, _) = build(&sh, |c| {
            let k: Vec<Kv> = (0..4).map(|i| c.word(i + 11)).collect();
            (0..3).map(|i| f(c, &k, i)).collect::<Vec<_>>()
        });
        assert_eq!([0, 3, S_DC].map(|s| c.rows(s)).iter().sum::<usize>(), 1 + 3);
        for m in 1..8 {
            let e: Vec<_> = (0..3).filter(|i| m >> i & 1 == 1).map(|i| (col(&o[i]), o[i].v() ^ 6)).collect();
            assert!(!holds(&c, &changed(&c, &t, &e), &[]));
        }
    }
    // a node on another digest, in cur and in the message alike
    let (c, t, trace, _, _) = build(&sh, |c| {
        let (z, d) = (Kv::default(), c.cd(&[1, 2, 3, 4]));
        c.node(&z, 64, &d, &d, &z, &[0; 4]);
    });
    let at = |j: usize| (256 * trace.calls[0] + j as u32, 9);
    assert!(holds(&c, &t, &trace.calls) && !holds(&c, &changed(&c, &t, &[at(J_CUR), at(J_M)]), &trace.calls));
    // a comparison turned by the carry in
    let (c, t, trace, _, _) = build(&sh, |c| {
        let (x, l) = (c.ck(4), c.word(0));
        let r = c.less(&[x.clone()], &[x]);
        c.eqk(&l, &r);
    });
    let (l, co) = (trace.words[0], 256 * trace.adders[0] + J_CO as u32);
    assert!(holds(&c, &t, &trace.adders) && !holds(&c, &changed(&c, &t, &[(co, 0), (l, 1)]), &trace.adders));
}

/// What the native mode refuses, the constraints refuse.
#[test]
fn false_inputs() {
    let checks: [fn(&mut Cx, &[Kv]); 12] = [
        |c, k| c.enforce(k[0].f(), k[1].f(), k[2].f()),
        |c, k| c.enforcek(&k[0], &k[1], &k[2]),
        |c, k| c.dot_is(&[(k[0].f(), k[1].f()), (k[1].f(), k[1].f())], k[2].f()),
        |c, k| c.zero(k[0].f()),
        |c, k| c.zero(&k[0].f().scale(F::Y)),
        |c, k| c.zero(&k[0].f().scale(F::Y2)),
        |c, k| c.eqd(k, &[&k[..3], &k[..1]].concat()),
        |c, k| _ = c.bits(&k[0], 0, 16),
        |c, k| _ = c.bits(&k[1], 1, 64),
        |c, k| _ = c.div(k[0].f(), k[3].f()),
        |c, k| _ = if c.wide() { c.less(&k[..1], &k[1..2]) } else { c.alu(&k[0], &k[1], &k[2]).0 },
        |c, k| {
            let (z, e) = (c.ck(0), c.ck(4));
            c.compress(&z, &z, &[In::New(9); 12], Some((&dv(k), e)));
        },
    ];
    for (sh, f) in [Shape::seal(), Shape::mid()].iter().flat_map(|s| checks.map(|f| (s, f))) {
        let (c, t, trace, _, ok) = build(sh, |c| {
            let k = [1 << 16, 3, 4, 0].map(|v| c.word(v));
            f(c, &k)
        });
        assert!(!ok && !holds(&c, &t, &[trace.calls, trace.adders].concat()));
    }
}

/// Rows that move from a full lane to another still bind.
#[test]
fn full_lanes() {
    let lanes: [fn(&mut Cx, &Kv); 3] =
        [|c, w| c.enforcek(w, w, w), |c, w| c.eqk(w, &c.ck(1)), |c, w| c.enforce(w.f(), w.f(), w.f())];
    for (f, n) in lanes.iter().zip([110, 110, 60]) {
        let (c, t, _, w, _) = build(&small(), |c| {
            let w: Vec<Kv> = (0..n).map(|_| c.word(1)).collect();
            w.iter().for_each(|w| f(c, w));
            w
        });
        assert!(holds(&c, &t, &[]) && [0, 3, S_DC].iter().all(|&s| c.rows(s) <= 32));
        assert!(w.iter().all(|w| !holds(&c, &changed(&c, &t, &[(col(w), 2)]), &[])));
    }
}
fn flat() -> Shape {
    Shape { ring: Some(Ring { base: 1, end: 2, s: 2, e: 0, kc: 0, table: 0 }), ..small() }
}
/// A circuit whose region has no product lane has no sums of products either. Single products and linear rows go to the product rows.
#[test]
fn without_sums() {
    let (c, t, _, w, _) = build(&flat(), |c| {
        let w: Vec<Kv> = (0..110).map(|_| c.word(1)).collect();
        w[..6].iter().for_each(|w| c.enforcek(w, w, w));
        w[6..10].iter().for_each(|w| c.enforce(w.f(), w.f(), w.f()));
        w[10..].iter().for_each(|w| c.eqk(w, &c.ck(1)));
        w
    });
    assert!(holds(&c, &t, &[]) && c.rows(S_DC) == 0);
    assert!(w.iter().all(|w| !holds(&c, &changed(&c, &t, &[(col(w), 2)]), &[])));
}
#[test]
#[should_panic(expected = "a sum of products")]
fn without_sums_refuses_one() {
    let mut c = Cx::new(Mode::Setup, &flat());
    let (a, b) = (c.elem(F::ONE), c.elem(F::ONE));
    c.dot([(&a, &b), (&b, &b)], &a);
    c.finish(5);
}

#[test]
fn files() {
    let (c, ..) = build(&Shape::seal(), gadgets);
    let w = c.to_words();
    assert!(Circuit::from_words(&c.sh, &w).to_words() == w);
    // the first entry of the first plain list
    let at = 8 + 2 * NS + 2 + c.top[0].rows();
    let bad: [&dyn Fn(&mut Vec<u64>); 7] = [
        &|w| w.push(0),
        &|w| w[2] += 1,
        &|w| w[at] += 1 << 32,
        &|w| w[at] = 165,
        &|w| w[at] = 208,
        &|w| w[at] = 256 * c.sh.cap() as u64 + 170,
        &|w| w[at - 1] -= 1,
    ];
    for f in bad {
        let mut v = w.clone();
        f(&mut v);
        assert!(std::panic::catch_unwind(|| Circuit::from_words(&Shape::seal(), &v)).is_err());
    }
}

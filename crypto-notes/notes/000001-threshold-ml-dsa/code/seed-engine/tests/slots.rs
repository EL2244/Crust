//! Slots as transport: honest batches, and moves that are refused under all rules and work with one rule left out.
mod common;

use common::moves::{NOBODY, SEEDS, change, pair, play};
use common::programs::{Part, Spread, all, spare};
use common::{End, Moves, Play, Turn, bit, dealt, generated, honest};
use harness::Meter;
use mldsa::{Q, ring};
use seed_engine::keys::{Keys, Terms};
use seed_engine::lab::Data;
use seed_engine::program::{Factors, Family, Form, Parties, Plan, Program, Ring, Wire};
use seed_engine::run::Run;
use seed_engine::{Abort, fq, rule, wire};

#[test]
fn honest_batches_give_true_values_for_a_share_of_a_bit() {
    for f in 1..5 {
        let (t, mut m) = (spare(f), Meter::new(3 * f + 1));
        let keys = if f == 2 { generated(&mut m, &t, SEEDS) } else { dealt(&t, SEEDS) };
        let t = keys[0].terms;
        let p = Spread::new(&t, 1000);
        assert_eq!(p.wrong(&honest(&mut m, &keys, &p, SEEDS, 0).unwrap()), (0, 0));
        assert!(p.plan.sent(1, 0) <= 128 + 98 && p.plan.replied(1, t.n - 1) > (125 + 86) * t.slots);
        assert_eq!(Keys::decode(&keys[1].encode()).unwrap().encode(), keys[1].encode());
        // All keys of a holder differ, those for covers too.
        let store = keys[1].encode();
        let mut each: Vec<_> = store[132..store.len() - 193].chunks(32).collect();
        each.sort();
        assert!(!t.covers_of(1).is_empty() && each.windows(2).all(|w| w[0] != w[1]));
    }
}

#[test]
fn false_replies_in_each_slot() {
    let p = Spread::new(&spare(2), 80);
    for part in &p.parts {
        let lie = || change(&p, p.plan.place_of(part.z), None, |b| b[1] ^= 5);
        let end = pair(&p.terms, &p, rule::KEPT_ROWS, 1, &NOBODY, None, &|| Box::new(lie()));
        assert_eq!(p.wrong(&end), (2, 0));
        let lie = || change(&p, p.plan.place_of_public(part.shown), None, |b| b[1] ^= 5);
        let end = pair(&p.terms, &p, rule::OPEN_ROWS, 1, &NOBODY, None, &|| Box::new(lie()));
        assert_eq!(p.wrong(&end), (0, 2));
        let lie = || change(&p, p.plan.place_of_public(part.square), None, |b| b[0] ^= 1);
        let end = pair(&p.terms, &p, rule::OPEN_ROWS, 1, &NOBODY, None, &|| Box::new(lie()));
        assert_eq!(p.wrong(&end), (0, 1));
    }
}

#[test]
fn flips_in_two_slots_cancel() {
    let p = Spread::new(&spare(2), 80);
    let lie = || {
        let [mut a, mut b] = [1, 2].map(|s| change(&p, p.plan.place_of(p.parts[s].z), None, |b| b[1] ^= 5));
        move |turn: Turn| {
            a(Turn { step: turn.step, sent: turn.sent, replies: turn.replies, runs: turn.runs });
            b(turn)
        }
    };
    assert_eq!(p.wrong(&pair(&p.terms, &p, rule::ROW_WEIGHTS, 1, &NOBODY, None, &|| Box::new(lie()))).0, 4);
}

#[test]
fn a_split_reply_fails() {
    let p = Spread::new(&spare(2), 80);
    let with = |rules, lie: &mut dyn FnMut(Turn)| {
        play(&p.terms, &p, 0, Moves { rules, enter: &NOBODY, alter: None, lie }).passed(&[0, 1, 2, 3, 4])
    };
    let mut split = change(&p, p.plan.place_of(p.parts[1].z), Some(0), |b| b[1] ^= 5);
    assert_eq!((with(0, &mut |_| {}), with(0, &mut split)), (5, 0));
}

#[test]
fn false_ties_in_each_slot() {
    let p = Spread::new(&spare(2), 80);
    for s in 0..3 {
        let w = p.parts[s].bits[3];
        let enter = |me: usize, run: &mut Run| {
            if me == 6 && run.done() == 0 {
                run.enter_bits(w, run.known_bits(w).iter().map(|x| x ^ 1).collect());
            }
        };
        pair(&p.terms, &p, rule::LINK_SUMS, 1, &enter, None, &|| Box::new(|_| {}));
        // The dealer proves on the true bits, and so its last claim is false in this slot alone.
        let both = |me: usize, run: &mut Run| {
            enter(me, run);
            if me == 6 && run.done() == 1 {
                *run.values_mut(w) = Data::Words(p.planes(run, s).remove(3));
            }
        };
        pair(&p.terms, &p, rule::TREE_LAST, 1, &both, None, &|| Box::new(|_| {}));
    }
}

/// The cheaters 5 and 6 know all factors but one, and test a guess of it on the bundles of round 1.
#[test]
fn a_false_guess_is_ruled_out_without_covers() {
    let (t, mut program) = (spare(2), Program::new(&spare(2), all(&spare(2))));
    let (e, mut parts) = (t.small(), Vec::new());
    for s in 0..3 {
        program.turn_to(s);
        let [x, y] = [0; 2].map(|_| program.source(Family::All, Ring::Bit, 32));
        let z = program.keep(Form::product(x, y, None), 127, 0);
        [x, y, z].iter().for_each(|&w| program.output(w));
        let shown = program.given_public(1, 0);
        parts.push(Part { x, y, z, xi: x, bits: Vec::new(), shown, root: x, square: shown });
    }
    struct Bare(Spread);
    impl Play for Bare {
        fn plan(&self) -> &Plan {
            &self.0.plan
        }
        fn before(&self, _: usize, _: &mut Run) -> Result<(), Abort> {
            Ok(())
        }
    }
    let p = Bare(Spread { terms: t, plan: program.finish().unwrap(), parts });
    let fits = |rules, flip: u8| {
        let mut sent = Vec::new();
        let mut lie = |turn: Turn| sent.push(turn.sent.to_vec());
        let end = play(&t, &p, 0, Moves { rules, enter: &NOBODY, alter: None, lie: &mut lie });
        let over = |at: &[(u8, u8)], x: u8| {
            let others = |i: usize| (0..at.len()).filter(move |&k| k != i);
            let basis =
                |i| others(i).fold(1, |l, k| e.mul(l, e.mul(x ^ at[k].0, e.inverse(at[i].0 ^ at[k].0))));
            (0..at.len()).fold(0, |sum, i| sum ^ e.mul(at[i].1, basis(i)))
        };
        // What is left of point 0 of each bundle, under the guess for lane 0 of slot 1.
        let left = |j: usize| {
            let mut out = (0..4).fold(0, |x, c| x | (sent[1][j][c] & 1) << c);
            for (s, part) in p.0.parts.iter().enumerate() {
                let unit: Vec<_> = (0..3).map(|k| (t.slot(k), (k == s) as u8)).collect();
                for b in 0..4 {
                    let value = |w| bit(&p.0.read(&end, s, w, 7), 8 * b) as u8;
                    let point = |w, c: usize| {
                        (0..4).fold(0, |x, d| x | (bit(&end.run(c).bits(w)[d..], 8 * b) as u8) << d)
                    };
                    let at = |w, v| over(&[(t.slot(s), v), (6, point(w, 5)), (7, point(w, 6))], j as u8 + 1);
                    let (x, y) = (value(part.x) ^ (flip & (s == 1 && b == 0) as u8), value(part.y));
                    let reply = value(part.z) ^ end.relay_reply(&sent, &t, s, b);
                    let mask = at(part.z, x & y) ^ reply ^ value(part.z);
                    let form = e.mul(at(part.x, x), at(part.y, y)) ^ mask;
                    out ^= e.mul(over(&unit, j as u8 + 1), e.mul(1 << b, form));
                }
            }
            out
        };
        let left: Vec<_> = (0..7).map(|j| (j as u8 + 1, left(j))).collect();
        let word = (0..3).all(|s| over(&left, t.slot(s)) == 0);
        word && left.iter().all(|x| x.1 == 0) == (rules != 0)
    };
    assert_eq!(
        [fits(0, 0), fits(0, 1), fits(rule::COVERS, 0), fits(rule::COVERS, 1)],
        [true, true, true, false]
    );
}

struct Given(Plan, Option<(Wire, Wire)>);

impl Play for Given {
    fn plan(&self) -> &Plan {
        &self.0
    }

    fn before(&self, _: usize, run: &mut Run) -> Result<(), Abort> {
        if let (Some((from, to)), 0) = (self.1, run.done()) {
            run.give_bits(to, run.bits(from).to_vec());
        }
        Ok(())
    }
}

/// The cheaters 5 and 6 test a guess of the sign of a root on the bundles of its square.
#[test]
fn a_false_root_is_ruled_out_without_covers() {
    let (t, mut program) = (spare(2), Program::new(&spare(2), all(&spare(2))));
    let roots: Vec<_> = (0..3)
        .map(|s| {
            program.turn_to(s);
            let (root, here) = program.paired(1);
            program.open(Form::product(here, here, None), 127, 0);
            (root, here)
        })
        .collect();
    let p = Given(program.finish().unwrap(), None);
    let fits = |rules, flip: bool| {
        let mut sent = Vec::new();
        let mut lie = |turn: Turn| sent.push(turn.sent.to_vec());
        let end = play(&t, &p, 0, Moves { rules, enter: &NOBODY, alter: None, lie: &mut lie });
        let over = |at: &[(u32, u32)], x: u32| {
            let factor = |i: usize, k: usize| {
                ring::mul(ring::sub(x, at[k].0), fq::inverse(ring::sub(at[i].0, at[k].0)))
            };
            let basis = |i| (0..at.len()).filter(|&k| k != i).fold(1, |l, k| ring::mul(l, factor(i, k)));
            (0..at.len()).fold(0, |sum, i| ring::add(sum, ring::mul(at[i].1, basis(i))))
        };
        let slot = |s: usize| (Q - s as u32) % Q;
        let left = |j: usize| {
            let mut out = wire::take_residues(&sent[1][j][..3], 1).unwrap()[0];
            for (s, &(root, here)) in roots.iter().enumerate() {
                let value = end.residues(root, 7)[0];
                let guess = if flip && s == 1 { Q - value } else { value };
                let point = |c: usize| (c as u32 + 1, end.run(c).residues(here)[0]);
                let x = over(&[(slot(s), guess), point(5), point(6)], j as u32 + 1);
                let unit: Vec<_> = (0..3).map(|k| (slot(k), (k == s) as u32)).collect();
                out = ring::sub(out, ring::mul(over(&unit, j as u32 + 1), ring::mul(x, x)));
            }
            (j as u32 + 1, out)
        };
        let left: Vec<_> = (0..7).map(left).collect();
        let (word, zero) = ((0..3).all(|s| over(&left, slot(s)) == 0), left.iter().all(|x| x.1 == 0));
        word && zero == (rules != 0)
    };
    let covers = rule::COVERS;
    assert_eq!(
        [fits(0, false), fits(0, true), fits(covers, false), fits(covers, true)],
        [true, true, true, false]
    );
}

/// The engine takes the slot of a given wire on trust. In another slot its bundle shows more than masked bits.
#[test]
fn a_wire_given_in_another_slot_shows() {
    let t = spare(2);
    for slot in [1, 0] {
        let mut program = Program::new(&t, all(&t));
        program.turn_to(1);
        let x = program.source(Family::All, Ring::Bit, 8);
        program.output(x);
        program.turn_to(slot);
        let again = program.given(Ring::Bit, 8, 0, 0);
        program.keep(Form::linear(again), 127, 0);
        let (p, mut sent) = (Given(program.finish().unwrap(), Some((x, again))), Vec::new());
        let mut lie = |turn: Turn| sent.push(turn.sent.to_vec());
        let end = play(&t, &p, 0, Moves { rules: 0, enter: &NOBODY, alter: None, lie: &mut lie });
        // Eight lanes fill coordinate 0 of eight points. The others are zero for bits.
        let e = t.small();
        let point = |j: usize, i: usize| (0..4).fold(0, |x, c| x | (sent[1][j][c] >> i & 1) << c);
        let at = |i| (0..7).fold(0, |x, j| x ^ e.mul(e.lagrange_at(127, j, t.slot(slot)), point(j, i)));
        let shows = (0..8).any(|i| at(i) > 1);
        assert_eq!(
            (shows, end.passed(&[0, 1, 2, 3, 4, 5, 6])),
            if slot == 1 { (false, 7) } else { (true, 0) }
        );
    }
}

trait Reply {
    fn relay_reply(&self, sent: &[Vec<Vec<u8>>], t: &Terms, s: usize, b: usize) -> u8;
}

impl Reply for End {
    /// Coordinate b of slot s at point 0 of the bundles of round 1.
    fn relay_reply(&self, sent: &[Vec<Vec<u8>>], t: &Terms, s: usize, b: usize) -> u8 {
        let e = t.small();
        let point = |j: usize| (0..4).fold(0, |x, c| x | (sent[1][j][c] & 1) << c);
        (0..7).fold(0, |x, j| x ^ e.mul(e.lagrange_at(127, j, t.slot(s)), point(j))) >> b & 1
    }
}

#[test]
fn terms_and_programs_that_break_a_rule() {
    let t = spare(2);
    assert!(t.valid() && Terms { slots: 2, ..t }.valid() && Terms { n: 8, ..t }.valid());
    assert!(
        [Terms { slots: 0, ..t }, Terms { slots: 4, n: 9, ..t }, Terms { n: 6, slots: 3, ..t }]
            .iter()
            .all(|t| !t.valid())
    );
    let build = |t: &Terms, parties, with: &dyn Fn(&mut Program, Wire, Wire)| {
        let mut p = Program::new(t, parties);
        let x = p.source(Family::All, Ring::Bit, 8);
        p.turn_to(1);
        let y = p.source(Family::All, Ring::Bit, 8);
        with(&mut p, x, y);
        p.finish().is_ok()
    };
    let good = |p: &mut Program, _, y| _ = p.keep(Form::product(y, y, None), 127, 0);
    assert!(build(&t, all(&t), &good));
    assert!(build(&t, Parties { folds: true, ..all(&t) }, &good));
    assert!(!build(&Terms { n: 8, ..t }, all(&t), &good), "another number of preparers");
    assert!(!build(&t, all(&t), &|p, x, y| _ = p.keep(Form::product(x, y, None), 127, 0)));
    assert!(!build(&t, all(&t), &|p, _, y| _ = p.keep(Form::product(y, y, None), 31, 0)));
    let tied = |p: &mut Program, side: Wire, _| {
        let (bits, tie) = (p.input(0, Ring::Bit, 4, 1), p.tie(side));
        p.numbers(0, &[(bits, 1)], Factors::Direct(tie, 1));
    };
    assert!(build(&t, all(&t), &|p, x, y| {
        let (shown, first) = (p.given_public(8, 0), p.paired(4).0);
        let _ = (p.keep(Form::product(y, y, None), 127, 250), p.not(y), p.flip(y, shown));
        tied(p, first, y);
        good(p, x, y);
    }));
    for step in 0..11 {
        assert!(!build(&t, all(&t), &|p, x, y| {
            match step {
                0 => _ = p.xor(x, y),
                1 => _ = p.concat(&[(x, 0, 4), (y, 0, 4)]),
                2 => _ = p.loose(Ring::K, 1, 0, 127, 2),
                3 => {
                    p.turn_to(3);
                    p.turn_to(1);
                }
                7 => _ = p.keep(Form::product(y, y, None), 127, 256),
                8 => _ = p.not(x),
                9 => {
                    let shown = p.given_public(8, 0);
                    p.flip(x, shown);
                }
                _ => {
                    let (a, b) = p.paired(4);
                    match step {
                        4 => _ = p.open(Form::product(a, b, None), 127, 0),
                        5 => _ = p.open(Form::product(b, b, None), 31, 0),
                        10 => tied(p, b, y),
                        _ => _ = p.keep(Form::product(b, b, None), 127, 0),
                    }
                }
            }
            good(p, x, y);
        }));
    }
}

//! The names of a search where panels and the sum place lie on any preparers, so that ranks and numbers differ.
mod common;

use common::dead::{Cheat, End, Group, More, Play, Record, play};
use common::dealt;
use common::firm::{Batch, crews, some, terms};
use common::moves::SEEDS;
use seed_engine::firm::{Data, Fault};
use seed_engine::fq::F;
use seed_engine::program::{Ring, members};
use seed_engine::run::Run;
use seed_engine::{Set, fp, hash, wire};
use std::collections::BTreeSet;

fn named(r: &Record) -> Set {
    match r.end {
        End::Out(Fault::Named(x) | Fault::Late(x)) | End::Accounts(_, x) => x,
        _ => 0,
    }
}

fn bump(x: &mut Data, lane: usize, by: u32) {
    match x {
        Data::Words(x) => {
            let len = x.len();
            x[(lane / 64 + by as usize) % len] ^= 1 << (lane % 64);
        }
        Data::Residues(x) => x[lane] = (x[lane] + 1 + by % 7) % fp::MOD,
        Data::K(x) => x[lane].0[0] ^= 1 + by as u64 % 7,
        Data::F(x) => x[lane].0[0] = (x[lane].0[0] + 1) % fp::MOD,
        Data::P(x) => x[lane].0[0] = (x[lane].0[0] + 1) % fp::MOD,
        _ => {}
    }
}

/// Adds or subtracts one in a whole value.
fn shift(ring: Ring, b: &mut [u8], add: bool) {
    let mut out = Vec::new();
    match ring {
        Ring::K => return b[0] ^= 1,
        Ring::F => {
            let (Ok(x), one) = (wire::take_f(b), F::embed(1)) else { return };
            wire::put_f(&mut out, &if add { x.plus(&one) } else { x.minus(&one) });
        }
        _ => {
            let Ok(mut x) = fp::take(b, 26) else { return };
            x[0] = if add { fp::add(x[0], 1) } else { fp::sub(x[0], 1) };
            wire::put_values(&mut out, &x, 10);
        }
    }
    b.copy_from_slice(&out);
}

/// A sender of the sum place hands in a false term, claims a false weighted pad, and then tells the truth.
#[test]
fn a_cut_of_a_pair_names_its_member() {
    let mut cuts = 0;
    for f in 1..3 {
        let t = terms(f);
        let mut g = Group::new(dealt(&t, SEEDS));
        for (m, last) in (2 * f + 1..=3 * f + 1).flat_map(|m| [(m, false), (m, true)]) {
            let p = some(&t, m);
            let program = Play::First(Batch::with_gate(&t, p, 200, 20, last as usize * (m - f - 1)));
            let Play::First(b) = &program else { unreachable!() };
            let all = crews(&g.keys, p);
            for (i, back) in (0..=f).flat_map(|i| (1..=f).map(move |back| (i, back))) {
                let j = b.gate.owners[i].0;
                let alter = &mut |step, _, run: &mut Run| {
                    if step == 2 {
                        bump(run.handed_mut(b.gate.place), 4, 0);
                    }
                };
                let answer = &mut |_, q: &[u8], _: &mut Run, mut out: Vec<u8>| {
                    if q[0] == 6 {
                        let (len, end) = (Ring::F.bytes(1), out.len());
                        shift(Ring::F, &mut out[end - back * len..][..len], true);
                    }
                    Some(out)
                };
                let sent = &mut |_, _, _: &mut Run, _: &mut Vec<u8>| {};
                let cheat = Cheat { who: 1 << j, rules: 0, carried: 0, points: 0, alter, sent, answer };
                let r = play(&mut g, &all, &program, cheat);
                assert_eq!(named(&r), 1 << j, "{:?} after {:?}", r.end, r.path);
                cuts += r.path.contains(&7) as usize;
            }
        }
    }
    assert!(cuts > 0);
}

/// A changed answer: a byte more or less, none, or values moved so that some sums stay.
fn changed(ring: Ring, kind: u8, mut out: Vec<u8>, r: &mut dyn FnMut() -> usize) -> Option<Vec<u8>> {
    let (len, n) = (ring.bytes(1), out.len());
    match r() % 14 {
        0 => out.push(0),
        1 => _ = out.pop(),
        2 => return None,
        _ if kind == 8 => out[0] ^= r().is_multiple_of(3) as u8,
        _ => match (r() % 6, n % len == 0) {
            (0 | 1, true) => {
                let (x, y) = (r() % (n / len), r() % (n / len));
                shift(ring, &mut out[x * len..][..len], true);
                shift(ring, &mut out[y * len..][..len], false);
            }
            (2, true) => shift(ring, &mut out[(n / len).saturating_sub(1 + r() % 3) * len..][..len], true),
            (0..=3, _) if ring == Ring::K => (0..2).for_each(|_| out[r() % n] ^= (1 + r() % 7) as u8),
            (0..=2, _) => {
                let step = if ring == Ring::F { 3 } else { 2 };
                let (x, y) = (r() % (n / step) * step, r() % (n / step) * step);
                (out[x], out[y]) = (out[x].wrapping_add(1), out[y]);
                out[y] = out[y].wrapping_sub(1);
            }
            _ => {}
        },
    }
    Some(out)
}

/// Up to f cheaters spoil a key, a point or a message, and then change some answers. Only cheaters are named.
fn random_lies(f: usize, second: bool, programs: usize) -> BTreeSet<u8> {
    let (t, mut kinds) = (terms(f), BTreeSet::new());
    let (mut g, mut s) = (Group::new(dealt(&t, SEEDS)), hash::oracle("names", &[&[f as u8, second as u8]]));
    let mut r = || hash::below_q(&mut s) as usize;
    for _ in 0..programs {
        let m = 2 * f + 1 + r() % (f + 1);
        let (p, first) = (some(&t, m), r() % (m - f));
        let program = match second {
            true => Play::Second(More::with_panels(&t, p, Some(first))),
            false => Play::First(Batch::with_gate(&t, p, 200, [20, 200][r() % 2], first)),
        };
        let (ids, wires, rings) = (members(p), program.plan().all_wires(), program.plan().last_tally().1);
        for _ in 0..12 {
            let mut all = crews(&g.keys, p);
            let who: Set = (0..f).fold(0, |w, _| w | 1 << ids[r() % m]);
            let liar = members(who)[r() % members(who).len()];
            let (way, a, b, c) = (r() % 5, r(), r(), r());
            let (w, _, count, ready) = wires[a % wires.len()];
            if way == 0 {
                all[ids.iter().position(|&x| x == liar).unwrap()].spoil(liar, a);
            }
            let alter = &mut |step, j, run: &mut Run| match (&program, way) {
                _ if j != liar => {}
                (_, 1) if step == ready + 2 => bump(run.points_mut(w), b % count, c as u32),
                (Play::First(x), 2) if step == 2 && x.gate.owners.iter().any(|o| o.0 == j) => {
                    bump(run.handed_mut(x.gate.place), b % 20, 0)
                }
                (Play::First(x), 2) if step == 2 => bump(run.points_mut(x.gate.mu[0]), b % 20, 0),
                (Play::First(x), 3) if step == 3 => bump(run.points_mut(x.gate.side), b % 20, 0),
                _ => {}
            };
            let at = 1 + a % (program.plan().rounds() + 1);
            let sent = &mut |step, j, _: &mut Run, x: &mut Vec<u8>| {
                if (way == 4 || (second && way >= 2)) && j == liar && step == at && !x.is_empty() {
                    let len = x.len();
                    x[b % len] ^= 1 << (c % 3);
                }
            };
            let mut z = hash::oracle("names/answers", &[&a.to_le_bytes(), &b.to_le_bytes()]);
            let answer = &mut |_, q: &[u8], _: &mut Run, out: Vec<u8>| {
                let mut r = || hash::below_q(&mut z) as usize;
                if out.is_empty() || (r() % (2 + 2 * (c % 4)) != 0 && q[0] < 4) || r() % 4 == 0 {
                    return Some(out);
                }
                changed(rings[q[1] as usize], q[0], out, &mut r)
            };
            let cheat = Cheat { who, rules: 0, carried: 0, points: (c % 4) as u8, alter, sent, answer };
            let end = play(&mut g, &all, &program, cheat);
            let out = named(&end);
            assert!(
                end.end == End::Ready || (out != 0 && out & !who == 0),
                "{:?} after {:?}",
                end.end,
                end.path
            );
            kinds.extend(end.path);
        }
    }
    kinds
}

#[test]
fn random_lies_in_the_first_program() {
    let kinds: BTreeSet<_> = (1..3).flat_map(|f| random_lies(f, false, 20)).collect();
    assert!((0..9).all(|kind| kinds.contains(&kind)), "{kinds:?}");
}

#[test]
fn random_lies_in_the_second_program() {
    let kinds: BTreeSet<_> = (1..3).flat_map(|f| random_lies(f, true, 20)).collect();
    assert!([0, 2, 3, 4, 5, 8].iter().all(|kind| kinds.contains(kind)), "{kinds:?}");
}

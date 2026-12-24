use super::*;
use crate::gr;
use crate::keys::{Long, Terms, deal, sets};
use crate::prime::{self, P};
use crate::program::{Form, Parties, Program, Unit, Wire, members};
use crate::small::Small;

fn store(plan: &Plan) -> Store {
    let none = |n: usize| (0..n).map(|_| Data::None).collect();
    Store {
        points: none(plan.nodes.len()),
        values: none(plan.nodes.len()),
        publics: none(0),
        handed: none(0),
        stars: Vec::new(),
    }
}

/// A plan with sources of each family in the rings Bit, Residue, K, F, Short and P26, at these counts.
pub fn plan(terms: &Terms, bits: usize, residues: usize) -> (Plan, Vec<Wire>) {
    let all = (1 << terms.n) - 1;
    let parties = Parties { preparers: all, outsiders: 0, wide: all, narrow: all, folds: true };
    let (mut p, mut wires) = (Program::new(terms, parties), Vec::new());
    let families = [Family::All, Family::Known(1, 0), Family::Known(2, 1), Family::One((1 << terms.f) - 1)];
    for family in families {
        for (ring, count) in
            [(Ring::Bit, bits), (Ring::Residue, residues), (Ring::K, 3), (Ring::F, 2), (Ring::Bit, 65)]
                .into_iter()
                .chain([(Ring::Short, residues + 1), (Ring::P26, 3)])
        {
            wires.push(p.source(family, ring, count));
        }
    }
    p.open(Form::linear(wires[0]), all, 0);
    (p.finish().unwrap(), wires)
}

/// The pieces of one set in a region, by the definition: words, or residues.
fn pieces(long: Long, key: &Kappa, region: &Region) -> Vec<u64> {
    let blocks = long::tests::plain(long, key, region.start, region.len.div_ceil(2));
    let bytes = blocks.as_flattened();
    if region.unit == Unit::Word {
        return bytes.chunks(8).take(region.len).map(|b| u64::from_le_bytes(b.try_into().unwrap())).collect();
    }
    let whole = |s: usize| u32::from_le_bytes(bytes[4 * s..4 * s + 4].try_into().unwrap());
    if region.unit == Unit::Short {
        let (ten, spare) = (|s| whole(s / 3) >> (10 * (s % 3)) & 1023, |s| long::spare(long, key, s, true));
        let value = |s| if ten(s) < fp::MOD { ten(s) } else { spare(12 * region.start + s) };
        return (0..region.len).map(|s| value(s) as u64).collect();
    }
    let spare = |s| long::spare(long, key, 4 * region.start + s, false);
    let value = |s| if whole(s) % (1 << 23) < Q { whole(s) % (1 << 23) } else { spare(s) };
    (0..region.len).map(|s| value(s) as u64).collect()
}

/// All values of a vector as numbers, for points after their weight, so that sums over a panel give the values.
fn flat(e: Small, ring: Ring, data: &Data, planes: usize, panel: Set, j: usize) -> Vec<u64> {
    let (small, weight) = if panel == 0 { (1, 1) } else { (e.lagrange(panel, j), fq::lagrange(panel, j)) };
    let short = if panel == 0 { 1 } else { fp::lagrange_at(panel, j, 0) };
    match ring {
        Ring::Bit => {
            let w = data.words().len() / planes;
            let mut out = vec![0; e.m * w];
            for c in 0..planes {
                for d in (0..e.m).filter(|d| e.mul(small, 1 << c) >> d & 1 == 1) {
                    (0..w).for_each(|i| out[d * w + i] ^= data.words()[c * w + i]);
                }
            }
            out
        }
        Ring::K => data.k().iter().flat_map(|x| x.times(&K::embed(e, small)).0).collect(),
        Ring::Residue => data.residues().iter().map(|&x| ring::mul(x, weight) as u64).collect(),
        Ring::F => data.f().iter().flat_map(|x| x.scale(weight).0.map(u64::from)).collect(),
        Ring::Short => data.residues().iter().map(|&x| fp::mul(x, short) as u64).collect(),
        Ring::P26 => data.p().iter().flat_map(|x| x.scale(short).0.map(u64::from)).collect(),
        _ => unreachable!(),
    }
}

fn add(ring: Ring, sum: &mut [u64], x: &[u64]) {
    let bits = ring == Ring::Bit || ring == Ring::K;
    let modulus = if ring == Ring::Short || ring == Ring::P26 { fp::MOD } else { Q } as u64;
    sum.iter_mut().zip(x).for_each(|(s, x)| *s = if bits { *s ^ x } else { (*s + x) % modulus });
}

#[test]
fn points_fit_the_sums_of_all_pieces() {
    for (n, f, bits, residues) in
        [(3, 1, 300_001, 20_001), (5, 2, 140_000, 9_000), (7, 2, 70, 5), (16, 2, 4_000, 700), (16, 2, 64, 90)]
    {
        for long in crate::long::tests::FORMS {
            let (terms, rid) = (Terms { n, f, holders: [1; 64], long, slots: 1 }, [9; 64]);
            let (keys, (plan, wires), e) =
                (deal(&terms, &[5; 64], &[3; 64]).unwrap(), plan(&terms, bits, residues), Small::of(n));
            let mut stores: Vec<Store> = keys.iter().map(|_| store(&plan)).collect();
            (0..n).for_each(|j| draw(&keys[j], &plan, Use::Source, &rid, &mut stores[j]));
            for w in wires {
                let (node, Op::Drawn(r, at)) = (&plan.nodes[w.0], &plan.nodes[w.0].op) else { panic!() };
                let (ring, region) = (node.ring, &plan.regions[*r]);
                let (count, rings) =
                    (node.count, [Ring::Bit, Ring::Residue, Ring::K, Ring::F, Ring::Short, Ring::P26]);
                let len = [count.div_ceil(64), count, 4 * count, 11 * count, count, 26 * count]
                    [rings.iter().position(|r| *r == ring).unwrap()];
                let mut want = vec![0; if ring == Ring::Bit { e.m * len } else { len }];
                for u in sets(n, f, 0).into_iter().filter(|&u| region.family.holds(u)) {
                    let j = (!u).trailing_zeros() as usize;
                    let seed = &keys[j].seeds[keys[j].sets.binary_search(&u).unwrap()];
                    let key = long::keys(&[*seed], &[u], Use::Source, &keys[j].name, &rid)[0];
                    add(ring, &mut want, &pieces(long, &key, region)[*at..at + len]);
                }
                if ring == Ring::Bit && node.count % 64 != 0 {
                    want[len - 1] &= (1 << (node.count % 64)) - 1;
                }
                for panel in sets(n, f + 1, 0).into_iter().step_by(if n > 7 { 37 } else { 1 }) {
                    let mut got = vec![0; want.len()];
                    for j in members(panel) {
                        add(ring, &mut got, &flat(e, ring, stores[j].point(w), e.m, panel, j));
                    }
                    assert_eq!(got, want);
                }
                for j in 0..n {
                    let (value, knows) = (stores[j].value(w), node.known >> j & 1 == 1);
                    assert_eq!(matches!(value, Data::None), !knows);
                    assert!(!knows || flat(e, ring, value, 1, 0, j) == want);
                }
            }
        }
    }
}

#[test]
fn wide_sums_reduce() {
    for x in [0, 1, Q as u64, u64::MAX, u64::MAX - 7, 1 << 32, (Q as u64 - 1).pow(2) << 17] {
        assert_eq!(reduce(x) as u64, x % Q as u64);
    }
}

/// The numbers of one set in a region, by the definition.
fn numbers(long: Long, key: &Kappa, region: &Region) -> Vec<u64> {
    let size = region.unit.bytes(1);
    let blocks = long::tests::plain(long, key, region.start, (region.len * size).div_ceil(16));
    let read = |b: &[u8]| b.iter().rev().fold(0, |x, b| x << 8 | *b as u64);
    let all = blocks.as_flattened().chunks(size).take(region.len).map(read).enumerate();
    let strings = matches!(region.unit, Unit::Prime | Unit::Down);
    let spare = |s: usize| long::spare_wide(long, key, 4 * region.start + 2 * s);
    all.map(|(s, x)| {
        if !strings {
            x
        } else if x < prime::ROOM {
            x % P
        } else {
            spare(s) % P
        }
    })
    .collect()
}

#[test]
fn numbers_fit_the_sums_of_all_pieces() {
    for (n, f, slots, many) in
        [(3, 1, 1, 40_000), (5, 2, 1, 9_000), (7, 2, 3, 300), (13, 4, 5, 20), (16, 2, 1, 70), (10, 3, 4, 2)]
    {
        for long in crate::long::tests::FORMS {
            let (terms, name, all) = (Terms { n, f, holders: [1; 64], long, slots }, [9; 64], (1 << n) - 1);
            let parties = Parties { preparers: all, outsiders: 0, wide: all, narrow: all, folds: slots == 1 };
            let (mut p, mut wires, e) = (Program::new(&terms, parties), Vec::new(), terms.small());
            for s in [0, slots - 1] {
                p.turn_to(s);
                for (bits, count) in [(1, 3), (16, many), (13, 65), (17, many), (32, 1), (33, 5), (41, many)]
                {
                    wires.push(p.source(Family::All, Ring::Z(bits), count));
                }
                let (up, down) = (p.source_up(many), p.source_down(many));
                wires.extend([up.0, up.1, down.0, down.1, p.source(Family::All, Ring::P, 6)]);
                wires.push(p.source(Family::Known(1, 0), Ring::P, many));
            }
            wires.extend(p.everywhere(Use::Source, Ring::Z(17), 70));
            wires.extend(p.everywhere(Use::Source, Ring::Z(41), 33));
            let (keys, plan) = (deal(&terms, &[5; 64], &[3; 64]).unwrap(), p.outside().unwrap());
            let drawn: Vec<Outside> = keys.iter().map(|k| outside(k, &plan, &name)).collect();
            for w in wires {
                let node = &plan.nodes[w.0];
                let (Op::Drawn(r, at) | Op::Second(r, at)) = node.op else { panic!() };
                let (region, second) = (&plan.regions[r], matches!(node.op, Op::Second(..)));
                let mut want = vec![0u64; node.count];
                for u in sets(n, f, 0).into_iter().filter(|&u| region.family.holds(u)) {
                    let j = (!u).trailing_zeros() as usize;
                    let seed = &keys[j].seeds[keys[j].sets.binary_search(&u).unwrap()];
                    let key = long::keys(&[*seed], &[u], Use::Release, &keys[j].name, &name)[0];
                    for (sum, x) in want.iter_mut().zip(&numbers(long, &key, region)[at..]) {
                        *sum = match (node.ring, second) {
                            (Ring::P, true) => (*sum + prime::up(x % (1 << 17))) % P,
                            (Ring::P, false) => (*sum + x) % P,
                            (_, true) => sum.wrapping_add((((*x as u128) << 41) / P as u128) as u64),
                            _ => sum.wrapping_add(*x),
                        };
                    }
                }
                for panel in sets(n, f + 1, 0).into_iter().step_by(if n > 7 { 211 } else { 3 }) {
                    let mut got = vec![0; if node.ring == Ring::P { 1 } else { e.m } * node.count];
                    for j in members(panel) {
                        if node.ring == Ring::P {
                            let weight = prime::lagrange(panel, j);
                            let add = |(s, x): (&mut u64, &u64)| *s = prime::add(*s, prime::mul(*x, weight));
                            got.iter_mut().zip(drawn[j].p(w)).for_each(add);
                        } else {
                            let weight = gr::lagrange(e, panel, j, terms.slot(node.slot));
                            gr::add_scaled(e, &mut got, drawn[j].p(w), &weight, 41);
                        }
                    }
                    let mask = if let Ring::Z(bits) = node.ring { gr::mask(bits) } else { u64::MAX };
                    let value = |i: usize| if i < want.len() { want[i] & mask } else { 0 };
                    assert!(got.iter().enumerate().all(|(i, x)| x & mask == value(i)), "{n} {:?}", node.ring);
                }
                for j in 0..n {
                    assert_eq!(drawn[j].known_p(w), if node.known >> j & 1 == 1 { &want[..] } else { &[] });
                }
            }
        }
    }
}

#[test]
fn refused_strings_of_eight_bytes_take_their_spares() {
    let terms = Terms { n: 3, f: 1, holders: [1; 64], long: Long::Aes, slots: 1 };
    let (keys, key) = (deal(&terms, &[5; 64], &[3; 64]).unwrap().remove(0), [4; 64]);
    for edge in [prime::ROOM - 1, prime::ROOM, u64::MAX] {
        let mut x = [5, edge, prime::ROOM - 1];
        numbers::mend(&keys, &key, 40, &mut x);
        let spare = long::spare_wide(Long::Aes, &key, 42);
        assert_eq!(x, [5, if edge < prime::ROOM { edge } else { spare }, prime::ROOM - 1]);
    }
}

/// The sums over 1,307,504 seeds would overflow with no reduction on the way. Few regions are drawn one by one, and
/// more of them together.
#[test]
fn sums_over_many_seeds_are_reduced() {
    let (terms, name, all) =
        (Terms { n: 25, f: 9, holders: [1; 64], long: Long::Aes, slots: 1 }, [9; 64], (1 << 25) - 1);
    let held = sets(25, 9, 1);
    let seeds: Vec<[u8; 32]> =
        held.iter().map(|u| core::array::from_fn(|i| u.to_le_bytes()[i % 4])).collect();
    let (streams, none) = (long::keys(&seeds, &held, Use::Release, &name, &name), Vec::new);
    let keys = Keys {
        terms,
        me: 0,
        name,
        pairs: none(),
        sets: held,
        seeds,
        crews: Vec::new(),
        covers: none(),
        origin: crate::keys::Origin::Run,
        salt: [0; 64],
        tag: crate::keys::lists(&terms, None, 0).2,
        #[cfg(feature = "sealed")]
        seal: None,
    };
    let (mut want, primes) = ([[0u64; 2]; 2], numbers::Primes::new(&keys));
    for (u, key) in keys.sets.iter().zip(&streams) {
        let (block, weight) = (long::tests::plain(Long::Aes, key, 0, 2), fq::phi_at(*u, 0, 0));
        for (at, bytes) in block.iter().enumerate() {
            let (x, wide) = (lanes::word(bytes, 0) as u32 % (1 << 23), lanes::word(bytes, 0));
            let x = if x < Q { x } else { long::spare(Long::Aes, key, 4 * at, false) };
            let wide = if wide < prime::ROOM { wide } else { long::spare_wide(Long::Aes, key, 4 * at) };
            want[at][0] = ring::add(want[at][0] as u32, ring::mul(x, weight)) as u64;
            want[at][1] = prime::add(want[at][1], prime::mul(wide % P, primes.of(*u)));
        }
    }
    for rings in [&[Ring::Residue][..], &[Ring::P], &[Ring::Residue, Ring::P], &[Ring::P, Ring::Residue]] {
        let parties = Parties { preparers: all, outsiders: 0, wide: all, narrow: all, folds: true };
        let mut p = Program::new(&terms, parties);
        let wires: Vec<_> = rings.iter().map(|&ring| p.source(Family::All, ring, 1)).collect();
        let plan = p.outside().unwrap();
        assert_eq!(short::regions(&plan, &vec![true; plan.regions.len()]).is_some(), rings.len() > 1);
        let drawn = outside(&keys, &plan, &name);
        for (at, &w) in wires.iter().enumerate() {
            let point = drawn.store.point(w);
            let got = if rings[at] == Ring::P { point.wide()[0] } else { point.residues()[0] as u64 };
            assert_eq!(got, want[at][(rings[at] == Ring::P) as usize]);
        }
    }
}

#[test]
fn small_pieces_give_one_integer_in_all_forms() {
    for (n, f, slots, many) in [(3, 1, 1, 40_000), (9, 4, 1, 1280), (7, 2, 3, 9_000), (16, 5, 6, 3)] {
        let (terms, all) = (Terms { n, f, holders: [1; 64], long: Long::Aes, slots }, (1 << n) - 1);
        let parties = Parties { preparers: all, outsiders: 0, wide: all, narrow: all, folds: slots == 1 };
        let (mut p, e, panel) =
            (Program::new(&terms, parties), terms.small(), ((1 << (f + 1)) - 1) << (n - f - 1));
        let (over_p, over_q, rings) = p.source_small(many);
        let (keys, plan, mut want) =
            (deal(&terms, &[5; 64], &[3; 64]).unwrap(), p.outside().unwrap(), vec![0u64; many]);
        for u in sets(n, f, 0) {
            let j = (!u).trailing_zeros() as usize;
            let seed = &keys[j].seeds[keys[j].sets.binary_search(&u).unwrap()];
            let key = long::keys(&[*seed], &[u], Use::Release, &keys[j].name, &[9; 64])[0];
            want.iter_mut()
                .zip(numbers(Long::Aes, &key, &plan.regions[0]))
                .for_each(|(s, x)| *s += x % (1 << 26));
        }
        let (mut a, mut b, mut c) = (vec![0; many], vec![0; many], vec![vec![0; e.m * many]; slots]);
        for j in members(panel) {
            let (drawn, w, l) =
                (outside(&keys[j], &plan, &[9; 64]), prime::lagrange(panel, j), fq::lagrange(panel, j));
            a.iter_mut().zip(drawn.p(over_p)).for_each(|(s, x)| *s = prime::add(*s, prime::mul(*x, w)));
            let points = drawn.store.point(over_q).residues();
            b.iter_mut().zip(points).for_each(|(s, x)| *s = ring::add(*s, ring::mul(*x, l)));
            for s in 0..slots {
                gr::add_scaled(
                    e,
                    &mut c[s],
                    drawn.p(rings[s]),
                    &gr::lagrange(e, panel, j, terms.slot(s)),
                    17,
                );
            }
        }
        assert!(a == want && b.iter().zip(&want).all(|(&x, y)| x as u64 == y % Q as u64));
        let low = |i: usize| want.get(i).map_or(0, |x| x % (1 << 17));
        assert!(c.iter().all(|c| c.iter().enumerate().all(|(i, x)| x % (1 << 17) == low(i))));
    }
}

/// Under all terms that a set-up admits, a sum of small pieces and a number in [-4, 4] span less than P.
#[test]
fn small_pieces_do_not_wrap() {
    for (n, f) in (3..32).flat_map(|n| (1..n).map(move |f| (n, f))) {
        let sets = (0..f as u128).fold(1, |x, i| x * (n as u128 - i) / (i + 1));
        let valid = Terms { n, f, holders: [0; 64], long: Long::Aes, slots: 1 }.valid();
        assert!(!valid || sets * ((1 << 26) - 1) + 8 < P as u128);
    }
}

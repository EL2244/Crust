//! The sums over all seeds, against exact integers. The library reduces its sums after 16,384 sets, in key generation
//! after 4,096, and under the feature lab after a few, so these tests refuse lab. The blocks of the streams come from
//! the engine.
use frazil::draw;
use frazil::families;
use frazil::items::{LABEL, Order, in_slot};
use frazil::keygen::moved;
use frazil::profile::{BOTH, CIRCLE, Form, GAMMA, PLACES, Profile};
use frazil::sources::{self, Want};
use seed_engine::hash::{self, Digest};
use seed_engine::k::K;
use seed_engine::keys::{Keys, Long, Terms, deal};
use seed_engine::pieces::Pieces;
use seed_engine::program::members;
use seed_engine::{Set, fq, gr, large};
use std::ops::{Add, BitXor};

const Q: u128 = mldsa::Q as u128;
const P: u128 = large::P as u128;
const RID: [u8; 64] = [3; 64];

/// One thread for each holder.
fn each<T: Send>(keys: &[Keys], job: &(impl Fn(&Keys) -> T + Sync)) -> Vec<T> {
    std::thread::scope(|s| {
        let all: Vec<_> = keys.iter().map(|k| s.spawn(move || job(k))).collect();
        all.into_iter().map(|x| x.join().unwrap()).collect()
    })
}

/// The blocks that one set gives.
struct Piece<'a>(&'a Pieces, usize);

impl Piece<'_> {
    fn gives(&self, want: &Want) -> bool {
        self.0.sets()[self.1] & want.owner == 0
    }

    fn four(&self, i: usize) -> u32 {
        u32::from_le_bytes(self.0.filled().as_chunks().0[i])
    }

    fn eight(&self, i: usize) -> u64 {
        u64::from_le_bytes(self.0.filled().as_chunks().0[i])
    }

    /// String i of four bytes modulo q. The last number is its place in the stream, which names its spares.
    fn below_q(&self, i: usize, string: usize) -> u128 {
        let x = self.four(i) & 0x7f_ffff;
        (if x < mldsa::Q { x } else { self.0.spare(self.1, string) }) as u128
    }

    /// The same for eight bytes modulo m.
    fn below(&self, m: u128, i: usize, string: usize) -> u128 {
        let (x, room) = (self.eight(i), u64::MAX / m as u64 * m as u64);
        (if x < room { x } else { self.0.spare_under(self.1, string, room) }) as u128 % m
    }
}

struct Cell {
    p: Profile,
    keys: Vec<Keys>,
    sets: usize,
}

impl Cell {
    /// Sums of len numbers over all sets, and the control, which lacks the set of the last f holders. One holder
    /// outside a set reads its blocks.
    fn sums(
        &self,
        (name, runs, len): (&Digest, &[(usize, usize)], usize),
        join: fn(u128, u128) -> u128,
        add: impl Fn(&Piece, &mut [u128]) + Sync,
    ) -> [Vec<u128>; 2] {
        let (n, last): (_, Set) = (self.p.n, self.p.arc(self.p.n - self.p.f, self.p.f));
        let parts = each(&self.keys, &|keys| {
            let (mut pieces, mut count) = (Pieces::new(keys, name), 0);
            let mut sums = [vec![0; len], vec![0; len]];
            pieces.fix(runs);
            for at in 0..pieces.sets().len() {
                let set = pieces.sets()[at];
                if (0..n).map(|i| (set as usize + i) % n).find(|j| set >> j & 1 == 0) == Some(keys.me) {
                    pieces.fill(at);
                    add(&Piece(&pieces, at), &mut sums[(set == last) as usize]);
                    count += 1;
                }
            }
            (sums, count)
        });
        assert_eq!(parts.iter().map(|x| x.1).sum::<usize>(), self.sets);
        let over = |c: usize, i: usize| parts.iter().fold(0, |s, x| join(s, x.0[c][i]));
        [(0..len).map(|i| join(over(0, i), over(1, i))).collect(), (0..len).map(|i| over(0, i)).collect()]
    }

    /// The values modulo m from the points of all holders, under these weights.
    fn prime(&self, m: u128, weight: impl Fn(usize) -> u64, points: impl Fn(usize) -> Vec<u64>) -> Vec<u128> {
        let mut out = vec![0; points(0).len()];
        for j in 0..self.p.n {
            let w = weight(j) as u128;
            assert!(points(j).iter().all(|&x| (x as u128) < m));
            out.iter_mut().zip(points(j)).for_each(|(y, x)| *y = (*y + w * x as u128) % m);
        }
        out
    }

    fn large(&self, points: impl Fn(usize) -> Vec<u64>) -> Vec<u128> {
        self.prime(P, |j| large::lagrange(self.p.all(), j), points)
    }

    /// At the point 0 modulo M_0, whose primes exceed all points.
    fn mixed(&self, points: impl Fn(usize) -> Vec<u64>) -> Vec<u128> {
        let (m, n) = (self.p.modulus() as u128, self.p.n as u128);
        let order: u128 = self.p.primes().iter().map(|&x| x as u128 - 1).product();
        let step = |x: u128| move |y, i: u128| y * y % m * if (order - 1) >> i & 1 == 1 { x } else { 1 } % m;
        let inverse = |x: u128| (0..32).rev().fold(1, step(x));
        let factor = |j: u128| move |w, l| w * l % m * inverse((l + m - j) % m) % m;
        let weight = |j: u128| (1..=n).filter(|&l| l != j).fold(1, factor(j)) as u64;
        self.prime(m, |j| weight(j as u128 + 1), points)
    }

    /// At the point -s modulo q.
    fn short<'a>(&self, s: usize, points: impl Fn(usize) -> &'a [u32]) -> Vec<u128> {
        let wide = |j| points(j).iter().map(|&x| x as u64).collect();
        self.prime(Q, |j| fq::lagrange_at(self.p.all(), j, s) as u64, wide)
    }

    /// The values modulo 2^32 in a slot, where all planes but the first vanish.
    fn ring<'a>(&self, s: usize, points: impl Fn(usize) -> &'a [u64]) -> Vec<u128> {
        let (e, mut out) = (self.p.small(), vec![0; points(0).len()]);
        for j in 0..self.p.n {
            gr::add_scaled(e, &mut out, points(j), &gr::lagrange(e, self.p.all(), j, self.p.slot(s)), 32);
        }
        let (first, others) = out.split_at(out.len() / e.m);
        assert!(others.iter().all(|&x| x as u32 == 0));
        first.iter().map(|&x| x as u32 as u128).collect()
    }
}

/// Each value meets its sum modulo m, from place from on, and none meets the control.
fn check(what: &str, got: Vec<u128>, want: &[Vec<u128>; 2], from: usize, m: u128) {
    let off = |c: usize| got.iter().zip(&want[c][from..]).filter(|(x, y)| **x != **y % m).count();
    println!("{what}: {} values, {} differ, and {} differ from the control", got.len(), off(0), off(1));
    assert!(!got.is_empty() && off(0) == 0 && off(1) == got.len(), "{what}");
}

/// One attempt and eight kits in each slot, in three rounds.
fn batch(c: &Cell) {
    let (p, a, k, all, n) = (&c.p, c.p.slots, 8 * c.p.slots, PLACES[0], c.p.ring(0));
    let order = Order { attempts: a, kits: k, coins: 0, short: false, turn: 0 };
    let got = each(&c.keys, &|keys| draw::batch(keys, p, &order, &RID, 0));
    let mut runs: Vec<_> = (0..a).map(|y| (sources::attempt(y), sources::R)).collect();
    runs.extend((0..a).map(|y| (sources::attempt(y) + sources::R, 64)));
    runs.extend((0..k).map(|y| (sources::kit(y), 1)));
    let (r, u, mask) = (all * a, (all + 256) * a, (all + 512) * a);
    let want = c.sums((&sources::name(&RID), &runs, mask + 2 * k), u128::add, |x, s| {
        for i in 0..all * a {
            s[i] += x.below_q(i, 4 * sources::attempt(i / all) + i % all);
        }
        for i in 0..256 * a {
            s[r + i] += x.four(r + i) as u128;
            s[u + i] += (P * (x.four(r + i) as u128 % (1 << n)) + (1 << (n - 1))) >> n;
        }
        for y in 0..k {
            let [value, coin] = [0, 1].map(|i| x.below(P, u / 2 + 2 * y + i, 4 * sources::kit(y) + 2 * i));
            s[mask + y] += value;
            s[mask + k + y] += ((value << CIRCLE) + coin) / P;
        }
    });
    check("r", (0..a).flat_map(|y| c.ring(y, |j| &got[j].r[y])).collect(), &want, r, 1 << 32);
    let second = (0..a).flat_map(|y| c.large(|j| got[j].attempts[y].u.clone()));
    check("second form of r", second.collect(), &want, u, P);
    check("masks of kits", c.large(|j| got[j].masks.clone()), &want, mask, P);
    let scaled: Vec<_> = (0..a).map(|s| c.ring(s, |j| &got[j].scaled[s])).collect();
    check("scaled masks", (0..k).map(|y| scaled[y % a][y / a]).collect(), &want, mask + k, 1 << 32);
    let (mut zero, mut lanes) = (Vec::new(), Vec::new());
    for y in 0..a {
        let by_place = c.short(0, |j| &got[j].attempts[y].mask);
        for s in 0..p.lanes() {
            zero.extend(by_place[s..].iter().step_by(p.lanes()));
            lanes.extend(&c.short(s + 1, |j| &got[j].attempts[y].packed)[..in_slot(all, p.lanes(), s)]);
        }
    }
    check("mu at 0", zero, &want, 0, Q);
    check("mu over the lanes", lanes, &want, 0, Q);
}

/// The second of two attempts with its kit and the label of its second garbler, and the step of the second holder, in
/// two rounds. Both owners lie outside the set that the control lacks.
fn tossed(c: &Cell) {
    let (p, n, m) = (&c.p, c.p.ring(0), c.p.modulus() as u128);
    let order = Order { attempts: 2, kits: 0, coins: 0, short: false, turn: 3 };
    let got = each(&c.keys, &|keys| draw::batch(keys, p, &order, &RID, 0));
    let (first, owners) = (sources::attempt(1), [members(p.garblers(3, 1))[1], 1]);
    let labels = [first + sources::LABELS + sources::LABEL_BLOCKS, sources::step(1)];
    let mut runs = vec![(first + sources::R, 128), (first + sources::GAMMA, 128), (sources::kit(1), 1)];
    runs.extend(labels.map(|block| (block, sources::LABEL_BLOCKS)));
    let (gamma, scaled, mask, label) = (256, 256 + GAMMA, 256 + 2 * GAMMA, 258 + 2 * GAMMA);
    let want = c.sums((&sources::name(&RID), &runs, label + 2 * LABEL), u128::add, |x, s| {
        for i in 0..256 {
            let [r, coin] = [i, 256 + i].map(|i| x.four(i) as u128 % (1 << n));
            s[i] += (m * r + coin) >> n;
        }
        for i in 0..GAMMA {
            let [value, coin] =
                [i, GAMMA + i].map(|i| x.below(P, 256 + i, 4 * (first + sources::GAMMA) + 2 * i));
            s[gamma + i] += value;
            s[scaled + i] += (value * m + coin) / P;
        }
        let [value, coin] = [0, 1].map(|i| x.below(m, 512 + i, 4 * sources::kit(1) + 2 * i));
        s[mask] += value;
        s[mask + 1] += ((value << CIRCLE) + coin) / m;
        for (k, i) in (0..2).flat_map(|k| (0..LABEL).map(move |i| (k, i))) {
            if x.gives(&Want { block: labels[k], slot: 0, owner: 1 << owners[k] }) {
                s[label + LABEL * k + i] += x.below(m, 514 + LABEL * k + i, 4 * labels[k] + 2 * i);
            }
        }
    });
    let second = |x: &[u32]| x[LABEL..2 * LABEL].iter().map(|&x| x as u64).collect::<Vec<_>>();
    let own = |x: &[u32]| x.iter().map(|&x| x as u128).collect();
    check("second form of r", c.mixed(|j| got[j].attempts[1].u.clone()), &want, 0, m);
    check("gamma", c.large(|j| got[j].attempts[1].gamma.clone()), &want, gamma, P);
    check("scaled gamma", c.mixed(|j| got[j].attempts[1].scaled.clone()), &want, scaled, m);
    check("mask of the kit", c.mixed(|j| got[j].masks[1..].to_vec()), &want, mask, m);
    check("scaled mask", c.ring(1, |j| &got[j].scaled[1]), &want, mask + 1, 1 << 32);
    check("label", c.mixed(|j| second(&got[j].attempts[1].labels)), &want, label, m);
    check("own label", own(&got[owners[0]].attempts[1].own), &want, label, m);
    check("step", c.mixed(|j| second(&got[j].steps)), &want, label + LABEL, m);
    check("own step", own(&got[1].own_step), &want, label + LABEL, m);
}

/// The masks under which the key moves in key generation.
fn masks(c: &Cell) {
    let (p, name) = (&c.p, hash::digest("frazil/move", &[&RID]));
    let got = each(&c.keys, &|keys| moved::draw(p, keys, &RID));
    let want = c.sums((&name, &[(0, BOTH / 4)], BOTH), u128::add, |x, s| {
        (0..BOTH).for_each(|i| s[i] += x.four(i) as u128 % (1 << 26))
    });
    check("masks modulo P", c.large(|j| got[j].large.clone()), &want, 0, P);
    for s in 0..=p.lanes() {
        check("masks modulo q", c.short(s, |j| &got[j].long[s]), &want, 0, Q);
    }
    for s in 0..p.slots {
        check("masks in the ring", c.ring(s, |j| &got[j].ring[s]), &want, 0, 1 << 32);
    }
}

/// The values of a coin and of a kit in the last slot, for the first t holders. Those with an owner come first.
fn signing(c: &Cell, t: usize) {
    let (p, e, y) = (&c.p, c.p.small(), c.p.slots - 1);
    let want = |block, slot, owner| Want { block, slot, owner };
    let mut k: Vec<_> =
        (0..2 * t).map(|i| want(sources::seed(y, i / 2) + i % 2 * 2, y, 1 << (i / 2))).collect();
    k.extend((0..t).map(|i| want(sources::coin_key(5, i), 0, 1 << i)));
    k.extend((0..2 * t).map(|i| want(sources::coin_key(5, i / 2) + 2 + i % 2 * 2, 0, 0)));
    k.extend([0, 2].map(|i| want(sources::coin(5) + i, 0, 0)));
    let mut six: Vec<_> = (0..=p.f).map(|i| want(sources::keeper_key(y, i), 0, 1 << i)).collect();
    six.extend((0..=p.f).map(|i| want(sources::keeper_blind(y, i), 0, 0)));
    let got = each(&c.keys, &|keys| sources::expand(keys, &RID, &k, &six));
    let owner = |w: &Want| &got[w.owner.trailing_zeros() as usize];

    let runs: Vec<_> = k.iter().map(|w| (w.block, 2)).collect();
    let want = c.sums((&sources::name(&RID), &runs, 4 * k.len()), u128::bitxor, |x, s| {
        (0..s.len()).filter(|i| x.gives(&k[i / 4])).for_each(|i| s[i] ^= x.eight(i) as u128)
    });
    let term = |j, i: usize| K::embed(e, e.lagrange_at(p.all(), j, p.slot(k[i].slot))).times(&got[j].k[i]);
    let open = |i| (0..p.n).fold(K::ZERO, |s, j| s.plus(&term(j, i))).0;
    check("values over K", (0..k.len()).flat_map(open).map(u128::from).collect(), &want, 0, 1 << 64);
    let own = (0..3 * t).flat_map(|i| owner(&k[i]).own_k[i].0);
    check("own values over K", own.map(u128::from).collect(), &want, 0, 1 << 64);

    let runs: Vec<_> = six.iter().map(|w| (w.block, 3)).collect();
    let want = c.sums((&sources::name(&RID), &runs, 6 * six.len()), u128::add, |x, s| {
        let piece = |i: usize| x.below(P, i, 4 * six[i / 6].block + 2 * (i % 6));
        (0..s.len()).filter(|i| x.gives(&six[i / 6])).for_each(|i| s[i] += piece(i))
    });
    check("values modulo P", c.large(|j| got[j].p.iter().flat_map(|x| x.0).collect()), &want, 0, P);
    let own = (0..=p.f).flat_map(|i| owner(&six[i]).own_p[i].0);
    check("own values modulo P", own.map(u128::from).collect(), &want, 0, P);
}

fn cell(t: usize, n: usize, f: usize, sets: usize) -> Cell {
    if cfg!(feature = "lab") {
        panic!("lab shortens the spans");
    }
    let p = Profile::row(Form::Three, t, n, f).unwrap();
    let terms = Terms { n, f, holders: [7; 64], long: Long::Aes, slots: p.slots };
    Cell { p, keys: deal(&terms, &[5; 64], &[1; 64]).unwrap(), sets }
}

fn run(mut c: Cell) {
    batch(&c);
    signing(&c, c.p.t);
    masks(&c);
    c.p = Profile::row(Form::Two, c.p.t, c.p.n, c.p.f).unwrap();
    tossed(&c);
}

/// A holder has 18,564 seeds, so one long span is full, and four short ones.
#[test]
#[cfg_attr(feature = "lab", ignore = "lab shortens the spans")]
fn sums_are_exact_at_13_of_19() {
    run(cell(13, 19, 6, 27_132));
}

/// A holder has 43,758 seeds, so the masks modulo P do not fit their words with no reduction.
#[test]
#[cfg_attr(feature = "lab", ignore = "lab shortens the spans")]
fn masks_of_key_generation_are_exact_at_17_of_19() {
    masks(&cell(17, 19, 8, 75_582));
}

/// A holder has 319,770 seeds, so the values modulo P do not fit their words with no reduction.
#[test]
#[cfg_attr(feature = "lab", ignore = "lab shortens the spans")]
fn values_of_signing_are_exact_at_17_of_23() {
    signing(&cell(17, 23, 8, 490_314), 1);
}

/// A holder has 735,471 seeds, so 44 long spans are full.
#[test]
#[ignore = "takes 45 minutes of processor time, and 2.5 GB"]
fn sums_are_exact_at_17_of_25() {
    run(cell(17, 25, 8, 1_081_575));
}

/// A move reads the family of its signers, where no holder has seeds for one span.
#[test]
fn a_move_fills_no_span() {
    for (t, n, d, most) in [(5, 9, 3, 6), (17, 25, 10, 12_881)] {
        let p = Profile::row(Form::Three, t, n, d).unwrap();
        for first in [0, 3] {
            let family = families::for_signers(&p, p.arc(first, t)).unwrap();
            let held = |j: usize| family.sets().iter().filter(|&&set| set >> j & 1 == 0).count();
            assert_eq!((0..n).map(held).max(), Some(most));
        }
    }
}

//! Real batches of nonces and kits against the values in the clear, and the release of the first kind.
#[allow(dead_code)]
#[path = "common/keys.rs"]
mod common;

use harness::seed::Seeds;
use mldsa::{Q, ring};
use seed_engine::hash::{self, Digest, Key};
use seed_engine::keys::{self, Keys, Long, Terms};
use seed_engine::name::{Request, Salt};
use seed_engine::prime::{self, P};
use seed_engine::program::{Plan, members};
use seed_engine::relay::Relay;
use seed_engine::{Set, fq, gr};
use serac::answer::{self, Names, Statistic};
use serac::items::{Blinds, Kit, Nonce};
use serac::key::Share;
use serac::profile::Profile;
use serac::view::Limits;
use serac::{Abort, deposits, kits, nonces, tables};

struct World {
    p: Profile,
    terms: Terms,
    keys: Vec<Keys>,
    shares: Vec<Share>,
    signers: Set,
    all: Set,
    without: u64,
}

/// What a batch cost: bytes from the busiest party, bytes to it, and rounds from Join to Verdict.
type Cost = (usize, usize, usize);
type Step<'a> = &'a mut dyn FnMut(usize, &[u8]) -> Result<Vec<u8>, Abort>;
type Lie<'a> = &'a mut dyn FnMut(usize, &mut Vec<Vec<u8>>);
/// Points of bits and of values modulo 2^n that a party showed after Join, slot by slot.
type Shown = Vec<(Vec<Vec<u64>>, Vec<u64>)>;

impl World {
    fn new(t: usize, n: usize, f: usize) -> World {
        let p = Profile::row(t, n, f, 2).unwrap();
        let keys = common::set_up(&p, Long::Aes, Seeds::Fixed("items"));
        let terms = keys[0].terms;
        let shares = common::dealt(&p, &keys, Seeds::Fixed("items"));
        World { p, terms, keys, shares, signers: ((1 << t) - 1) << (n - t), all: (1 << n) - 1, without: 0 }
    }

    fn request(&self, run: u8) -> (Vec<Salt>, Request) {
        let kid = self.shares[0].group().kid;
        let salt = |k: &Keys| Salt::draw(k, &kid, &hash::digest("salt", &[&[run, k.me as u8]]));
        let salts: Vec<_> = self.keys.iter().map(salt).collect();
        let (setup, sent) = (self.keys[0].name, salts.iter().map(|s| s.bytes()).collect());
        (salts, Request { kid, setup, preparers: self.all, outsiders: 0, body: vec![run], salts: sent })
    }

    /// Runs rounds up to the replies to Verdict.
    fn rounds(
        &self,
        plan: Plan,
        request: &Request,
        mut sent: Vec<Vec<u8>>,
        lie: Lie,
        step: Step,
    ) -> Result<(Vec<Vec<u8>>, Cost), Abort> {
        let (last, mut relay) = (plan.rounds() + 1, Relay::new(plan, &request.name(b"")));
        let (mut up, mut down) = (vec![0; sent.len()], vec![0; sent.len()]);
        for round in 0.. {
            let mut replies = relay.round(&sent)?;
            lie(round, &mut replies);
            (0..sent.len())
                .for_each(|j| (up[j], down[j]) = (up[j] + sent[j].len(), down[j] + replies[j].len()));
            if round == last {
                return Ok((replies, (*up.iter().max().unwrap(), *down.iter().max().unwrap(), last + 1)));
            }
            sent = replies.iter().enumerate().map(|(j, r)| step(j, r)).collect::<Result<_, _>>()?;
        }
        unreachable!()
    }

    #[allow(clippy::type_complexity)]
    fn nonces(
        &self,
        run: u8,
        count: usize,
        lie: Lie,
    ) -> Result<(Digest, Vec<Vec<Nonce>>, Vec<Shown>, Cost), Abort> {
        let ((salts, request), mut shown) = (self.request(run), vec![Vec::new(); self.terms.n]);
        let start = |(j, salt)| {
            nonces::Batch::start_without(
                &self.shares[j],
                &self.keys[j],
                salt,
                &request,
                &Limits::new(&self.p),
                (self.signers, count),
                self.without,
            )
            .unwrap()
        };
        let (mut batches, sent): (Vec<_>, Vec<_>) = salts.into_iter().enumerate().map(start).unzip();
        let plan = nonces::plan(&self.p, &self.terms, self.signers, self.all, count)?;
        let (replies, cost) = self.rounds(plan, &request, sent, lie, &mut |j, reply| {
            batches[j].step_with(&self.shares[j], &self.keys[j], reply, &mut |l, run| {
                for s in l.slots.iter().filter(|_| run.done() == 0).collect::<Vec<_>>() {
                    let bits = s.fair.iter().map(|&w| run.bits(w).to_vec()).collect();
                    shown[j].push((bits, run.wide(s.lifted[5].0).to_vec()));
                }
            })
        })?;
        let end = |(j, b): (usize, nonces::Batch)| b.finish(&self.shares[j], &replies[j]);
        let made: Vec<_> = batches.into_iter().enumerate().map(end).collect::<Result<_, _>>()?;
        Ok((made[0].0, made.into_iter().map(|m| m.1).collect(), shown, cost))
    }

    #[allow(clippy::type_complexity)]
    fn kits(
        &self,
        run: u8,
        count: usize,
        lie: Lie,
    ) -> Result<(Digest, Vec<(Vec<Kit>, Blinds)>, Vec<Shown>, Cost), Abort> {
        let ((salts, request), mut shown) = (self.request(run), vec![Vec::new(); self.terms.n]);
        let start = |(j, salt)| {
            kits::Batch::start_without(
                &self.shares[j],
                &self.keys[j],
                salt,
                &request,
                (self.signers, count),
                self.without,
            )
            .unwrap()
        };
        let (mut batches, sent): (Vec<_>, Vec<_>) = salts.into_iter().enumerate().map(start).unzip();
        let plan = kits::plan(&self.p, &self.terms, self.signers, self.all, count)?;
        let (replies, cost) = self.rounds(plan, &request, sent, lie, &mut |j, reply| {
            batches[j].step_with(&self.shares[j], &self.keys[j], reply, &mut |l, run| {
                for s in l.slots.iter().filter(|_| run.done() == 0).collect::<Vec<_>>() {
                    let bits = s.fair.iter().map(|&w| run.bits(w).to_vec()).collect();
                    shown[j].push((bits, run.wide(s.mask.1).to_vec()));
                }
            })
        })?;
        let end = |(j, b): (usize, kits::Batch)| b.finish(&self.shares[j], &replies[j]);
        let made: Vec<_> = batches.into_iter().enumerate().map(end).collect::<Result<_, _>>()?;
        Ok((made[0].0, made.into_iter().map(|m| (m.1, m.2)).collect(), shown, cost))
    }

    /// The first f + 1 holders.
    fn few(&self) -> Set {
        (1 << (self.terms.f + 1)) - 1
    }

    /// The bits of wire i in slot s, and the values modulo 2^64 beside them.
    fn open(&self, shown: &[Shown], s: usize) -> (Vec<Vec<u64>>, Vec<u64>) {
        let (e, at) = (self.terms.small(), self.terms.slot(s));
        let mut bits: Vec<Vec<u64>> = shown[0][s].0.iter().map(|x| vec![0; x.len()]).collect();
        let mut wide = vec![0u64; shown[0][s].1.len() / e.m];
        for j in members(self.few()) {
            let add = |(to, x): (&mut Vec<u64>, &Vec<u64>)| {
                e.add_scaled(to, x, x.len() / e.m, e.lagrange_at(self.few(), j, at))
            };
            bits.iter_mut().zip(&shown[j][s].0).for_each(add);
            let part = gr::first(e, &shown[j][s].1, &gr::lagrange(e, self.few(), j, at));
            wide.iter_mut().zip(part).for_each(|(a, b)| *a = a.wrapping_add(b));
        }
        (bits, wide)
    }

    fn over_p(&self, set: Set, point: &dyn Fn(usize) -> u64) -> u64 {
        members(set).iter().fold(0, |x, &j| prime::add(x, prime::mul(prime::lagrange(set, j), point(j))))
    }

    fn s1(&self) -> Vec<i64> {
        let mut s = [[0; 256]; 5];
        for (j, l, i) in
            members(self.few()).iter().flat_map(|&j| (0..1280).map(move |i| (j, i / 256, i % 256)))
        {
            s[l][i] =
                ring::add(s[l][i], ring::mul(fq::lagrange(self.few(), j), self.shares[j].points().0[l][i]));
        }
        s.iter_mut().for_each(ring::intt);
        s.iter().flatten().map(|&x| ring::centre(x) as i64).collect()
    }

    fn layer(&self, j: usize) -> Vec<Key> {
        let key = |l: usize| hash::short(&[9; 32], "layer", &[&[j.min(l) as u8, j.max(l) as u8]]);
        (0..self.terms.n).map(key).collect()
    }
}

fn number(bits: &[Vec<u64>], lane: usize) -> u64 {
    bits.iter().enumerate().map(|(i, b)| (b[lane / 64] >> (lane % 64) & 1) << i).sum()
}

fn pick(cells: &[tables::Cell], bits: &[Vec<u64>], n: usize, lane: usize) -> u64 {
    let (j, x) = (number(&bits[..n], lane), !number(&bits[n..], lane) & gr::mask(bits.len() - n));
    if x < cells[j as usize].0 { j } else { cells[j as usize].1 as u64 }
}

const ROWS: [(usize, usize, usize); 5] = [(3, 4, 1), (5, 7, 2), (9, 13, 4), (2, 3, 1), (3, 5, 2)];

#[test]
fn nonces_are_draws_from_the_table() {
    for (t, n, f) in ROWS {
        let (w, count) = (World::new(t, n, f), 6);
        let (_, made, shown, cost) = w.nonces(1, count, &mut |_, _| {}).unwrap();
        let (s1, seeds, mut square) = (w.s1(), keys::sets(n, f, 0).len() as u64, 0);
        for y in 0..count {
            let ((bits, sign), at) = (w.open(&shown, y % w.terms.slots), y / w.terms.slots);
            let value = |i| pick(&tables::NONCE, &bits, 5, i) as i64 * (1 - 2 * (sign[i] & 1) as i64);
            let x: Vec<i64> = (1280 * at..1280 * (at + 1)).map(value).collect();
            for i in 0..1280 {
                let sum: u32 = members(w.signers).iter().map(|&j| made[j][y].share[i]).sum();
                assert_eq!(sum % (1 << 17), (w.p.scale as i64 * x[i]).rem_euclid(1 << 17) as u32);
                square += x[i] * x[i];
            }
            for i in 0..256 {
                let term = |l: usize, b: usize| [1, -1][(b + i) / 256] * x[l + (b + i) % 256] * s1[l + b];
                let u: i64 = (0..1280).map(|k| term(k / 256 * 256, k % 256)).sum();
                let [a, b] = [w.few(), w.few() << (n - f - 1)].map(|set| w.over_p(set, &|j| made[j][y].u[i]));
                let gap = prime::sub(a, prime::up(u.rem_euclid(1 << 17) as u64));
                assert!(a == b && gap.min(P - gap) <= seeds / 2 + 2);
            }
            assert!(members(w.all & !w.signers).iter().all(|&j| made[j][y].share.is_empty()));
        }
        assert!((8.4..9.6).contains(&(square as f64 / (1280 * count) as f64)));
        println!("{t} of {n}: {count} nonces, sent, received, rounds {cost:?}");
    }
}

#[test]
fn kits_hold_the_cell_of_mask_and_coin() {
    for (t, n, f) in ROWS {
        let (w, count) = (World::new(t, n, f), 70);
        let (_, made, shown, cost) = w.kits(2, count, &mut |_, _| {}).unwrap();
        let (e, row, seeds) = (w.terms.small(), tables::row(w.p.scale), keys::sets(n, f, 0).len() as u64);
        let open: Vec<_> = (0..w.terms.slots).map(|s| w.open(&shown, s)).collect();
        for y in 0..count {
            let ((bits, second), at) = (&open[y % w.terms.slots], y / w.terms.slots);
            let digit =
                |g: usize| pick(&tables::DIGITS[row][g], &bits[51 * g..51 * g + 51], 4, at) << (4 * g);
            let (low, top) = ((0..10).map(digit).sum::<u64>(), !number(&bits[510..], at) & gr::mask(47));
            let coin = if top < tables::TOP[row] { (1 << 40) + low % (1 << 29) } else { low };
            let cell = (second[at].wrapping_add(coin) & gr::mask(41)) >> 35;
            for a in 0..64 {
                let slot = w.terms.slot(made[0].0[y].slot);
                let term = |&j: &usize| e.mul(e.lagrange_at(w.few(), j, slot), made[j].0[y].products[a]);
                assert_eq!(
                    members(w.few()).iter().map(term).fold(0, |x, y| x ^ y),
                    (a as u64 & cell == a as u64) as u8
                );
            }
            let mask = w.over_p(w.few(), &|j| made[j].0[y].mask);
            assert!(
                prime::down(mask).wrapping_add(seeds).wrapping_sub(second[at]) & gr::mask(41) <= 2 * seeds
            );
        }
        println!("{t} of {n}: {count} kits, sent, received, rounds {cost:?}");
    }
}

#[test]
fn a_false_reply_fails_the_batch() {
    for (t, n, f) in [(3, 4, 1), (5, 7, 2), (2, 3, 1), (3, 5, 2)] {
        let w = World::new(t, n, f);
        for (round, at, bit) in
            [(1, 0, 2), (1, 9000, 16), (2, 5, 1), (40, 7, 8), (64, 3, 4), (65, 2, 1), (65, 500, 64)]
        {
            let mut lie = |r: usize, all: &mut Vec<Vec<u8>>| {
                all.iter_mut().filter(|_| r == round).for_each(|m| m[at] ^= bit)
            };
            assert_eq!(w.nonces(3, 2, &mut lie).err(), Some(Abort::Test), "nonces, round {round}");
        }
        for (round, at, bit) in
            [(1, 70, 2), (1, 200, 32), (2, 0, 1), (2, 60, 2), (30, 3, 1), (70, 0, 2), (93, 1, 1)]
        {
            let mut lie = |r: usize, all: &mut Vec<Vec<u8>>| {
                all.iter_mut().filter(|_| r == round).for_each(|m| m[at] ^= bit)
            };
            assert!(w.kits(4, 16, &mut lie).is_err(), "kits, round {round}");
        }
        assert!(w.nonces(3, 2, &mut |_, _| {}).is_ok() && w.kits(4, 16, &mut |_, _| {}).is_ok());
    }
}

#[test]
fn an_unchecked_u_moves_by_a_known_amount() {
    let mut w = World::new(3, 4, 1);
    let u = |w: &World, made: &[Vec<Nonce>]| w.over_p(w.few(), &|j| made[j][0].u[0]);
    let honest = u(&w, &w.nonces(7, 2, &mut |_, _| {}).unwrap().1);
    let mut lie =
        |r: usize, all: &mut Vec<Vec<u8>>| all.iter_mut().filter(|_| r == 65).for_each(|m| m[2] ^= 1);
    assert_eq!(w.nonces(7, 2, &mut lie).err(), Some(Abort::Test));
    w.without = seed_engine::rule::OPEN_ROWS;
    let gap = prime::sub(u(&w, &w.nonces(7, 2, &mut lie).unwrap().1), honest);
    assert!(gap.abs_diff(P / 2) <= 1);
}

#[test]
fn other_sets_counts_and_lengths_are_refused() {
    let w = World::new(3, 5, 2);
    for (signers, all, count, good) in
        [(7, 31, 1, true), (3, 31, 1, false), (7, 15, 1, false), (35, 31, 1, false), (7, 31, 0, false)]
    {
        assert_eq!(nonces::plan(&w.p, &w.terms, signers, all, count).is_ok(), good);
        assert_eq!(kits::plan(&w.p, &w.terms, signers, all, count).is_ok(), good);
    }
    assert!(
        nonces::plan(&w.p, &w.terms, 7, 31, 129).is_err() && kits::plan(&w.p, &w.terms, 7, 31, 1025).is_err()
    );
    assert!(nonces::plan(&w.p, &World::new(3, 4, 1).terms, 7, 31, 1).is_err());
    let (zeros, mut high) = (vec![0; 2 * 9408], vec![0; 2 * 9408]);
    high[..7].fill(255);
    assert!(
        deposits::nonce_sums(2, std::slice::from_ref(&zeros)).is_ok()
            && deposits::nonce_sums(2, &[high]).is_err()
    );
    assert!(
        deposits::nonce_sums(1, std::slice::from_ref(&zeros)).is_err()
            && deposits::pool_sums(3, 1, &[zeros]).is_err()
    );
}

/// D is true, off by one or off by half the circle, or the reply to Open is false.
#[test]
fn the_first_kind_releases_on_a_true_pass_only() {
    let (w, count) = (World::new(3, 5, 2), 24);
    let (pool, kits, ..) = w.kits(5, count, &mut |_, _| {}).unwrap();
    let (batch, made, ..) = w.nonces(6, 2, &mut |_, _| {}).unwrap();
    let (helpers, signers, limits) = (members(w.all & !w.signers), members(w.signers), Limits::new(&w.p));
    let first =
        |&j: &usize| deposits::of_pool((&w.shares[j], &limits), &w.layer(j), &pool, &kits[j].1, &kits[j].0);
    let second = |&j: &usize| {
        deposits::of_nonces((&w.shares[j], &limits), &w.layer(j), &pool, &kits[j].1, &batch, &made[j])
    };
    let of_pool = deposits::pool_sums(3, count, &helpers.iter().map(first).collect::<Vec<_>>()).unwrap();
    let of_nonces = deposits::nonce_sums(2, &helpers.iter().map(second).collect::<Vec<_>>()).unwrap();
    let (e, mut seen) = (w.terms.small(), [0; 2]);
    for (y, lie) in (0..count).map(|y| (y, y % 4)) {
        let (names, view) =
            (Names { kit: (pool, y), nonce: (batch, y % 2) }, hash::digest("view", &[&[y as u8]]));
        let c = mldsa::sample::try_challenge(mldsa::Set::MlDsa65, &view).0;
        let (t, layers): (_, Vec<_>) = (Statistic::new(&limits, &c), (0..5).map(|j| w.layer(j)).collect());
        let point = |j: usize| prime::add(t.on(&made[j][y % 2].u, w.shares[j].points().3), kits[j].0[y].mask);
        let d = prime::add(
            w.over_p(w.signers, &point),
            [0, 0, 1, 0][lie] + [0, P / 2, 0, 0][lie] * (y as u64 / 12),
        );
        let own = |j: usize| (&w.shares[j], &layers[j][..], &limits);
        let mut sent = vec![Vec::new(); 3];
        for (i, &j) in signers.iter().enumerate() {
            let (kit, u) = (&kits[j].0[y], &made[j][y % 2].u);
            answer::send_open(own(j), &names, kit, &view, &t, d, &kits[j].1, u, &mut sent[i]);
        }
        let mut reply =
            answer::opened(&t, d, &of_pool[0], &of_pool[1 + y], &of_nonces[y % 2], &sent).unwrap();
        reply[40] ^= (lie == 3) as u8;
        let mut sent = vec![Vec::new(); 3];
        for (i, &j) in signers.iter().enumerate() {
            let z = [j as u32; 1280];
            answer::send_answer(own(j), &names, &kits[j].0[y], &view, &reply, &z, &mut sent[i]).unwrap();
            assert_eq!(sent[i].len(), answer::answer_bytes(3));
        }
        let z = answer::answered(&limits, &view, &reply, w.signers, &of_pool[1 + y], &sent).unwrap();
        let term = |&j: &usize| {
            let point = (0..64)
                .filter(|a| kits::verdict(d) >> a & 1 == 1)
                .fold(0, |x, a| x ^ kits[j].0[y].products[a]);
            e.mul(e.lagrange(w.few(), j), point)
        };
        let passes = members(w.few()).iter().map(term).fold(0, |x, y| x ^ y) == 1
            && (lie == 0 || (lie == 1 && y < 12));
        assert_eq!(z.iter().all(|&x| x == 9), passes);
        assert!(passes || z.iter().filter(|&&x| x < Q / 2).count().abs_diff(640) < 120);
        seen[passes as usize] += 1;
    }
    assert!(seen[1] >= 5);
}

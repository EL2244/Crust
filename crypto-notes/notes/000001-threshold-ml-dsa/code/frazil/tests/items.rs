//! Real batches against the values in the clear.
#[allow(dead_code)]
#[path = "common/pool.rs"]
mod pool;

use frazil::batch::{self, Batch, Layout};
use frazil::coordinator::Schedule;
use frazil::fixed::Names;
use frazil::items::{LABEL, Made, Order};
use frazil::key::Share;
use frazil::profile::{Form, GAMMA, PLACES, Profile};
use frazil::{Abort, Coordinator, families, lab, rule};
use mldsa::{Q, ring};
use seed_engine::family::Family;
use seed_engine::keys::{self, Keys, Long, Terms};
use seed_engine::name::{Request, Salt};
use seed_engine::pieces::Pieces;
use seed_engine::program::{Place, Plan, members};
use seed_engine::relay::Relay;
use seed_engine::run::Run;
use seed_engine::{Set, fq, gr, hash, large};

struct World {
    p: Profile,
    keys: Vec<Keys>,
    /// With fixed signers, the second keys.
    second: Option<Vec<Keys>>,
    shares: Vec<Share>,
    s: Vec<i32>,
}

type Lie<'a> = &'a mut dyn FnMut(&Plan, usize, &mut Vec<Vec<u8>>);
type Hook<'a> = &'a mut dyn FnMut(usize, &Layout, &mut Run);

/// What all holders hold.
struct End(Vec<Made>);

fn order(attempts: usize, kits: usize, short: bool) -> Order {
    Order { attempts, kits, coins: 1, short, turn: 0 }
}

impl World {
    fn new(form: Form, (t, n, f): (usize, usize, usize), long: Long) -> World {
        World::on(Profile::row(form, t, n, f).unwrap(), long)
    }

    fn on(mut p: Profile, long: Long) -> World {
        p.signers = 0b101010101 * p.fixed() as u32;
        let terms = Terms { n: p.n, f: p.f, holders: [7; 64], long, slots: p.slots };
        let on = |x: Family| keys::deal_on(&terms, &x, &[5; 64], &[1; 64]).unwrap();
        let keys = families::covering(&p).map_or_else(|| keys::deal(&terms, &[5; 64], &[1; 64]).unwrap(), on);
        let ((shares, s), second) =
            (lab::deal(&p, &keys, &[2; 64]), families::for_signers(&p, p.signers).map(on));
        World { p, keys, second, shares, s }
    }

    fn run(&self, run: u8, order: Order, without: (u64, u64), lie: Lie, hook: Hook) -> Result<End, Abort> {
        let (kid, setup, all) = (self.shares[0].group().kid, self.keys[0].name, self.p.all());
        let salt = |k: &Keys| Salt::draw(k, &kid, &hash::digest("salt", &[&[run, k.me as u8]]));
        let salts: Vec<_> = self.keys.iter().map(salt).collect();
        let sent = salts.iter().map(|s| s.bytes()).collect();
        let request = Request { kid, setup, preparers: all, outsiders: 0, body: order.encode(), salts: sent };
        let start = |(j, salt)| {
            Batch::start(&self.shares[j], &self.keys[j], salt, (&request, &[]), &order, without).unwrap()
        };
        let (mut batches, mut sent): (Vec<_>, Vec<_>) = salts.into_iter().enumerate().map(start).unzip();
        let plan = Layout::new(&self.p, &self.keys[0].terms, &order, without.0)?.1;
        let mut relay = Relay::new(plan.clone(), &request.name(b""));
        for round in 0.. {
            let mut replies = relay.round(&sent)?;
            lie(&plan, round, &mut replies);
            if round == plan.rounds() + 1 {
                let end = |(j, b): (usize, Batch)| b.finish(&self.shares[j], &replies[j]);
                let made = batches.into_iter().enumerate().map(end).collect::<Result<_, _>>()?;
                return Ok(End(made));
            }
            let step = |(j, b): (usize, &mut Batch)| {
                b.step_with(
                    &self.shares[j],
                    (&self.keys[j], &self.second.as_ref().unwrap_or(&self.keys)[j]),
                    &replies[j],
                    &mut |l, run| hook(j, l, run),
                )
            };
            sent = batches.iter_mut().enumerate().map(step).collect::<Result<_, _>>()?;
        }
        unreachable!()
    }

    /// An honest run. What a signer keeps has the lengths and ranges that the benchmark counts.
    fn honest(&self, run: u8, order: Order, without: u64) -> End {
        let end = self.run(run, order, (without, 0), &mut |_, _, _| {}, &mut |_, _, _| {}).unwrap();
        let (x, m, made) = (pool::lengths(&self.p), self.p.modulus(), &end.0[0]);
        let under = |v: &[u32], m: u64| v.iter().all(|x| (*x as u64) < m);
        for a in &made.attempts {
            assert_eq!([a.packed.len(), a.u.len(), a.gamma.len(), a.labels.len()], x[..4]);
            assert!(a.u.iter().chain(&a.gamma).all(|x| *x < m) && under(&a.labels, m));
            assert!(under(&a.packed, Q as u64));
        }
        for k in &made.kits {
            assert!(k.bits.len() == x[4] && k.mask < m && k.bits.iter().all(|b| b >> self.p.small().m == 0));
        }
        assert!(made.steps.len() == x[5] && under(&made.steps, m));
        end
    }

    /// Values modulo 2^n at a slot, from the planes of a panel. All coordinates but the first must vanish.
    fn in_ring(&self, panel: Set, slot: usize, n: usize, points: &dyn Fn(usize) -> Vec<u64>) -> Vec<u64> {
        let (e, mut sum) = (self.p.small(), vec![0; points(0).len()]);
        for j in members(panel) {
            gr::add_scaled(e, &mut sum, &points(j), &gr::lagrange(e, panel, j, self.p.slot(slot)), n);
        }
        assert!(sum[sum.len() / e.m..].iter().all(|x| x & gr::mask(n) == 0));
        sum[..sum.len() / e.m].iter().map(|x| x & gr::mask(n)).collect()
    }

    /// Values modulo m at 0, for a modulus to which all differences of points are prime.
    fn modulo(&self, panel: Set, m: u64, points: &dyn Fn(usize) -> Vec<u64>) -> Vec<u64> {
        let (mut sum, m) = (vec![0; points(members(panel)[0]).len()], m as i128);
        for j in members(panel) {
            let others = || members(panel & !(1 << j)).into_iter().map(|u| u as i128);
            let (mut a, mut b) =
                ((others().map(|u| u - j as i128).product::<i128>().rem_euclid(m), 1), (m, 0));
            while b.0 != 0 {
                (a, b) = (b, (a.0 % b.0, a.1 - a.0 / b.0 * b.1));
            }
            let weight = (others().map(|u| u + 1).product::<i128>() % m * a.1).rem_euclid(m);
            sum.iter_mut().zip(points(j)).for_each(|(s, x)| *s = (*s + weight * x as i128) % m);
        }
        sum.into_iter().map(|x| x as u64).collect()
    }

    fn panels(&self) -> [Set; 2] {
        [self.p.arc(0, self.p.f + 1), self.p.arc(self.p.n - 1 - self.p.f, self.p.f + 1)]
    }

    /// The same for all that signers read after the message.
    fn late(&self) -> [Set; 2] {
        if self.p.fixed() { [0b10101, 0b101010000] } else { self.panels() }
    }

    /// x of an attempt, as integers.
    fn nonce(&self, made: &[Made], y: usize) -> Vec<i64> {
        let part = |a: usize| {
            let (n, slot) = (self.p.ring(a), made[0].nonces[y].slot);
            let [x, other] =
                self.panels().map(|s| self.in_ring(s, slot, n, &|j| made[j].nonces[y].x[a].clone()));
            assert_eq!(x, other);
            x.into_iter().map(move |v| v as i64 - ((v >> (n - 1)) << n) as i64)
        };
        part(0).chain(part(1)).collect()
    }

    /// The verdict bits of a kit.
    fn verdicts(&self, made: &[Made], y: usize, panel: Set) -> Vec<u8> {
        let (e, at) = (self.p.small(), self.p.slot(made[0].kits[y].slot));
        let bit = |i| {
            members(panel)
                .iter()
                .fold(0, |s, &j| s ^ e.mul(e.lagrange_at(panel, j, at), made[j].kits[y].bits[i]))
        };
        (0..self.p.cells()).map(bit).collect()
    }

    /// The largest distance, in steps of m_0, of the scaled u from m_0 u / 2^n.
    fn gap_of_u(&self, made: &[Made], y: usize) -> f64 {
        let (x, m, n) = (self.nonce(made, y), self.p.modulus(), self.p.ring(0));
        let [u, other] = self.late().map(|s| self.modulo(s, m, &|j| made[j].attempts[y].u.clone()));
        assert_eq!(u, other);
        let term = |i: usize, k: usize| {
            let (l, b) = (k / 256, k % 256);
            x[256 * l + (b + i) % 256]
                * self.s[k] as i64
                * if b + i < 256 { 1 } else { -1 }
                * if l < 5 { 1 } else { 2 }
        };
        let gap = |i| distance(u[i], m, (0..2816).map(|k| term(i, k)).sum::<i64>() as i128, 1 << n);
        (0..256).map(gap).fold(0.0, f64::max)
    }
}

/// The distance of a from m b / under on the circle of m steps.
fn distance(a: u64, m: u64, b: i128, under: i128) -> f64 {
    let d = (a as i128 * under - m as i128 * b).rem_euclid(m as i128 * under);
    d.min(m as i128 * under - d) as f64 / under as f64
}

fn seeds(p: &Profile) -> f64 {
    p.sets() as f64
}

const CELLS: [(usize, usize, usize); 6] = [(3, 4, 1), (3, 3, 1), (5, 7, 2), (7, 10, 3), (7, 9, 3), (5, 9, 3)];

fn forms() -> impl Iterator<Item = (Form, (usize, usize, usize))> {
    [Form::Three, Form::Two].into_iter().flat_map(|form| CELLS.map(|c| (form, c)))
}

#[test]
fn attempts_hold_their_values() {
    for (i, (form, cell)) in forms().enumerate() {
        let w = World::new(form, cell, [Long::Aes, Long::Keccak][i % 2]);
        let (p, kits) = (w.p, if form == Form::Three { i % 3 } else { 0 });
        let End(made) =
            w.honest(1, Order { turn: 2 * (form == Form::Two) as usize, ..order(5, kits, i % 2 == 0) }, 0);
        let (mut squares, var) = ([0; 2], if form == Form::Three { 8.0 } else { 6.8 });
        for y in 0..5 {
            let x = w.nonce(&made, y);
            assert!(x[..1280].iter().all(|v| v.abs() <= 13) && x[1280..].iter().all(|v| v.abs() <= 26));
            x.iter().enumerate().for_each(|(k, v)| squares[(k >= 1280) as usize] += v * v);
            assert!(x.iter().sum::<i64>().abs() < 600);
            assert!(w.gap_of_u(&made, y) <= (seeds(&p) + 1.0) / if form == Form::Three { 2.0 } else { 1.0 });
            let wide = |v: &[u32]| v.iter().map(|&x| x as u64).collect();
            let [mu, other] = w.late().map(|s| w.modulo(s, Q as u64, &|j| wide(&made[j].nonces[y].mask)));
            assert!(mu == other && mu[0] != mu[1]);
            let signers = if p.fixed() { p.signers } else { p.arc(y, p.t) };
            for k in 0..PLACES[0] {
                let term = |j| {
                    ring::mul(
                        fq::lagrange_at(signers, j, k % p.lanes() + 1),
                        made[j].attempts[y].packed[k / p.lanes()],
                    )
                };
                assert!(
                    k % 97 > 0 || members(signers).into_iter().map(term).fold(0, ring::add) as u64 == mu[k]
                );
            }
            if form == Form::Two {
                let (m, gamma) = (p.modulus(), lab::gamma(&w.s));
                let got = w.modulo(w.late()[1], m, &|j| made[j].attempts[y].gamma.clone());
                let gap =
                    |i: usize| distance(got[i], m, gamma[i] as i128 * p.factor() as i128, large::P as i128);
                assert!((0..GAMMA).all(|i| gap(i) <= seeds(&p) + 1.0));
                let labels = w.modulo(w.late()[0], m, &|j| wide(&made[j].attempts[y].labels));
                for (g, j) in members(p.garblers(2, y)).into_iter().enumerate() {
                    assert_eq!(labels[LABEL * g..LABEL * (g + 1)], wide(&made[j].nonces[y].own));
                }
                let steps = w.modulo(w.late()[1], m, &|j| wide(&made[j].steps));
                assert!((0..p.n).all(|j| steps[LABEL * j..LABEL * (j + 1)] == wide(&made[j].own_step)));
            }
        }
        assert!((squares[0] as f64 / 6400.0 / (var / 3.0) - 1.0).abs() < 0.08);
        assert!((squares[1] as f64 / 7680.0 / var - 1.0).abs() < 0.08);
    }
}

/// For each kit the number o and the verdict bits, and the distance of o above the scaled mask.
fn kits(w: &World, run: u8, order: Order, without: u64) -> Vec<(u64, Vec<u8>, f64)> {
    let (p, mut drawn) = (w.p, vec![Vec::new(); w.p.n]);
    let mut hook = |j: usize, l: &Layout, run: &mut Run| {
        if run.done() == 0 {
            drawn[j] = l
                .kits
                .iter()
                .map(|k| k.circle.iter().map(|b| run.wide(b.drawn).to_vec()).collect::<Vec<_>>())
                .collect();
        }
    };
    let End(made) = w.run(run, order, (without, 0), &mut |_, _, _| {}, &mut hook).unwrap();
    let [masks, other] =
        w.late().map(|s| w.modulo(s, p.modulus(), &|j| made[j].kits.iter().map(|k| k.mask).collect()));
    assert_eq!(masks, other);
    let one = |y: usize| {
        let bit = |i: usize| {
            w.in_ring(w.panels()[0], y % p.slots, 1, &|j| drawn[j][y % p.slots][i].clone())[y / p.slots]
        };
        let (o, [bits, other]) =
            ((0..22).map(|i| bit(i) << i).sum::<u64>(), w.late().map(|s| w.verdicts(&made, y, s)));
        assert_eq!(bits, other);
        let above = o as f64 - masks[y] as f64 / p.modulus() as f64 * 4194304.0;
        (o, bits, (above + 1e4).rem_euclid(4194304.0) - 1e4)
    };
    (0..order.made_kits(&p)).map(one).collect()
}

#[test]
fn kits_hold_their_values() {
    for (form, cell) in forms() {
        let w = World::new(form, cell, Long::Aes);
        let (p, g, three) = (w.p, w.p.cells(), form == Form::Three);
        let all = kits(&w, 1, if three { order(0, 400, false) } else { order(12, 0, true) }, 0);
        let (mut sum, cell) = (0.0, 4194304.0 / g as f64);
        for (o, bits, low) in &all {
            let high = bits.iter().map(|&b| b as usize).sum::<usize>() - p.ahead() - 1;
            let first = (o >> (22 - p.cell_bits())) as usize + g - p.ahead();
            assert!((0..g).all(|i| bits[(first + i) % g] == (i <= p.ahead() + high) as u8));
            assert!(-seeds(&p) - 1.0 <= *low && *low <= cell + seeds(&p) + 1.0);
            sum += low + cell * high as f64;
        }
        let (circle, cap) = (1.4898f64, 123.0 / 128.0);
        let mean = (1.0 - (-circle * cap).exp()) / circle + (-circle * cap).exp() / 256.0;
        assert!(!three || (sum / 400.0 / 4194304.0 - mean).abs() < 0.07);
    }
}

/// With fixed signers the mask of verdict bit i is bit i of block 320 of the kit, in the wide form. Kit 4 is the second
/// one of slot 1.
#[test]
fn the_masks_of_verdict_bits_follow_the_text() {
    let (w, mut seen) = (World::new(Form::Three, (5, 9, 3), Long::Aes), 0);
    let mut hook = |j: usize, l: &Layout, run: &mut Run| {
        let name = hash::digest("frazil/pieces", &[&run.rid()]);
        let (mut pieces, mut words, mut want) =
            (Pieces::new(&w.second.as_ref().unwrap()[j], &name), vec![0; 2], [0; 128]);
        for at in 0..pieces.sets().len() {
            pieces.read(at, &[(4352 * ((1 << 20) + 4) + 320, 1)], &mut words);
            let weight = w.p.small().phi_at(pieces.sets()[at], j, w.p.slot(1));
            (0..128).for_each(|i| want[i] ^= weight * (words[i / 64] >> (i % 64) & 1) as u8);
        }
        let point = |x: &[u64]| (0..4).fold(0, |s, c| s | (x[c] as u8 >> 1 & 1) << c);
        if run.done() == 0 {
            seen += (0..128).all(|i| point(run.bits(l.kits[1].verdicts[i])) == want[i]) as usize;
        }
    };
    assert!(w.run(1, order(0, 6, true), (0, 0), &mut |_, _, _| {}, &mut hook).is_ok() && seen == 9);
}

#[test]
fn pieces_round_fairly_under_the_rule_only() {
    let w = World::new(Form::Two, (5, 7, 2), Long::Aes);
    let gap = |without| w.gap_of_u(&w.honest(1, order(1, 0, true), without).0, 0);
    let (fair, plain) = (gap(0), gap(rule::FAIR_ROUNDING));
    assert!(plain < fair && fair < 22.0, "{plain} {fair}");
}

#[test]
fn the_sign_needs_the_whole_ring() {
    let w = World::new(Form::Three, (3, 3, 1), Long::Aes);
    let most = |without| {
        w.nonce(&w.honest(1, order(1, 0, true), without).0, 0).iter().map(|x| x.abs()).max().unwrap()
    };
    assert!(most(0) <= 26 && most(rule::SIGN) > 4000);
}

/// Where the check folds on slots this relay hashes parts under the digest of the true replies. A liar would mend that,
/// so the rule on these hashes is left out. There it takes fewer places, and one that lies in a part.
fn false_replies(form: Form, cell: (usize, usize, usize)) {
    let (w, kits) = (World::new(form, cell, Long::Aes), 2 * (form == Form::Three) as usize);
    let order = order(2, kits, true);
    let (l, plan) = Layout::new(&w.p, &w.keys[0].terms, &order, 0).unwrap();
    let (nonce, kit) = (&l.nonces[0], &l.kits[0]);
    let open = [nonce.shown, kit.shown, nonce.lifts[1][2].square.unwrap(), kit.low[3].square.unwrap()];
    let kept = [nonce.lifts[0][1].kept.unwrap(), kit.low[5].kept.unwrap()];
    let rows = [seed_engine::rule::OPEN_ROWS, seed_engine::rule::KEPT_ROWS];
    let parts = seed_engine::rule::PART_HASHES;
    let named = open.into_iter().chain(kept).chain(l.gammas.iter().map(|g| g.1));
    let unseen = |x: &Place| (0..w.p.n).filter(|v| plan.reply_at(*x, *v).is_empty()).count() == w.p.f;
    let part = plan.places_in(1).into_iter().find(|x| w.p.spreads() && unseen(x));
    assert_eq!(part.is_some(), w.p.spreads());
    let named = named.map(|x| plan.place_of_public(x)).enumerate();
    for (i, place) in named.filter(|x| part.is_none() || x.0 % 2 == 0).chain(part.map(|x| (5, x))) {
        let mut lie = |plan: &Plan, round: usize, replies: &mut Vec<Vec<u8>>| {
            for v in 0..if round == plan.round(place) { replies.len() } else { 0 } {
                let first = replies[v][plan.reply_at(place, v)].first_mut();
                first.into_iter().for_each(|x| *x ^= if (4..6).contains(&i) { 1 } else { 2 });
            }
        };
        let mut end = |off| w.run(1, order, (0, off), &mut lie, &mut |_, _, _| {}).err();
        assert_eq!((end(parts), end(parts | rows[0] | rows[1])), (Some(Abort::Test), None), "{i}");
    }
    let odd = |plan: &Plan, round: usize, replies: &mut Vec<Vec<u8>>| {
        replies[1][plan.reply_at(plan.place_of_public(open[3]), 1).start] ^= (round == 1) as u8;
    };
    let mut reached = 0;
    let end = w.run(
        1,
        order,
        (0, rows[0]),
        &mut |p, r, v| if r == 1 { odd(p, r, v) } else { reached = r },
        &mut |_, _, _| {},
    );
    assert_eq!((end.err(), reached), (Some(Abort::Test), 0));
}

#[test]
fn false_replies_are_refused_beside_their_twins() {
    std::thread::scope(|s| {
        for (form, cell) in forms().filter(|x| x.1.2 == 1 || x.1.1 == 9) {
            s.spawn(move || false_replies(form, cell));
        }
    });
}

fn false_points(cell: (usize, usize, usize)) {
    let w = World::new(Form::Three, cell, Long::Aes);
    for which in 0..3 {
        let mut hook = |j: usize, l: &Layout, run: &mut Run| {
            let wire = [l.nonces[0].key, l.nonces[0].minus, l.kits[0].covered][which];
            if j == 1 && run.done() == run.plan().ready(wire) {
                let mut points = run.wide(wire).to_vec();
                points[0] ^= 1;
                run.give_wide(wire, points);
            }
        };
        let mut end = |off| w.run(1, order(1, 1, true), (0, off), &mut |_, _, _| {}, &mut hook).err();
        // With folds a false point of the key also spoils the cheater's part of the levels.
        let twin = end(seed_engine::rule::OPEN_ROWS).is_none() || (w.p.folds() && which == 0);
        assert!(end(0) == Some(Abort::Test) && twin);
    }
}

#[test]
fn a_cheater_with_a_false_point_fails_the_batch() {
    std::thread::scope(|s| {
        for cell in [(3, 4, 1), (3, 3, 1), (7, 9, 3), (5, 9, 3)] {
            s.spawn(move || false_points(cell));
        }
    });
}

#[test]
fn gates_bytes_and_rounds_are_those_of_the_proof() {
    for (form, short, bits, rounds) in [
        (Form::Three, false, 421_632, 60),
        (Form::Three, true, 453_632, 13),
        (Form::Two, false, 420_352 + 862, 60),
    ] {
        let p = Profile::row(form, 7, 10, 3).unwrap();
        let terms = Terms { n: 10, f: 3, holders: [0; 64], long: Long::Aes, slots: 4 };
        let down = |o: Order| {
            let plan = batch::plan(&p, &terms, &o).unwrap();
            (8 * (1..=plan.rounds()).map(|r| plan.replied(r, 0)).sum::<usize>(), plan.rounds())
        };
        let (got, gamma) = (down(order(32, 0, short)), 6272 * (form == Form::Two) as usize);
        assert!(got.0.abs_diff(32 * (bits + gamma)) < 32 * 16 && got.1 == rounds, "{got:?}");
        if form == Form::Three {
            let kits = down(order(0, 128, false));
            assert!(kits.0.abs_diff(128 * 1208) <= 128 * 3 && kits.1 == 12, "{kits:?}");
        }
    }
    // On one slot the levels of the check and Open follow.
    let p = Profile::row(Form::Three, 3, 3, 1).unwrap();
    let terms = Terms { n: 3, f: 1, holders: [0; 64], long: Long::Aes, slots: 1 };
    let rounds =
        |short| batch::plan(&p, &terms, &order(if short { 3 } else { 36 }, 3, short)).unwrap().rounds();
    assert_eq!((rounds(false), rounds(true)), (69, 22));
    // So they do on slots, where the check folds.
    let (p, terms) = (Profile::row(Form::Three, 5, 9, 3).unwrap(), Terms { n: 9, f: 3, slots: 3, ..terms });
    let rounds = |o| batch::plan(&p, &terms, &o).unwrap().rounds();
    assert_eq!((rounds(order(36, 3, false)), rounds(order(3, 3, true))), (69, 22));
}

/// The fields of a profile are public, so a caller can hand in values that fit no row.
#[test]
fn programs_and_coordinators_refuse_a_profile_outside_the_table() {
    let (w, pace) =
        (World::new(Form::Three, (3, 4, 1), Long::Aes), Schedule { width: 3, ahead: 3, length: 9, least: 9 });
    let taken = |p: Profile| {
        let mut group = w.shares[0].group().clone();
        group.profile = p;
        let terms = Terms { n: p.n, f: p.f, slots: p.slots, ..w.keys[0].terms };
        let names = Names { signers: 31, setup: [0; 64], last: [0; 64] };
        let lead = if p.fixed() {
            Coordinator::for_signers(&group, &terms, pace, &names)
        } else {
            Coordinator::new(&group, &terms, pace)
        };
        [
            Layout::new(&p, &terms, &order(3, 3, true), 0).err(),
            batch::plan(&p, &terms, &order(3, 3, true)).err(),
            lead.err(),
        ]
    };
    for p in [w.p, Profile::row(Form::Three, 5, 9, 3).unwrap()] {
        assert_eq!(taken(p), [None; 3]);
        for other in [
            Profile { level: p.level - 1, ..p },
            Profile { panels: [p.n + 1; 2], ..p },
            Profile { digits: 1, ..p },
            Profile { cheaters: p.f + 1, ..p },
            Profile { t: p.n + 1, ..p },
            Profile { f: p.n, ..p },
            Profile { slots: 0, ..p },
            Profile { n: 40, ..p },
        ] {
            assert_eq!(taken(other), [Some(Abort::Order); 3], "{other:?}");
        }
    }
}

/// A key of the robust form serves that form alone.
#[test]
fn a_batch_starts_on_no_share_of_the_robust_form() {
    let start = |p: Profile| {
        let (w, one) = (World::on(p, Long::Aes), order(2, 2, true));
        let (kid, setup) = (w.shares[0].group().kid, w.keys[0].name);
        let mut salts: Vec<_> = w.keys.iter().map(|k| Salt::draw(k, &kid, &[1; 64])).collect();
        let sent = salts.iter().map(|s| s.bytes()).collect();
        let request = Request { kid, setup, preparers: 15, outsiders: 0, body: one.encode(), salts: sent };
        [
            Batch::start(&w.shares[0], &w.keys[0], salts.remove(0), (&request, &[]), &one, (0, 0)).err(),
            batch::plan(&p, &w.keys[0].terms, &one).err(),
        ]
    };
    let (plain, firm) =
        (Profile::row(Form::Three, 3, 4, 1).unwrap(), Profile::decode(&[4, 3, 4, 1, 1]).unwrap());
    assert_eq!([start(plain), start(firm)], [[None; 2], [Some(Abort::Order); 2]]);
}

/// The largest batches read few enough numbers of whitened streams.
#[cfg(feature = "whitened")]
#[test]
fn the_largest_batches_fit_whitened_streams() {
    let rows = [(3, 3, 1), (3, 4, 1), (17, 17, 8), (17, 19, 8), (17, 25, 8), (21, 25, 10), (17, 25, 10)];
    for (form, (t, n, f)) in [Form::Three, Form::Two].into_iter().flat_map(|x| rows.map(|r| (x, r))) {
        let (p, kits) = (Profile::row(form, t, n, f).unwrap(), 512 * (form == Form::Three) as usize);
        let terms = Terms { n, f, holders: [0; 64], long: Long::Whitened, slots: p.slots };
        let fits = |p: Profile| [false, true].map(|x| batch::plan(&p, &terms, &order(128, kits, x)).is_ok());
        assert_eq!(fits(p), [true; 2]);
        #[cfg(feature = "levers")]
        assert!([27, 31].iter().all(|&x| !p.with_levers(x).valid() || fits(p.with_levers(x)) == [true; 2]));
    }
}

#[cfg(feature = "levers")]
mod levers {
    use super::*;
    use frazil::levers::{ADDERS, HALF, SHARED, tables};
    use seed_engine::lab::Data;
    use seed_engine::program::Wire;

    const ALL: u8 = SHARED | HALF | ADDERS;

    fn world(form: Form, (t, n, f): (usize, usize, usize), levers: u8) -> World {
        World::on(Profile::row(form, t, n, f).unwrap().with_levers(levers), Long::Aes)
    }

    #[test]
    fn nonces_hold_their_values() {
        let kinds = [SHARED, SHARED | HALF, ADDERS, SHARED | ADDERS, ALL];
        for (i, (form, cell)) in forms().filter(|x| x.1.1 != 9).enumerate() {
            for (levers, short) in kinds.into_iter().flat_map(|x| [(x, false), (x, true)]) {
                let w = world(form, cell, levers);
                if !w.p.valid() || (short && i % 4 != 1) {
                    continue;
                }
                let (three, half) = (form == Form::Three, w.p.pulls(HALF) as i64);
                let End(made) = w.honest(1, order(5, (i % 2) * three as usize, short), 0);
                let (mut squares, var) = ([0; 2], if three { 8.0 } else { 6.8 } * (1 + 3 * half) as f64);
                for y in 0..5 {
                    let x = w.nonce(&made, y);
                    assert!(
                        x.iter().all(|v| half == 0 || v & 1 == 1)
                            && x.iter().sum::<i64>().abs() < 600 << half
                    );
                    x.iter().enumerate().for_each(|(k, v)| squares[(k >= 1280) as usize] += v * v);
                    assert!(w.gap_of_u(&made, y) <= (seeds(&w.p) + 1.0) / if three { 2.0 } else { 1.0 });
                }
                assert!((squares[0] as f64 / 6400.0 / (var / 3.0) - 1.0).abs() < 0.08);
                assert!((squares[1] as f64 / 7680.0 / var - 1.0).abs() < 0.08);
            }
        }
    }

    #[test]
    fn bits_and_rounds_are_those_of_the_proof() {
        for ((t, n, f), levers, short, bits, rounds) in [
            ((7, 10, 3), SHARED, false, 330_900, 81),
            ((7, 10, 3), SHARED | HALF, false, 318_356, 81),
            ((7, 10, 3), SHARED, true, 466_432, 14),
            ((7, 10, 3), SHARED | HALF, true, 453_888, 14),
            ((3, 4, 1), ALL, false, 259_732, 88),
            ((3, 4, 1), ADDERS, false, 353_024, 67),
            ((3, 4, 1), ALL, true, 453_888, 14),
            ((3, 3, 1), ALL, false, 216_212, 88 + 9),
            ((3, 3, 1), SHARED | HALF, false, 318_356, 81 + 9),
        ] {
            let p = Profile::row(Form::Three, t, n, f).unwrap().with_levers(levers);
            let terms = Terms { n, f, holders: [0; 64], long: Long::Aes, slots: p.slots };
            let plan = batch::plan(&p, &terms, &order(32, 0, short)).unwrap();
            let drawn = plan.rounds() - 9 * p.folds() as usize;
            let got = 8 * (1..=drawn).map(|r| plan.replied(r, 0)).sum::<usize>();
            assert!(got.abs_diff(32 * bits) < 32 * 24 && plan.rounds() == rounds, "{got} {}", plan.rounds());
        }
    }

    #[test]
    fn the_sign_needs_its_bits() {
        for levers in [SHARED, SHARED | HALF] {
            let w = world(Form::Three, (3, 3, 1), levers);
            let most = |without| {
                w.nonce(&w.honest(1, order(1, 0, true), without).0, 0).iter().map(|x| x.abs()).max().unwrap()
            };
            assert!(most(0) <= 55 && most(rule::SIGN) > 4000);
        }
    }

    /// The magnitudes of part a by place, from the words of the sources of its places and coins.
    fn ruled(p: &Profile, a: usize, own: &[Vec<u64>], coins: &[Vec<u64>]) -> Vec<i64> {
        let (k, groups) = (&tables(p.row, p.pulls(HALF))[a], own[0].len());
        let bit = |x: &Vec<u64>, i: usize| (x[i / 64] >> (i % 64) & 1) as usize;
        let index = |x: &[Vec<u64>], i| x.iter().rev().fold(0, |s, x| 2 * s + bit(x, i));
        let first = |x: &[Vec<u64>], i| x.iter().position(|x| bit(x, i) == 1).unwrap_or(x.len());
        let mut deep = vec![0; groups];
        let mut one = |at: usize| {
            let (g, i) = (at / 64, groups * (at % 64) + at / 64);
            let (cell, row) = (index(&own[..2 + a], i), first(&own[2 + a..19 + a], i));
            let coin = groups * deep[g] + g;
            deep[g] += (row == 17) as usize;
            match row {
                17 if deep[g] > 5 => 0,
                17 => k.deep[(first(&coins[3 + a..], coin) << (3 + a)) + index(&coins[..3 + a], coin)],
                _ if cell == 0 && index(&own[19 + a..], i) == 1 => k.halves[row],
                _ => k.own[(row << (2 + a)) + cell],
            }
        };
        (0..64 * groups).map(|at| one(at) as i64).collect()
    }

    /// All parties hold picked values for the sources, with about four deep places in a group.
    #[test]
    fn each_place_follows_its_own_sources_in_its_group() {
        for (n, levers) in [(3, ALL), (4, SHARED), (4, SHARED | HALF), (4, SHARED | ADDERS)] {
            let (w, half) = (world(Form::Three, (3, n, 1), levers), (levers & HALF != 0) as i64);
            let words = |name: [usize; 4], len: usize| -> Vec<u64> {
                let mut s = hash::oracle("frazil/test", &[&name.map(|x| x as u8)]);
                let mut next = || u64::from_le_bytes(core::array::from_fn(|_| s.byte()));
                let fair =
                    name[2] < 2 && (2 + name[1] + name[2]..19 + name[1] + 99 * name[2]).contains(&name[3]);
                (0..len)
                    .map(|_| next() & if fair { next() & (next() | next() & next()) } else { !0 })
                    .collect()
            };
            let met = |without| {
                let mut picked = Vec::new();
                let mut hook = |_: usize, l: &Layout, run: &mut Run| {
                    let all =
                        (0..w.p.slots * 6).map(|i| (i / 6, i / 3 % 2, i % 3)).filter(|_| run.done() == 0);
                    picked.truncate(picked.len() * (run.done() > 0) as usize);
                    for (s, a, side) in all.collect::<Vec<_>>() {
                        let wires = l.nonces[s].added[a].fair[side].iter().enumerate();
                        let mut put = |(k, x): (usize, &Wire)| {
                            let count = run.plan().count(*x);
                            let mut planes = words([s, a, side, k], count.div_ceil(64));
                            planes[(count - 1) / 64] &= !0 >> (63 - (count - 1) % 64);
                            let value = planes.clone();
                            planes.resize(planes.len() * w.p.small().m, 0);
                            *run.points_mut(*x) = Data::Words(planes);
                            value
                        };
                        picked.push(wires.map(&mut put).collect::<Vec<_>>());
                    }
                };
                let order = order(2 * w.p.slots, 0, false);
                let End(made) = w.run(1, order, (without, 0), &mut |_, _, _| {}, &mut hook).unwrap();
                let part = |(s, a): (usize, usize)| {
                    let [own, coins, sign] = [0, 1, 2].map(|side| &picked[6 * s + 3 * a + side]);
                    let both =
                        [s, s + w.p.slots].map(|y| w.nonce(&made, y)[1280 * a..][..PLACES[a]].to_vec());
                    let (x, m, groups) = (both.concat(), ruled(&w.p, a, own, coins), own[0].len());
                    let minus = |k: usize, i: usize| {
                        sign.iter().all(|s| (s[i / 64] >> (i % 64) & 1 == 1) == (x[k] < 0))
                    };
                    let signed = |k: usize| x[k] == 0 || minus(k, groups * (k % 64) + k / 64);
                    (0..x.len()).all(|k| x[k].abs() == (m[k] << half) + half && signed(k))
                };
                (0..2 * w.p.slots).filter(|i| part((i / 2, i % 2))).count()
            };
            assert_eq!((met(0), met(rule::GROUPS)), (2 * w.p.slots, 0));
        }
    }

    /// Holders outside a set know its bits, which are fair and differ from column to column.
    #[test]
    fn pieces_have_positions_of_their_own() {
        let (w, mut seen) = (world(Form::Two, (3, 4, 1), ALL), 0);
        let mut hook = |j: usize, l: &Layout, run: &mut Run| {
            let all: Vec<_> =
                l.nonces.iter().flat_map(|x| x.added.iter().flat_map(|x| x.pieces.clone())).collect();
            let known: Vec<_> = all.iter().map(|x| run.known_bits(*x)).filter(|x| !x.is_empty()).collect();
            let ones =
                |a: &[u64], b: &[u64]| (0..20).map(|i| (a[i] ^ b[i]).count_ones()).sum::<u32>().abs_diff(640);
            let apart =
                |i: usize| ones(known[i], &[0; 20]) < 90 && (0..i).all(|k| ones(known[i], known[k]) < 90);
            let own = (0..all.len()).all(|k| run.known_bits(all[k]).is_empty() == (k % 4 == j));
            seen += (run.done() == 1 && known.len() == 66 && own && (0..66).all(apart)) as usize;
        };
        assert!(w.run(1, order(2, 0, false), (0, 0), &mut |_, _, _| {}, &mut hook).is_ok() && seen == 4);
    }

    #[test]
    fn all_sources_differ_and_the_sign_is_its_own() {
        for (levers, short, count) in
            [(ADDERS, false, 160), (ADDERS, true, 114), (ALL, true, 123), (ALL, false, 176)]
        {
            let (w, order) = (world(Form::Three, (3, 4, 1), levers), order(1, 0, short));
            let l = Layout::new(&w.p, &w.keys[0].terms, &order, 0).unwrap().0;
            let all: Vec<_> =
                l.nonces[0].added.iter().flat_map(|x| [x.fair.concat(), x.pieces.clone()].concat()).collect();
            assert!(all.len() == count && (0..count).all(|i| !all[..i].contains(&all[i])), "{}", all.len());
            let mut hook = |_: usize, l: &Layout, run: &mut Run| {
                for (a, sign) in l.nonces[0].added.iter().map(|x| x.fair[2][0]).enumerate() {
                    let mut planes = vec![0; PLACES[a] / 64 * w.p.small().m];
                    planes[..PLACES[a] / 64].fill(!0);
                    (run.done() == 0).then(|| *run.points_mut(sign) = Data::Words(planes));
                }
            };
            let minus = |End(made)| w.nonce(&made, 0).iter().all(|x| *x <= 0);
            assert!(short || w.run(1, order, (0, 0), &mut |_, _, _| {}, &mut hook).is_ok_and(minus));
        }
    }

    #[test]
    fn an_odd_square_stops_the_run() {
        let (w, order) = (world(Form::Three, (3, 4, 1), ALL), order(2, 0, false));
        let square =
            Layout::new(&w.p, &w.keys[0].terms, &order, 0).unwrap().0.nonces[1].lifts[1][2].square.unwrap();
        let end = |by: u8| {
            let mut reached = 0;
            let mut lie = |plan: &Plan, round: usize, replies: &mut Vec<Vec<u8>>| {
                let at = plan.reply_at(plan.place_of_public(square), 1).start;
                replies.iter_mut().filter(|_| round == 1).for_each(|x| x[at] ^= by);
                reached = round;
            };
            let end = w.run(1, order, (0, seed_engine::rule::OPEN_ROWS), &mut lie, &mut |_, _, _| {});
            (end.err(), reached)
        };
        assert_eq!((end(1), end(2).0), ((Some(Abort::Test), 1), None));
    }

    /// For each holder and part, how often the opened number less the pieces that it knows gives the sign of a place.
    fn guessed(w: &World, without: u64) -> Vec<f64> {
        let (mut seen, n) = (vec![Vec::new(); 2 * w.p.n], w.p.n);
        let mut hook = |j: usize, l: &Layout, run: &mut Run| {
            for a in 0..2 * (run.done() == run.plan().ready(l.nonces[0].x)) as usize {
                let (x, bit) =
                    (&l.nonces[0].added[a], |x: &[u64], i: usize| (x[i / 64] >> (i % 64) & 1) as i64);
                let shown = |i| (0..5 + a).map(|c| bit(run.public_bits(x.shown[c]), i) << c).sum::<i64>();
                let known = |i, k: usize| bit(run.known_bits(x.pieces[k]), i) << (k / n);
                let all = |i| (0..(5 + a) * n).filter(|k| k % n != j).map(|k| known(i, k)).sum::<i64>();
                seen[2 * j + a] = (0..PLACES[a] * 12).map(|i| shown(i) - all(i)).collect();
            }
        };
        let order = order(12 * w.p.slots, 0, false);
        let End(made) = w.run(1, order, (without, 0), &mut |_, _, _| {}, &mut hook).unwrap();
        let x: Vec<_> = (0..12).map(|y| w.nonce(&made, w.p.slots * y)).collect();
        // A sum in the last or the first quarter comes with a positive value, if the piece is short.
        let rate = |i: usize| {
            let (a, count) = (i % 2, PLACES[i % 2]);
            let high =
                |k: usize| (seen[i][count * 12 / 64 * (k % 64) + k / 64] + (8 << a)) >> (4 + a) & 1 == 0;
            let right = (0..12 * count).filter(|&k| high(k) == (x[k / count][1280 * a + k % count] > 0));
            right.count() as f64 / (12 * count) as f64
        };
        (0..2 * n).map(rate).collect()
    }

    #[test]
    fn an_opened_sum_hides_the_sign_under_whole_pieces_only() {
        for n in [3, 4] {
            let w = world(Form::Three, (3, n, 1), ALL);
            let (whole, short) = (guessed(&w, 0), guessed(&w, rule::PIECES));
            assert!(whole.iter().all(|x| (x - 0.5).abs() < 0.016), "{whole:?}");
            assert!(short.iter().all(|x| (x - 0.58).abs() < 0.03), "{short:?}");
        }
    }

    #[test]
    fn false_replies_are_refused_beside_their_twins() {
        for n in [3, 4] {
            let (w, order) = (world(Form::Three, (3, n, 1), ALL), order(2, 0, false));
            let (l, plan) = Layout::new(&w.p, &w.keys[0].terms, &order, 0).unwrap();
            let (x, rows) = (&l.nonces[0], seed_engine::rule::OPEN_ROWS | seed_engine::rule::KEPT_ROWS);
            let named = [
                x.added[0].shown[0],
                x.added[1].shown[5],
                x.lifts[0][0].kept.unwrap(),
                x.lifts[1][1].kept.unwrap(),
            ];
            let named =
                named.map(|p| plan.place_of_public(p)).map(|p| (plan.round(p), plan.reply_at(p, 0).start));
            // The reply of round 40 starts with the counter of part 1, before a coin prefix of part 2.
            for (round, at) in named.into_iter().chain([(40, 0)]) {
                let mut lie = |_: &Plan, r: usize, replies: &mut Vec<Vec<u8>>| {
                    replies.iter_mut().for_each(|x| x[at * (r == round) as usize] ^= (r == round) as u8);
                };
                let mut end = |off| w.run(1, order, (0, off), &mut lie, &mut |_, _, _| {}).err();
                assert_eq!((end(0), end(rows)), (Some(Abort::Test), None), "{round}");
            }
        }
    }
}

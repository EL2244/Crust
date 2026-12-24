//! Key generation of Frazil under salts that repeat, and stores of the set-up that are read beside its record. A copy
//! starts from the stored keys of the set-up and the old bytes of its salt. The adversary is the coordinator, with its
//! record and the stores of the cheaters. Counts are those of linear algebra.
#[path = "../../../frazil/tests/common/mod.rs"]
mod common;
mod replay;

use attacks_frazil::{each, forges, inverse, outcome, solve};
use common::keys;
use frazil::key::{CAPS, Group};
use frazil::keygen::{Host, Keygen, Layout};
use frazil::profile::{Form, Profile};
use harness::Meter;
use harness::seed::{Seeds, fixed};
use mldsa::keccak::Stream;
use mldsa::{Poly, Q, Set::MlDsa65, ring};
use replay::{Cell, Messages, Roles, chain, pad, put, row, values};
use seed_engine::Set;
use seed_engine::hash::{self, Digest};
use seed_engine::keys::{Keys, Long, Terms};
use seed_engine::large::{self, P};
use seed_engine::name::Request;
use seed_engine::pieces::Pieces;
use seed_engine::program::{Plan, Public, Wire, members};
use seed_engine::rule::ROUND_VIEW;

/// The rounds in which e = s + r and t open.
const MOVED: usize = 3;
const LAST: usize = 15;

/// A key generation that passed, as the coordinator saw it. Step 0 gives the salts, step 1 Join and step r + 1 round r.
struct Record {
    p: Profile,
    keys: Vec<Keys>,
    kems: Vec<Vec<u8>>,
    run: u64,
    rules: u64,
    host: Host,
    group: Group,
    rid: Digest,
    sent: Vec<Messages>,
    replies: Vec<Messages>,
}

fn begin(p: &Profile, (keys, kems): (&Keys, &[Vec<u8>]), run: u64, rules: u64) -> (Keygen, Vec<u8>) {
    let (mut party, salt) = Keygen::new(p, keys, kems, &fixed("keygen", 100 * run + keys.me as u64)).unwrap();
    party.leave_out(rules, CAPS);
    (party, salt)
}

/// On a set-up with ML-KEM keys, with these rules of the engine left out.
fn record(cell: Cell, rules: u64) -> Record {
    let p = row(Form::Three, cell);
    let terms = Terms { n: p.n, f: p.f, holders: [0; 64], long: Long::Aes, slots: p.slots };
    let (keys, kems) = keys::set_up(&mut Meter::new(p.n), &terms, Seeds::Fixed("keys")).unwrap();
    let one = |run| {
        let mut host = Host::new(&p, &keys[0].terms, &keys[0].name).unwrap();
        let (mut all, first): (Vec<_>, Messages) =
            keys.iter().map(|k| begin(&p, (k, &kems), run, rules)).unzip();
        let (mut sent, mut replies) = (vec![first], Vec::new());
        while !all[0].waits_for_verdict() {
            replies.push(host.round(sent.last().unwrap()).unwrap());
            let next = (0..p.n).map(|j| all[j].step(&keys[j], &replies.last().unwrap()[j]).ok());
            sent.push(next.collect::<Option<_>>()?);
        }
        let verdicts = host.round(sent.last().unwrap()).unwrap();
        let passed =
            all.into_iter().enumerate().all(|(j, x)| x.finish(&keys[j], &verdicts[j], &[1; 32]).is_ok());
        passed.then_some((run, host, sent, replies))
    };
    let (run, host, sent, replies) = (0..8).find_map(one).unwrap();
    let (group, rid) = (host.group().unwrap(), Request::decode(&replies[0][0]).unwrap().name(&[]));
    Record { p, keys, kems, run, rules, host, group, rid, sent, replies }
}

/// Arithmetic modulo P or q.
#[derive(Clone, Copy)]
struct Field(u64, usize);

impl Field {
    fn mul(self, a: u64, b: u64) -> u64 {
        (a as u128 * b as u128 % self.0 as u128) as u64
    }

    fn sub(self, a: u64, b: u64) -> u64 {
        (a + self.0 - b) % self.0
    }

    fn inverse(self, a: u64) -> u64 {
        if self.0 == P { large::inverse(a) } else { inverse(a as u32) as u64 }
    }

    /// The weight of the node x among these nodes at a point.
    fn weight(self, nodes: &[u64], x: u64, at: u64) -> u64 {
        let factor = |&y: &u64| self.mul(self.sub(at, y), self.inverse(self.sub(x, y)));
        nodes.iter().filter(|&&y| y != x).map(factor).fold(1, |a, b| self.mul(a, b))
    }

    fn draw(self, s: &mut Stream, bytes: usize) -> Vec<u64> {
        let one = |_| if self.0 == P { large::draw(s) } else { hash::below_q(s) as u64 };
        (0..8 * bytes / self.1).map(one).collect()
    }
}

/// A process on one view: its messages, the digests that they read, and for a cheater its points of e and t.
struct Run {
    sent: Messages,
    views: Vec<Digest>,
    points: [Vec<Vec<u64>>; 2],
}

impl Record {
    fn layout(&self) -> (&Plan, &Layout) {
        self.host.layout()
    }

    fn public(&self, x: Public, count: usize, bits: usize) -> Vec<u64> {
        let (plan, at) = (self.layout().0, self.layout().0.place_of_public(x));
        values(&self.replies[plan.round(at) + 1][0][plan.reply_at(at, 0)], count, bits)
    }

    /// What pads read after the reply to round r.
    fn view(&self, g: &Digest, r: usize, reply: &[u8]) -> Digest {
        if self.rules & ROUND_VIEW == 0 { chain(g, r, reply) } else { self.rid }
    }

    /// Holder j on the recorded replies, with cubes eight times as large and with another rho, if these are asked for.
    fn again(&self, j: usize, cubes: bool, rho: Option<[u8; 32]>, cheats: bool) -> Run {
        let ((plan, l), keys) = (self.layout(), keys::again(&self.keys[j]));
        let (mut party, salt) = begin(&self.p, (&keys, &self.kems), self.run, self.rules);
        let mut out = Run { sent: vec![salt], views: vec![self.rid; 2], points: Default::default() };
        for step in 0..=LAST {
            let mut reply = self.replies[step][j].clone();
            for x in l.trits.iter().filter(|_| cubes && step == MOVED) {
                let v: Vec<_> =
                    self.public(x.2, plan.count(x.0), 49).iter().map(|&y| large::mul(y, 8)).collect();
                put(&mut reply, plan, (x.2, j), &v, 49);
            }
            if let Some(rho) = rho.filter(|_| step == LAST) {
                reply[plan.reply_at(plan.place_of_public(l.rho), j)].copy_from_slice(&rho);
            }
            let mut read = |l: &Layout, run: &mut seed_engine::run::Run| match step {
                MOVED => out.points[0] = l.moved.iter().map(|x| run.wide(x.0).to_vec()).collect(),
                LAST => out.points[1] = l.t.iter().map(|x| wide(run.residues(x.0))).collect(),
                _ => {}
            };
            let inside = cheats && step > 0;
            let next =
                if inside { party.step_with(&keys, &reply, &mut read) } else { party.step(&keys, &reply) };
            out.sent.push(next.unwrap());
            if step > 1 {
                out.views.push(self.view(&out.views[step - 1], step - 1, &reply));
            }
        }
        out
    }

    /// The change of piece k of e (part 0) or t (part 1) from the true view to the false one, as in replay::factors.
    fn change(&self, (part, k): (usize, usize), roles: Roles, [old, new]: [&[Run]; 2]) -> Vec<u64> {
        let ((plan, l), f) = (self.layout(), [Field(P, 49), Field(Q as u64, 23)][part]);
        let (piece, round): ((Wire, Public), _) = [(l.moved[k], MOVED), (l.t[k], LAST)][part];
        let (at, count, panel) =
            (plan.place_of_public(piece.1), plan.count(piece.0), self.p.arc(k, self.p.f + 1));
        let (who, nodes) =
            (members(roles.both()), |s: Set| members(s).iter().map(|&j| j as u64 + 1).collect::<Vec<_>>());
        let of = |runs: &[Run], j: usize| {
            let run = &runs[who.iter().position(|&x| x == j).unwrap()];
            if roles.cheaters >> j & 1 == 1 {
                return run.points[part][k].clone();
            }
            let mut out = values(&run.sent[round + 1][plan.sent_at(at, j)], count, f.1);
            for c in members(roles.cheaters & panel) {
                let pad = pad(plan, (at, &run.views[round]), (&self.keys[c], j), |s, len| f.draw(s, len));
                out.iter_mut()
                    .zip(pad)
                    .for_each(|(x, y)| *x = f.sub(*x, if j < c { y } else { f.sub(0, y) }));
            }
            out
        };
        let gap = |j| of(new, j).into_iter().zip(of(old, j)).map(|(a, b)| f.sub(a, b)).collect::<Vec<_>>();
        let (hit, around) = (members(roles.hit & panel), [vec![0], nodes(roles.cheaters)].concat());
        let factor = |x: u64| {
            let term = |&j: &usize| {
                f.mul(f.weight(&nodes(panel), j as u64 + 1, 0), f.weight(&around, x, j as u64 + 1))
            };
            hit.iter().map(term).fold(0, |s, y| (s + y) % f.0)
        };
        let mut sum = vec![0; count];
        hit.iter().for_each(|&j| sum.iter_mut().zip(gap(j)).for_each(|(s, y)| *s = (*s + y) % f.0));
        for c in members(roles.cheaters) {
            let alone = || f.sub(0, f.weight(&around[1..], c as u64 + 1, 0));
            let by = if hit.is_empty() { alone() } else { factor(c as u64 + 1) };
            sum.iter_mut().zip(gap(c)).for_each(|(s, y)| *s = f.sub(*s, f.mul(by, y)));
        }
        let over = if hit.is_empty() { 1 } else { f.inverse(factor(0)) };
        sum.iter().map(|&s| f.mul(s, over)).collect()
    }

    /// The least count of false views in a range after which these pieces give the key, with no coefficient guessed.
    /// The first view takes false cubes if asked, and each takes a false rho. Each is one resumption of each copy.
    fn least(
        &self,
        roles: Roles,
        pieces: &[usize],
        cubes: bool,
        (from, most): (usize, usize),
    ) -> Option<usize> {
        let ((plan, l), n, who) = (self.layout(), self.p.n, members(roles.both()));
        let cheats = |j: usize| roles.cheaters >> j & 1 == 1;
        // The true view: cheaters run again, and the messages of honest holders are on record.
        let mut views = vec![self.rid; 2];
        for r in 1..LAST {
            views.push(self.view(&views[r], r, &self.replies[r + 1][0]));
        }
        let recorded = |j: usize| {
            let sent = self.sent.iter().map(|x| x[j].clone()).collect();
            Run { sent, views: views.clone(), points: Default::default() }
        };
        let old: Vec<_> = who
            .iter()
            .map(|&j| if cheats(j) { self.again(j, false, None, true) } else { recorded(j) })
            .collect();
        let shown: Vec<u64> = l.trits.iter().flat_map(|x| self.public(x.2, plan.count(x.0), 49)).collect();
        let (a, t) = (rows_of(self.group.pk()[..32].try_into().unwrap()), self.group.t().as_flattened());
        let (mut m, mut b) = (Vec::new(), Vec::new());
        for count in 1..=most {
            let (rho, first) = (fixed::<32>("rho", count as u64), cubes && count == 1);
            let new: Vec<_> = who.iter().map(|&j| self.again(j, first, Some(rho), cheats(j))).collect();
            let other = rows_of(&rho);
            for &k in pieces {
                let moved = if first { self.change((0, k), roles, [&old, &new]) } else { Vec::new() };
                for (c, gap) in (2816 * k / n..).zip(moved) {
                    let (x, y) = (changes(shown[c]), changes(shown[2816 + c]));
                    let fits = |i: &usize| large::add(large::mul(3, x[i / 3].1), y[i % 3].1) == gap;
                    if let Some(i) = (0..9).find(fits) {
                        let s = ring::reduce_signed(3 * x[i / 3].0 + y[i % 3].0);
                        m.push(if c < 1280 {
                            (0..1280).map(|at| (at == c) as u32).collect()
                        } else {
                            a(c - 1280)
                        });
                        b.push(if c < 1280 { s } else { ring::sub(t[c - 1280], s) });
                    }
                }
                for (i, gap) in (1536 * k / n..).zip(self.change((1, k), roles, [&old, &new])) {
                    m.push(other(i).into_iter().zip(a(i)).map(|(x, y)| ring::sub(x, y)).collect());
                    b.push(gap as u32);
                }
            }
            let cut = m.len().min(1536);
            let found = || solve(m[..cut].to_vec(), b[..cut].to_vec());
            if count >= from
                && cut >= 1280
                && found().is_some_and(|s| forges(self.group.pk(), self.group.t(), &s))
            {
                return Some(count);
            }
        }
        None
    }
}

fn wide(x: &[u32]) -> Vec<u64> {
    x.iter().map(|&v| v as u64).collect()
}

/// Row i of A as a matrix over the integers modulo q.
fn rows_of(rho: &[u8; 32]) -> impl Fn(usize) -> Vec<u32> + use<> {
    let a = mldsa::sample::expand_a(MlDsa65, rho);
    let column = |l: usize| {
        let (mut e, mut t) = ([[0; 256]; 5], [[0; 256]; 6]);
        e[l][0] = 1;
        a.times(&e, &mut t);
        t
    };
    let all: [[Poly; 6]; 5] = core::array::from_fn(column);
    move |i| {
        let entry = |v: &Poly, x, r| if x <= r { v[r - x] } else { ring::sub(0, v[256 + r - x]) };
        (0..1280).map(|c| entry(&all[c / 256][i / 256], c % 256, i % 256)).collect()
    }
}

/// For each of the three values that a trit may have, this value and its change if the cube is eight times as large.
/// The exponent for the root and the divisor are those of specs/frazil.md, and 31 is no cube modulo P.
fn changes(cube: u64) -> Vec<(i64, u64)> {
    let (third, w, scale) =
        (112_470_112_651_307, large::power(31, (P - 1) / 3), large::inverse(142_677_775_827_555));
    let (c, moved) = (large::power(cube, third), large::power(large::mul(cube, 8), third));
    let one = |root: u64| {
        let trit = |by| {
            let u = large::mul(large::mul(c, root), large::inverse(by));
            large::mul(large::sub(u, large::mul(u, u)), scale)
        };
        ((large::add(trit(c), 1)) as i64 - 1, large::sub(trit(moved), trit(c)))
    };
    [1, w, large::mul(w, w)].map(one).to_vec()
}

fn after(count: Option<usize>, most: usize) -> String {
    count.map_or(format!("no key from {most}"), |x| format!("the key from {x}"))
}

/// The panel of piece k opens again. Its last member is copied, and the others cheat. In the controls the cheaters act
/// alone, or the first member is good and a cheater outside the panel takes its place.
fn panel(&(cell, k): &(Cell, usize)) -> String {
    let (x, bare) = (record(cell, 0), record(cell, ROUND_VIEW));
    let (p, most) = (x.p, (5 * x.p.n).div_ceil(6));
    let (hit, cheaters) = (p.arc(k + p.f, 1), p.arc(k, p.f));
    let (filled, beside) = (Roles { cheaters, hit }, Roles { cheaters: p.arc(k + 1, p.f + 1) & !hit, hit });
    let ends = [
        x.least(filled, &[k], true, (1, most)),
        x.least(filled, &[k], false, (1, most)),
        x.least(Roles { cheaters, hit: 0 }, &[k], true, (most, most)),
        x.least(beside, &[k], true, (most, most)),
        bare.least(beside, &[k], true, (1, most)),
    ];
    let [both, rho, alone, good, twin] = ends.map(|end| after(end, most));
    format!(
        "{} of {}, f = {}, panel {:?}, false views. A copy and f cheaters: {both}, and on a false rho alone {rho}. \
         Controls: no copy, {alone}; a good member, {good}. Twin of the last, on pads that read no view: {twin}",
        p.t,
        p.n,
        p.f,
        members(filled.both())
    )
}

#[test]
fn a_copy_and_the_cheaters_open_pieces_of_the_key_again() {
    outcome("keys-panels", &each(&[((3, 3, 1), 0), ((3, 3, 1), 2), ((3, 4, 1), 1), ((3, 4, 1), 3)], panel));
}

#[test]
#[ignore = "over a minute on four cores"]
fn the_same_among_5_to_13() {
    let all =
        [((5, 5, 2), 0), ((5, 5, 2), 3), ((5, 7, 2), 2), ((5, 7, 2), 5), ((9, 9, 4), 4), ((7, 10, 3), 6)];
    outcome(
        "keys-panels-more",
        &each(&[&all[..], &[((9, 13, 4), 1), ((9, 13, 4), 6), ((13, 13, 6), 0)]].concat(), panel),
    );
}

#[test]
fn copies_of_all_holders_give_the_key_at_once() {
    let play = |&cell: &Cell| {
        let x = record(cell, 0);
        let (p, all) = (x.p, (0..x.p.n).collect::<Vec<_>>());
        let end = |cubes| after(x.least(Roles { cheaters: 0, hit: p.all() }, &all, cubes, (1, 1)), 1);
        let (both, rho) = (end(true), end(false));
        format!(
            "{} of {}, f = {}, false views. All copied, no cheater: {both}, and on a false rho alone {rho}",
            p.t, p.n, p.f
        )
    };
    outcome("keys-all-copied", &each(&[(3, 3, 1), (3, 4, 1), (5, 7, 2)], play));
}

/// s = e - r, where the seeds in these stores give the pieces of r.
fn stores(x: &Record, read: Set) -> bool {
    let (plan, l) = x.layout();
    let e: Vec<u64> = l.moved.iter().flat_map(|y| x.public(y.1, plan.count(y.0), 49)).collect();
    let (mut seen, mut sum) = (Vec::new(), vec![0i64; 1280]);
    for j in members(read) {
        let mut pieces = Pieces::new(&x.keys[j], &hash::digest("frazil/move", &[&x.rid]));
        for (k, set) in pieces.sets().to_vec().into_iter().enumerate() {
            if !seen.contains(&set) {
                // A piece takes the low 26 bits of four bytes, so 320 blocks hold those of s_1.
                let mut words = vec![0u64; 640];
                pieces.read(k, &[(0, 320)], &mut words);
                (0..1280).for_each(|i| sum[i] += (words[i / 2] >> (32 * (i % 2)) & 0x3ff_ffff) as i64);
                seen.push(set);
            }
        }
    }
    let centred = |v: u64| if v >= P - 4 { v as i64 - P as i64 } else { v as i64 };
    let s: Vec<u32> = (0..1280).map(|i| ring::reduce_signed(centred(e[i]) - sum[i])).collect();
    forges(x.group.pk(), x.group.t(), &s)
}

#[test]
fn stores_of_the_set_up_give_a_recorded_key() {
    let play = |&cell: &Cell| {
        let x = record(cell, 0);
        let (n, f) = (x.p.n, x.p.f);
        let count = |size: usize| {
            let sets = (0..1 << n).filter(|s: &Set| s.count_ones() as usize == size);
            format!("{} of {} sets of {size}", sets.clone().filter(|&s| stores(&x, s)).count(), sets.count())
        };
        format!(
            "{} of {n}, f = {f}, stores of the set-up: the key from {}, and from {}",
            x.p.t,
            count(f + 1),
            count(f)
        )
    };
    outcome("keys-stores", &each(&[(3, 3, 1), (3, 4, 1), (5, 5, 2), (5, 7, 2), (7, 10, 3), (9, 9, 4)], play));
}

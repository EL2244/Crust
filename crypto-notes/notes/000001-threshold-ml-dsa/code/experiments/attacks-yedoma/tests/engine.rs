//! Small programs on the engine: Open on two views, factors that read a reply beside the first coin, and a name that
//! does not read the last digest of a carried wire.
mod bits;
#[path = "../../../seed-engine/tests/common/mod.rs"]
mod engine;
use attacks_yedoma::report;
use bits::Bits;
use engine::programs::Products;
use engine::{End, KID, Moves, Play, Turn, ask, batch, bit, generated, go, parties, sealed, terms};
use harness::Meter;
use harness::seed::Seeds;
use mldsa::{Q, ring};
use seed_engine::hash::{self, Digest};
use seed_engine::k::K;
use seed_engine::keys::Keys;
use seed_engine::lab::Data;
use seed_engine::name::{Request, Salt};
use seed_engine::program::{Factors, Family, Form, Place, Plan, Program, Public, Ring, Tie, Wire, members};
use seed_engine::run::Run;
use seed_engine::{Abort, Set, fq, rule, wire};
use std::sync::OnceLock;

const SEEDS: Seeds = Seeds::Fixed("plays");

fn set_up(n: usize, f: usize) -> Vec<Keys> {
    generated(&mut Meter::new(n), &terms(n, f), SEEDS)
}

/// Five holders keep products x y, and the panel 2, 3, 4 sends Open. The processes of this set run again, each time
/// with another false reply to the first level. X opens under the old mask, which two views cancel. It gives the left
/// factors that are read rightly, or None if the equations do not fix them. Under seals all holders are guards.
fn open_again(lanes: usize, resumptions: usize, again: Set, seals: bool) -> Option<usize> {
    let keys =
        if seals { sealed::set_up(&mut Meter::new(5), &terms(5, 2), SEEDS).unwrap() } else { set_up(5, 2) };
    let mut p = Products::new(&keys[0].terms, parties(2, 5, 5), lanes, 1).unwrap();
    let plain = p.plan.clone();
    if seals {
        p.plan = plain.clone().guarded(31, false);
    }
    let (plan, mut log) = (&p.plan, Vec::new());
    let mut lie = |turn: Turn| log.push((turn.sent.to_vec(), turn.replies.to_vec()));
    let moves = Moves { rules: 0, enter: &|_, _| {}, alter: None, lie: &mut lie };
    let end = batch(&mut Meter::new(5), &keys, &p, SEEDS, 0, moves);
    let (levels, _, last) = plan.levels(Ring::K);
    let ((mask, open), first) = (last.unwrap(), plan.round(levels[0]));
    let told = |view: usize, r: usize, j: usize| {
        let mut reply: Vec<u8> = log[r].1[j].clone();
        reply[0] ^= if r == first { view as u8 } else { 0 };
        reply
    };
    let sent = |view, j: usize| {
        let salt = ask(&mut Meter::new(5), &keys, plan, SEEDS, 0).unwrap().0.remove(j);
        let mut both = Run::start(&keys[j], salt, &end.request, b"", plan.clone()).unwrap();
        for r in 0..plan.round(open) {
            both.0.take(&keys[j], &told(view, r, j)).unwrap();
            both.1 = both.0.send(&keys[j]).unwrap();
        }
        both.1
    };
    let opened = |view| {
        let r = plan.round(open);
        let all: Vec<_> =
            (0..5).map(|j| if again >> j & 1 == 1 { sent(view, j) } else { log[r].0[j].clone() }).collect();
        let digest = |view| {
            (1..r)
                .fold(end.request.name(b""), |g, i| hash::close(hash::chain(i, &g).with(&told(view, i, 0))).0)
        };
        let part = |j: usize| {
            let mut message = all[j].clone();
            // Each guard ends its message with its tags toward the other members of the panel.
            let from_end = |l: usize| 32 * (j..5).filter(|&v| v != l).count();
            let tag = |l: usize| all[l][all[l].len() - from_end(l)..][..32].to_vec();
            if seals {
                let tags: Vec<u8> = (0..5).filter(|&l| l != j).flat_map(tag).collect();
                seed_engine::sealed::open(31, r, &digest(view), j, &tags, &mut message);
            }
            K::decode(&message[plan.sent_at(open, j)])
        };
        (2..5).fold(K::ZERO, |sum, j| sum.plus(&part(j)))
    };
    // The factors of x and of the mask in X are public. A process with the terms, number and name of holder 4 and with
    // zeros for all keys shows them.
    let mut blank = set_up(5, 2)[4].encode().to_vec();
    blank[..132].copy_from_slice(&keys[4].encode()[..132]);
    blank[132..].fill(0);
    let blank = Keys::forged(&blank);
    let factor = |view, lane: usize| {
        let salt = Salt::draw(&blank, &KID, &[1; 64]);
        let mut run =
            Run::start_without(&blank, salt, &end.request, b"", plain.clone(), rule::OWN_SALT).unwrap().0;
        let join = run.kept().to_vec();
        run.take(&blank, &join).unwrap();
        let mut words = vec![0; run.bits(p.x).len()];
        words[lane / 64] |= ((lane < lanes) as u64) << (lane % 64);
        *run.points_mut(p.x) = Data::Words(words);
        *run.points_mut(mask) = Data::K(vec![if lane < lanes { K::ZERO } else { K::ONE }]);
        for r in 1..plan.round(open) {
            run.send(&blank).unwrap();
            run.take(&blank, &told(view, r, 4)).unwrap();
        }
        run.prepare_only().unwrap();
        run.handed_mut(open).k()[0]
    };
    let view = |v| (opened(v), factor(v, lanes), (0..lanes).map(|a| factor(v, a)).collect::<Vec<_>>());
    let (old, mut bits) = (view(0), Bits::new(lanes));
    for new in (1..=resumptions).map(view) {
        let cross = |a: &K, b: &K| a.times(&new.1).plus(&b.times(&old.1));
        let row: Vec<K> = old.2.iter().zip(&new.2).map(|(a, b)| cross(a, b)).collect();
        bits.add_wide(&row, &cross(&old.0, &new.0));
    }
    let truth = end.bits(5, p.x, 7);
    bits.solved().map(|x| (0..lanes).filter(|&a| x[a] as u32 == bit(&truth, a)).count())
}

#[test]
fn two_views_of_open_share_one_mask() {
    for (lanes, resumptions) in [(250, 1), (500, 2)] {
        let what = format!("Open among five, resumptions {resumptions}: left factors read of {lanes}");
        let got = |again, seals| open_again(lanes, resumptions, again, seals);
        report(&format!("{what}, cheaters and copies fill the panel"), got(0b11100, false), Some(lanes));
        report(&format!("control, {what}, a good party on the panel"), got(0b11000, false), None);
        report(
            &format!("control, {what}, sealed, one good guard apart from the panel"),
            got(0b11110, true),
            None,
        );
        report(&format!("{what}, sealed, no good guard"), got(0b11111, true), Some(lanes));
    }
    report(
        "control, Open among five, one resumption: left factors read of 260",
        open_again(260, 1, 0b11100, false),
        None,
    );
}

const LANES: usize = 40;

/// A sum place opens a drawn wire x as D in round 2, and the ties D times 1 = x make it exact.
struct Exact {
    plan: Plan,
    ones: Wire,
    x: Wire,
    sum: (Place, Public),
    tie: Tie,
    factors: Factors,
}

impl Play for Exact {
    fn plan(&self) -> &Plan {
        &self.plan
    }

    fn before(&self, me: usize, run: &mut Run) -> Result<(), Abort> {
        if run.done() == 0 && me == 0 {
            run.enter_bits(self.ones, vec![(1 << LANES) - 1]);
        }
        if run.done() == 1 {
            let weight = fq::lagrange(self.plan.parties().preparers, me);
            run.hand_residues(
                self.sum.0,
                run.residues(self.x).iter().map(|&x| ring::mul(weight, x)).collect(),
            );
        }
        if Some(run.done()) == self.plan.weights_ready() {
            let told = run.public_residues(self.sum.1);
            let times = |w: &Vec<u32>| w.iter().zip(told).map(|(&a, &b)| ring::mul(a, b)).collect();
            run.give_factors(self.factors, run.weights(self.tie).iter().map(times).collect());
        }
        Ok(())
    }
}

/// The weights of the first vector of ties, from the reply to the first coin.
fn weights(rid: &Digest, coin: &[u8]) -> Vec<Vec<u32>> {
    let (key, mut page) = (hash::digest("seed-engine/coin", &[rid, &[1], coin]), [0; 2 * 1088]);
    for (p, part) in page.chunks_mut(1088).enumerate() {
        hash::oracle("seed-engine/long", &[&key, &(p as u128).to_le_bytes()]).squeeze(part);
    }
    let all = page.as_chunks::<3>().0.iter().map(|b| u32::from_le_bytes([b[0], b[1], b[2] & 127, 0]));
    all.filter(|&x| x < Q).take(9 * LANES).collect::<Vec<_>>().chunks(LANES).map(<[u32]>::to_vec).collect()
}

/// A vector with ones from lane 9 on whose nine sums are zero.
fn kernel(mut w: Vec<Vec<u32>>) -> Vec<u32> {
    for c in 0..9 {
        let inverse = fq::inverse(w[c][c]);
        let first: Vec<u32> = w[c].iter().map(|&x| ring::mul(x, inverse)).collect();
        for row in &mut w {
            let k = row[c];
            row.iter_mut().zip(&first).for_each(|(a, &b)| *a = ring::sub(*a, ring::mul(k, b)));
        }
        w[c] = first;
    }
    w.iter().map(|row| row[9..].iter().fold(0, |s, &x| ring::sub(s, x))).chain([1; LANES - 9]).collect()
}

/// The program states this round for its factors. The coordinator alone adds to D a vector in the kernel of the weights,
/// if the coin opens in the round of D, and else of a guess. It gives the passes, and the false ties if all pass.
fn fitted(n: usize, f: usize, stated: usize, lies: bool) -> (usize, usize) {
    let (keys, all) = (set_up(n, f), (1 << n) - 1);
    let mut p = Program::new(&keys[0].terms, parties(f, n, n));
    let (ones, x) = (p.input(0, Ring::Bit, LANES, 1), p.source(Family::All, Ring::Residue, LANES));
    let (sum, tie, factors) = (p.sum(all, LANES, 2), p.tie(x), p.factors(LANES, stated));
    p.numbers(0, &[(ones, 1)], factors);
    p.output(x);
    let play = Exact { plan: p.finish().unwrap(), ones, x, sum, tie, factors };
    let (plan, (salts, request)) =
        (&play.plan, ask(&mut Meter::new(n), &keys, &play.plan, SEEDS, 0).unwrap());
    let (rid, coin) = (request.name(b""), plan.coins()[0]);
    let mut lie = |turn: Turn| {
        if turn.step == 2 && lies {
            let seen =
                if plan.round(coin) == 2 { &turn.replies[1][plan.reply_at(coin, 1)] } else { &[0; 32][..] };
            let told = wire::take_residues(&turn.replies[1][plan.reply_at(sum.0, 1)], LANES).unwrap();
            let moved: Vec<u32> =
                told.iter().zip(kernel(weights(&rid, seen))).map(|(&a, b)| ring::add(a, b)).collect();
            let mut bytes = Vec::new();
            wire::put_values(&mut bytes, &moved, 23);
            (0..n).for_each(|v| turn.replies[v][plan.reply_at(sum.0, v)].copy_from_slice(&bytes));
        }
    };
    let moves = Moves { rules: 0, enter: &|_, _| {}, alter: None, lie: &mut lie };
    let end = go(&mut Meter::new(n), &keys, &play, salts, request, moves);
    let passes = end.passed(&members(all));
    let wrong =
        || end.residues(x, all).iter().zip(end.run(1).public_residues(sum.1)).filter(|x| x.0 != x.1).count();
    (passes, if passes == n { wrong() } else { 0 })
}

#[test]
fn the_weights_wait_for_what_factors_read() {
    for (n, f) in [(3, 1), (5, 2), (7, 3)] {
        let what = format!("{n} holders, the coordinator alone: passes and false ties of 40");
        report(&format!("{what}, the program states the round of D"), fitted(n, f, 2, true), (0, 0));
        report(&format!("{what}, the program states no round"), fitted(n, f, 0, true), (n, LANES));
        report(&format!("{what}, no lie"), fitted(n, f, 2, false), (n, 0));
    }
}

/// A program whose callers give these values.
struct Given<'a>(Plan, &'a (dyn Fn(usize, &mut Run) + Sync));

impl Play for Given<'_> {
    fn plan(&self) -> &Plan {
        &self.0
    }

    fn before(&self, me: usize, run: &mut Run) -> Result<(), Abort> {
        if run.done() == 0 {
            self.1(me, run);
        }
        Ok(())
    }
}

/// Cheater 0 enters x, y and z, and a second batch holds its claims x y + z = 0 on 512 lanes. After Join of the first
/// batch the coordinator asks for the next salts and names the second batch, which has no masked reply before its
/// weights. (Yedoma refuses this order.) The cheater fits its errors to these two weights. It gives the false claims
/// and the honest passes.
fn carried(n: usize, f: usize, by_digest: bool, cheats: bool) -> (u32, usize) {
    let (keys, all) = (set_up(n, f), (1 << n) - 1);
    let [mut one, mut two] = [0; 2].map(|_| Program::new(&keys[0].terms, parties(f, n, n)));
    let made = [0; 3].map(|_| one.input(0, Ring::Bit, 512, 1));
    let a = one.source(Family::All, Ring::Bit, 8);
    one.keep(Form::product(a, a, None), all, 0);
    made.iter().for_each(|&w| one.output(w));
    let held = [0; 3].map(|_| two.given(Ring::Bit, 512, 0, 1));
    two.claim(Form::product(held[0], held[1], Some(held[2])));
    let (one, two) = (one.finish().unwrap(), two.finish().unwrap());
    let (salts, request) = ask(&mut Meter::new(n), &keys, &one, SEEDS, 1).unwrap();
    let (rid, values, mut next) = (request.name(b""), OnceLock::new(), None);
    let mut ahead = |turn: Turn| {
        if turn.step == 0 {
            let (salts, request) = ask(&mut Meter::new(n), &keys, &two, SEEDS, 2).unwrap();
            let request = Request { body: rid.to_vec(), ..request };
            let mut coins = hash::close(hash::chain(1, &request.name(b""))).1;
            let weights = [K::draw(&mut coins), K::draw(&mut coins)];
            let z = weights.iter().rev().flat_map(|w| w.0).map(|e| 0x0230 ^ (e * cheats as u64)).collect();
            values.set([vec![0x1234; 8], vec![0x0ff0; 8], z]).unwrap();
            next = Some((salts, request));
        }
    };
    let run = |play: Given, salts, request, lie: &mut dyn FnMut(Turn)| -> End {
        go(
            &mut Meter::new(n),
            &keys,
            &play,
            salts,
            request,
            Moves { rules: 0, enter: &|_, _| {}, alter: None, lie },
        )
    };
    let enter = |me, run: &mut Run, wires: [Wire; 3]| {
        (0..3).filter(|_| me == 0).for_each(|i| run.enter_bits(wires[i], values.get().unwrap()[i].clone()));
    };
    let end = run(Given(one, &|me, run| enter(me, run, made)), salts, request, &mut ahead);
    let points: Vec<_> = (0..n).map(|j| made.map(|w| end.run(j).bits(w).to_vec())).collect();
    let give = |me: usize, run: &mut Run| {
        (0..3).for_each(|i| run.give_bits(held[i], points[me][i].clone()));
        enter(me, run, held);
    };
    let (salts, mut request) = next.unwrap();
    if by_digest {
        request.body = end.ends[1].unwrap().to_vec();
    }
    let [x, y, z] = made.map(|w| end.bits(n, w, all));
    let wrong = (0..8).map(|i| (x[i] & y[i] ^ z[i]).count_ones()).sum();
    (wrong, run(Given(two, &give), salts, request, &mut |_| {}).passed(&members(all - 1)))
}

#[test]
fn a_name_reads_the_last_digest_of_a_carried_wire() {
    for (n, f, wrong) in [(3, 1, 252), (5, 2, 273), (7, 3, 263)] {
        let what = format!("{n} holders, one cheater: false claims of 512 and honest passes");
        report(
            &format!("{what}, the body names the first batch by its name"),
            carried(n, f, false, true),
            (wrong, n - 1),
        );
        report(&format!("control, {what}, by its last digest"), carried(n, f, true, true), (wrong, 0));
        report(
            &format!("{what}, by its last digest and with no lie"),
            carried(n, f, true, false),
            (0, n - 1),
        );
    }
}

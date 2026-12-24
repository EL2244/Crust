//! Copies and repeats after the pass. A copy is a new process on the stored forms, with the old bytes for its salt and
//! the recorded messages. Each play on a rule runs with this rule left out and with all rules.
mod common;
mod copies;

use common::play::Play;
use common::{World, keys};
use frazil::coordinator::{entry, xor};
use frazil::items::Order;
use frazil::key::{Group, Share};
use frazil::profile::{Form, Profile};
use frazil::sealed::{self, Guards};
use frazil::{Abort, Announcement, Party, commit, rule, view};
use harness::seed::fixed;
use mldsa::Set::MlDsa65;
use mldsa::{Poly, Q, ring};
use seed_engine::large::Six;
use seed_engine::program::members;
use seed_engine::{Set, fq, wire};

type Challenge = [i64; 256];
/// A difference of challenges, with the difference of the points of one holder.
type Gap = (Challenge, Vec<u32>);
type Cell = (usize, usize, usize);

/// Runs a play in both forms on each cell, side by side, and at f = 1 also with late approval.
fn each(cells: &[Cell], play: impl Fn(Profile) + Sync) {
    let row = |form, &(t, n, f): &Cell| Profile::row(form, t, n, f).unwrap();
    let all = cells.iter().flat_map(|cell| [row(Form::Three, cell), row(Form::Two, cell)]);
    std::thread::scope(|s| {
        all.clone().chain(all.filter(|p| p.f == 1).map(|p| p.with_late_approval(true))).for_each(|p| {
            drop(s.spawn({
                let play = &play;
                move || play(p)
            }))
        })
    });
}

/// Solves the first independent rows of m x = b modulo q.
fn solve(mut m: Vec<Vec<u32>>, mut b: Vec<u32>) -> Option<Vec<u32>> {
    let (n, rows, q) = (m.first()?.len(), m.len(), Q as u64);
    for col in 0..n {
        let p = (col..rows).find(|&r| m[r][col] != 0)?;
        m.swap(col, p);
        b.swap(col, p);
        let (inverse, last) = (fq::inverse(m[col][col]), (col..n).rfind(|&c| m[col][c] != 0).unwrap() + 1);
        m[col][col..last].iter_mut().for_each(|x| *x = ring::mul(*x, inverse));
        b[col] = ring::mul(b[col], inverse);
        let (top, rest) = m.split_at_mut(col + 1);
        for (k, row) in rest.iter_mut().enumerate().filter(|x| x.1[col] != 0) {
            let g = q - row[col] as u64;
            (col..last).for_each(|c| row[c] = ring::reduce(row[c] as u64 + g * top[col][c] as u64));
            b[col + 1 + k] = ring::reduce(b[col + 1 + k] as u64 + g * b[col] as u64);
        }
    }
    let mut x = vec![0; n];
    for r in (0..n).rev() {
        x[r] = (r + 1..n).fold(b[r], |s, c| ring::sub(s, ring::mul(m[r][c], x[c])));
    }
    Some(x)
}

/// Whether this s_1 signs a new message under the stock verifiers.
fn forges(g: &Group, s: &[u32]) -> bool {
    let (s1, mut t, mut s2) = (s.as_chunks::<256>().0, [[0; 256]; 6], *g.t());
    g.matrix().times(s1, &mut t);
    (0..6).for_each(|i| ring::sub_assign(&mut s2[i], &t[i]));
    if s1.iter().chain(&s2).flatten().any(|&x| ring::centre(x).abs() > 4) {
        return false;
    }
    let (rho, key, tr) = (g.pk()[..32].try_into().unwrap(), [1; 32], *g.tr());
    let mut parts =
        mldsa::encode::SecretParts { rho, key, tr, s1: [[0; 256]; 7], s2: [[0; 256]; 8], t0: [[0; 256]; 8] };
    parts.s1[..5].copy_from_slice(s1);
    parts.s2[..6].copy_from_slice(&s2);
    (0..6).for_each(|i| parts.t0[i] = ring::lifted(&mldsa::round::power2rounds(&g.t()[i]).1));
    let (mut sk, mut sig) = (vec![0; MlDsa65.sk_len()], vec![0; MlDsa65.sig_len()]);
    mldsa::encode::sk_encode(MlDsa65, &parts, &mut sk);
    mldsa::sign(MlDsa65, &sk, b"", b"never approved", &[0; 32], &mut sig)
        && harness::stock::verifies(g.pk(), b"", b"never approved", &sig)
}

/// A generated key under these guards, with rules left out at all parties.
fn world(p: Profile, guards: Guards, rules: u64) -> World {
    let mut w = copies::generated(&p.with_guards(guards));
    w.parties.iter_mut().for_each(|x| x.leave_out((rules, 0)));
    w.coordinator.leave_out(rules);
    World { rules, ..w }
}

/// What the coordinator records of a batch.
struct Record {
    number: u64,
    request: Vec<u8>,
    replies: Vec<Vec<Vec<u8>>>,
    commits: Vec<Vec<u8>>,
    shown: Vec<u8>,
}

fn batch(w: &mut World, attempts: usize) -> Record {
    let kits = attempts * (w.p.form == Form::Three) as usize;
    let order = Order { attempts, kits, coins: 2 * attempts, short: true, turn: 0 };
    w.batches += 1;
    let (seeds, number, asks, mut all) = (w.seeds, w.batches, w.coordinator.ask(), Vec::new());
    let salt = |(j, x): (usize, &mut Party)| x.salt(&seeds.get("salt", j, number), &asks[j]).unwrap();
    let salts: Vec<_> = w.parties.iter_mut().enumerate().map(salt).collect();
    let request = w.coordinator.request(&order, &salts).unwrap();
    let mut sent: Vec<_> = w.parties.iter_mut().map(|x| x.join(&request).unwrap()).collect();
    loop {
        let (replies, last) = w.coordinator.batch(&sent).unwrap();
        let next = |(j, x): (usize, &mut Party)| {
            if last { x.verdict(&seeds.get("noise", j, number), &replies[j]) } else { x.step(&replies[j]) }
        };
        sent = w.parties.iter_mut().enumerate().map(|x| next(x).unwrap()).collect();
        all.push(replies);
        if last {
            let shown = w.coordinator.committed(&sent).unwrap();
            w.parties.iter_mut().for_each(|x| x.take(&shown).unwrap_or(()));
            return Record { number, request, replies: all, commits: sent, shown };
        }
    }
}

/// Leads a process that has drawn its salt through the recorded batch, and gives its Commit.
fn replay(x: &mut Party, r: &Record, j: usize, noise: &[u8; 48]) -> Result<Vec<u8>, Abort> {
    let (last, rest) = r.replies.split_last().unwrap();
    x.join(&r.request)?;
    rest.iter().try_for_each(|replies| x.step(&replies[j]).map(drop))?;
    let sent = x.verdict(noise, &last[j])?;
    x.take(&r.shown).unwrap_or(());
    Ok(sent)
}

/// A copy of holder j at the pass of the recorded batch, with its Commit.
fn copy(w: &World, r: &Record, j: usize, noise: &[u8; 48], rules: u64) -> (Party, Vec<u8>) {
    let (share, own, _) = w.parties[j].secrets();
    let share = Share::decode(&share.encode()).unwrap();
    let mut x = Party::without(share, keys::again(own), (rules, 0)).unwrap();
    x.admit(&[w.named]);
    (1..=r.number).for_each(|k| drop(x.salt(&w.seeds.get("salt", j, k), &[]).unwrap()));
    let sent = replay(&mut x, r, j, noise).unwrap();
    (x, sent)
}

/// What a list of one position has shown. Keys and points go by rank.
struct Seen {
    play: Play,
    told: Vec<u8>,
    coin_keys: Vec<Vec<u8>>,
    keepers: Vec<Vec<u8>>,
    points: Vec<Option<Vec<u32>>>,
    c: Challenge,
}

fn pick(w: &World, play: &Play, coin: &[u8]) -> Option<view::Picked> {
    let (g, kept) = (w.parties[0].group(), w.coordinator.kept(&play.positions[0].0).unwrap());
    view::picked((g, &view::offsets(g)), (&play.mu, coin, &play.first), 0, &kept.w)
}

/// The point in the body of an answer of holder j, under the key of its coin, of a keeper and of the verdict.
fn point(
    (w, play): (&World, &Play),
    (from, d): (&[u8; 64], &[u8; 64]),
    (j, answer): (usize, &[u8]),
    (coin, keeper, accept): (&[u8], Option<&Vec<u8>>, &[u8]),
) -> Option<Vec<u32>> {
    let (p, chain) = (w.p, view::chain(from, j, coin));
    let at = 32 * p.t + Six::BYTES * (p.f + 1) * (p.form == Form::Three) as usize;
    let mut body = answer[at..at + view::body_bytes(&p)].to_vec();
    view::wrap(d, 0, &keeper.map_or(chain, |key| view::kept(&chain, key)), &mut body);
    let at = body.len() - wire::bytes(p.bundles(), 23);
    play.lock(w, d, (0, j), accept, &mut body[at..]);
    wire::take_residues(&body[at..], p.bundles()).ok()
}

/// A List that comes with an announcement if the key takes late approval.
fn listed(w: &World, play: Play) -> Play {
    Play { announced: w.p.late, ..play }
}

/// The answer of a signer to the entry that is out. A Step that waits gets its approval.
fn answer(w: &World, x: &mut Party, play: &Play, waits: bool) -> Result<Vec<u8>, Abort> {
    if !play.announced {
        return x.sign(play.approval(w).filter(|_| play.shown.is_empty()), &play.out);
    }
    let announcement = || Announcement::new(w.parties[0].group(), play.signers, b"", &play.message).unwrap();
    if waits {
        assert_eq!(x.announce(announcement(), &play.out), Err(Abort::Order));
        x.approve(play.approval(w).unwrap(), &play.first)?;
    }
    x.announce(announcement(), &play.out)
}

/// Plays a list of one position on true replies.
fn run(w: &mut World, play: Play) -> Option<Seen> {
    let (p, all, three) = (w.p, members(play.signers), w.p.form == Form::Three);
    let mut play = listed(w, play);
    let go = |w: &mut World, play: &mut Play, count, waits: bool| {
        play.step(w, count, &play.reply.clone());
        for rank in 0..p.t * (waits && p.late) as usize {
            assert_eq!(play.hand(w, rank), Err(Abort::Order));
            play.approve(w, rank).unwrap();
        }
        play.round(w).ok()
    };
    play.round(w).ok()?;
    let c = pick(w, &play, &play.reply)?.pick.c;
    go(w, &mut play, 1, !three)?;
    let told = play.reply.clone();
    if three {
        go(w, &mut play, 0, true)?;
    }
    let answers: Vec<_> = play.answers.iter().flatten().cloned().collect();
    let coin_keys: Vec<_> = (0..p.t).map(|l| xor(&answers, 32 * l, 32)).collect();
    let keeper = |g: usize| {
        let (at, mut key) = (32 * p.t + Six::BYTES * g, Vec::new());
        let term = |a: &Vec<u8>| Six::decode(&a[at..at + Six::BYTES]).unwrap();
        answers.iter().fold(Six::default(), |s, a| s.plus(&term(a))).encode(&mut key);
        key
    };
    let keepers: Vec<_> = (0..(p.f + 1) * three as usize).map(keeper).collect();
    let open = |l: usize| {
        let keys = (&coin_keys[l][..], keepers.get(l), &play.opened[0].0[1][l][..]);
        point((w, &play), (play.start(w), &play.d), (all[l], &answers[l]), keys)
    };
    let points = (0..p.t).map(open).collect();
    Some(Seen { play, told, coin_keys, keepers, points, c })
}

/// Spends all items, and runs batches of two attempts until a list passes.
fn passed(w: &mut World, signers: Set) -> (Record, Seen) {
    loop {
        w.discard();
        let r = batch(w, 2);
        for _ in 0..2 {
            let play = Play::fresh(w, signers, b"approved", 1);
            if let Some(seen) = run(w, play).filter(|x| x.play.passed().is_some()) {
                return (r, seen);
            }
        }
    }
}

/// Whether two passes on one attempt give the key.
fn key_from(w: &World, a: &Seen, b: &Seen) -> bool {
    let (Some(z), Some(other)) = (&a.play.opened[0].1, &b.play.opened[0].1) else { return false };
    let mut by: Poly = core::array::from_fn(|i| ring::from_signed((a.c[i] - b.c[i]) as i32));
    ring::ntt(&mut by);
    let part = |l: usize| {
        let mut gap = core::array::from_fn(|i| ring::sub(z[256 * l + i], other[256 * l + i]));
        ring::ntt(&mut gap);
        ring::multiply_out(&gap, &by.map(fq::inverse))
    };
    forges(w.parties[0].group(), &(0..5).flat_map(part).collect::<Vec<_>>())
}

/// A copy of signer j answers the list alone, on a false coin. The keys that have shown open its body, after the tags
/// of the known signers are moved to the false view.
fn resume(w: &World, r: &Record, j: usize, seen: &Seen, number: u64, known: &[usize]) -> Gap {
    let (true_run, mut x) = (&seen.play, copy(w, r, j, &fixed("new noise", number), w.rules).0);
    let play = Play::new(w, true_run.signers, &true_run.message, true_run.coin, &true_run.positions);
    let (mut play, three) = (listed(w, play), w.p.form == Form::Three);
    answer(w, &mut x, &play, false).unwrap();
    let coins = (0..).map(|i| fixed::<64>("false coin", 1000 * number + i));
    let (coin, c) = coins.filter_map(|k| Some((k, pick(w, &play, &k)?.pick.c))).next().unwrap();
    play.step(w, 1, &coin);
    let mut sent = answer(w, &mut x, &play, !three).unwrap();
    if three {
        play.step(w, 0, &seen.told);
        sent = answer(w, &mut x, &play, true).unwrap();
    }
    let rank = members(play.signers).iter().position(|&l| l == j).unwrap();
    let mut key = seed_engine::k::K::decode(&seen.coin_keys[rank]);
    for (&l, d) in known.iter().flat_map(|l| [(l, &true_run.d), (l, &play.d)]) {
        if w.rules & rule::TAGS == 0 {
            key = key.plus(&sealed::tag(&w.parties[l].secrets().2[j], &w.parties[l].group().kid, d, l, j));
        }
    }
    let mut bytes = Vec::new();
    key.encode(&mut bytes);
    let keys = (&bytes[..], seen.keepers.get(rank), &true_run.opened[0].0[1][rank][..]);
    let (z, base) = (point((w, &play), (play.start(w), &play.d), (j, &sent), keys), &seen.points[rank]);
    let z = z.unwrap_or(vec![0; w.p.bundles()]);
    let gap = z.iter().zip(base.as_ref().unwrap()).map(|(x, y)| ring::sub(*x, *y)).collect();
    (core::array::from_fn(|a| c[a] - seen.c[a]), gap)
}

/// The factor of coefficient x in coefficient r of a product by c.
fn times(c: &Challenge, r: usize, x: usize) -> u32 {
    ring::from_signed(if x <= r { c[r - x] } else { -c[256 + r - x] } as i32)
}

fn lagrange(nodes: &[u32], i: usize, at: u32) -> u32 {
    let factor = |k: usize| ring::mul(ring::sub(at, nodes[k]), fq::inverse(ring::sub(nodes[i], nodes[k])));
    (0..nodes.len()).filter(|&k| k != i).fold(1, |x, k| ring::mul(x, factor(k)))
}

/// Whether the gaps at holder j and the points of the cheaters give the key.
fn key_at(w: &World, j: usize, cheaters: &[usize], gaps: &[Gap]) -> bool {
    let (p, lanes, mut m, mut b) = (w.p, w.p.lanes(), Vec::new(), Vec::new());
    let lane = |s: usize| {
        let nodes: Vec<_> =
            [Q - 1 - s as u32].into_iter().chain(cheaters.iter().map(|&l| l as u32 + 1)).collect();
        let weight = |i| ring::mul(view::lane_weight(&p, s, j), lagrange(&nodes, i, j as u32 + 1));
        let mut known = vec![0; 1280];
        for (i, &l) in cheaters.iter().enumerate() {
            let (by, points) = (weight(i + 1), &w.parties[l].secrets().0.points().0[s]);
            (0..1280).for_each(|a| known[a] = ring::add(known[a], ring::mul(by, points[a])));
        }
        (weight(0), known)
    };
    let parts: Vec<_> = (0..lanes).map(lane).collect();
    for (t, (c, gap)) in (0..p.bundles()).flat_map(|t| gaps.iter().map(move |x| (t, x))) {
        let (mut row, mut sum) = (vec![0; 1280], gap[t]);
        for (at, a) in (lanes * t..1280.min(lanes * (t + 1))).flat_map(|at| (0..256).map(move |a| (at, a))) {
            let (to, x, y) = (at / 256 * 256 + a, &parts[at % lanes], times(c, at % 256, a));
            row[to] = ring::add(row[to], ring::mul(x.0, y));
            sum = ring::sub(sum, ring::mul(y, x.1[to]));
        }
        m.push(row);
        b.push(sum);
    }
    solve(m, b).is_some_and(|s| forges(w.parties[0].group(), &s))
}

#[test]
fn tags_shut_the_body_of_a_copy_on_a_false_coin() {
    each(&[(3, 3, 1), (3, 4, 1), (5, 5, 2)], |p| {
        let (j, cheaters, others): (_, Vec<_>, Vec<_>) =
            (p.t - 1, (0..p.f).collect(), (0..p.t - 1).collect());
        for rules in [rule::TAGS, 0] {
            let mut w = world(p, Guards::All, rules);
            let signers = w.signers(0);
            let (r, seen) = passed(&mut w, signers);
            let play = |known: &[usize]| {
                let one = |i| resume(&w, &r, j, &seen, i, known);
                key_at(&w, j, &cheaters, &(0..w.p.lanes() as u64).map(one).collect::<Vec<_>>())
            };
            assert_eq!(play(&cheaters), rules != 0, "{p:?}");
            // The tags of all other signers but one do not serve, and those of all do.
            assert!(rules != 0 || (!play(&others[..j - 1]) && play(&others)));
        }
    });
}

/// For each coefficient the sum over the lanes of weighted points of one holder, from its gaps alone.
fn own_sums(p: &Profile, gaps: &[Gap]) -> Option<Vec<u32>> {
    let (lanes, mut out) = (p.lanes(), Vec::new());
    for l in 0..5 {
        let inside = (0..p.bundles()).filter(|t| lanes * t >= 256 * l && lanes * (t + 1) <= 256 * (l + 1));
        let row =
            |(t, (c, gap)): (usize, &Gap)| ((0..256).map(|a| times(c, lanes * t % 256, a)).collect(), gap[t]);
        let (m, b) = inside.flat_map(|t| gaps.iter().map(move |x| (t, x))).map(row).unzip();
        out.extend(solve(m, b)?);
    }
    Some(out)
}

/// s_1 from the sums of the first holders.
fn joined(p: &Profile, sums: &[Vec<u32>]) -> Option<Vec<u32>> {
    let by = |i: usize| {
        let others = (0..sums.len()).filter(|&k| k != i);
        let apart = others.fold(1, |x, k| ring::mul(x, ring::sub(i as u32, k as u32)));
        fq::inverse((0..p.lanes()).fold(apart, |x, s| ring::mul(x, (i + s + 2) as u32)))
    };
    let sum =
        |term: &dyn Fn(usize) -> u32| (0..sums.len()).fold(0, |x, i| ring::add(x, ring::mul(by(i), term(i))));
    let (taps, mut out): (Vec<_>, _) =
        ((0..p.lanes()).map(|s| sum(&|i| view::lane_weight(p, s, i))).collect(), Vec::new());
    let row = |m: usize| {
        let mut row = vec![0; 256];
        (0..taps.len()).for_each(|s| row[(m + s) % 256] = if m + s < 256 { taps[s] } else { Q - taps[s] });
        row
    };
    for l in 0..5 {
        let right = (0..256).map(|m| sum(&|i| sums[i][256 * l + m])).collect();
        out.extend(solve((0..256).map(row).collect(), right)?);
    }
    Some(out)
}

#[test]
fn hits_on_different_batches_do_not_add_up() {
    each(&[(3, 3, 1), (3, 4, 1), (5, 5, 2)], |p| {
        for rules in [rule::TAGS, 0] {
            let (mut w, mut sums) = (world(p, Guards::All, rules), Vec::new());
            for j in 0..=p.f {
                let signers = w.signers(0);
                let (r, seen) = passed(&mut w, signers);
                let gaps: Vec<_> = (0..2 * p.f as u64).map(|i| resume(&w, &r, j, &seen, i, &[])).collect();
                sums.push(own_sums(&w.p, &gaps).unwrap());
            }
            let key = |x: &[Vec<u32>]| joined(&w.p, x).is_some_and(|s| forges(w.parties[0].group(), &s));
            assert_eq!((key(&sums), key(&sums[..p.f])), (rules != 0, false), "{p:?}");
        }
    });
}

/// A second set holds all helpers and f + 1 signers of the first. Either f of these cheat and one is copied, or the
/// helpers cheat and all f + 1 are copied. It gives whether the key shows, or None if all honest members refuse.
fn second_set(p: Profile, (guards, rules): (Guards, u64), helpers_cheat: bool) -> Option<bool> {
    let (mut w, t, n, f) = (world(p, guards, rules), p.t, p.n, p.f);
    let (first, second) = (w.p.arc(1, t), w.p.arc(1 + t, t));
    let cheaters = if helpers_cheat { w.p.arc(1 + t, n - t) } else { w.p.arc(1, f) };
    let own = |j: usize| if cheaters >> j & 1 == 1 { rules | rule::NAMED } else { rules };
    w.parties.iter_mut().enumerate().for_each(|(j, x)| x.leave_out((own(j), 0)));
    for number in 0..8 {
        let (r, seen) = passed(&mut w, first);
        for j in members(first & second) {
            w.parties[j] = copy(&w, &r, j, &fixed("new noise", number), own(j)).0;
        }
        let coin = w.coordinator.draw(2);
        let list = |w: &World, signers| {
            listed(w, Play::new(w, signers, b"approved too", coin, &seen.play.positions))
        };
        // The last signer of the first set is good, and refuses the attempt.
        assert_eq!(list(&w, first).hand(&mut w, t - 1), Err(Abort::Used));
        let honest = members(second).into_iter().enumerate().filter(|x| cheaters >> x.1 & 1 == 0);
        let mut again = list(&w, second);
        if guards != Guards::All && rules == 0 {
            let refused = honest.map(|x| x.0).all(|rank| again.hand(&mut w, rank) == Err(Abort::Used));
            return if refused { None } else { Some(false) };
        }
        if run(&mut w, again).is_some_and(|x| key_from(&w, &seen, &x)) {
            return Some(true);
        }
    }
    Some(false)
}

#[test]
fn named_signers_refuse_a_second_set() {
    each(&[(3, 4, 1), (5, 7, 2)], |p| {
        for helpers_cheat in [false, true] {
            let play = |guards, rules| second_set(p, (guards, rules), helpers_cheat);
            let ends =
                [play(Guards::All, 0), play(Guards::Signers(0), rule::NAMED), play(Guards::Signers(0), 0)];
            assert_eq!(ends, [Some(true), Some(true), None], "{p:?} {helpers_cheat}");
        }
    });
}

#[test]
fn a_list_that_one_process_declines_signs_if_its_copy_approves() {
    for form in [Form::Three, Form::Two] {
        let mut w = world(Profile::row(form, 3, 3, 1).unwrap().with_late_approval(true), Guards::All, 0);
        let signs = |number| {
            w.discard();
            let r = batch(&mut w, 1);
            let (other, list) =
                (copy(&w, &r, 0, &fixed("new noise", number), 0).0, Play::fresh(&mut w, 7, b"declined", 1));
            let mut list = listed(&w, list);
            list.hand(&mut w, 0).unwrap();
            assert!(w.parties[0].decline(&list.first));
            assert_eq!(list.approve(&mut w, 0), Err(Abort::Order));
            w.parties[0] = other;
            run(&mut w, list).is_some_and(|x| x.play.passed().is_some())
        };
        assert!((0..32).any(signs));
    }
}

#[test]
fn copies_repeat_their_commit() {
    each(&[(3, 4, 1)], |p| {
        let play = |rules: u64, count: u64| {
            let mut w = world(p, Guards::All, rules);
            let mut r = batch(&mut w, 1);
            let sent: Vec<_> = (0..count).map(|i| copy(&w, &r, 1, &fixed("new noise", i), rules).1).collect();
            (sent, r.commits.remove(1), commit::sent_bytes(&w.p, 0, 1))
        };
        let (sent, first, _) = play(0, 16);
        assert!(sent.iter().all(|x| *x == first));
        // Without the rule the tables differ, and the mean of 16 messages holds a quarter of the noise of one.
        let (sent, first, cut) = play(rule::SEEDS, 32);
        assert!(sent.iter().all(|x| (x[cut..] == first[cut..]) == (p.form == Form::Three)));
        let wide = |m: &Vec<u8>| wire::take_residues(&m[..wire::bytes(640, 23)], 640).unwrap();
        let (all, base): (Vec<_>, _) = (sent.iter().map(wide).collect(), wide(&first));
        let gap = |k: usize, i: usize| ring::centre(ring::sub(all[k][i], base[i])) as f64;
        let mean = |from: usize, i: usize| (from..from + 16).map(|k| gap(k, i)).sum::<f64>() / 16.0;
        let size = |x: &dyn Fn(usize) -> f64| (0..640).map(|i| x(i).powi(2)).sum::<f64>().sqrt();
        let left = size(&|i| mean(0, i) - mean(16, i)) / size(&|i| gap(0, i));
        assert!((0.21..0.29).contains(&left), "{left}");
    });
}

/// A plain process refuses the bytes of its newest salt, and gives the key if other bytes come between.
#[test]
fn a_process_joins_a_name_once_under_a_constant_source() {
    each(&[(3, 3, 1), (3, 4, 1)], |p| {
        for (guards, between, want) in [
            (Guards::None, false, Err(Abort::Used)),
            (Guards::None, true, Ok(true)),
            (Guards::All, false, Err(Abort::Order)),
            (Guards::All, true, Err(Abort::Order)),
        ] {
            let mut w = world(p, guards, 0);
            let (signers, seeds) = (w.signers(0), w.seeds);
            let mut play = || {
                let (r, seen) = passed(&mut w, signers);
                let spent = entry(view::SPEND, &seen.play.coin, &[&[3]]);
                for (j, x) in w.parties.iter_mut().enumerate() {
                    if between {
                        x.salt(&seeds.get("other", j, r.number), &[])?;
                    }
                    x.salt(&seeds.get("salt", j, r.number), &spent)?;
                    replay(x, &r, j, &seeds.get("noise", j, r.number))?;
                }
                let coin = w.coordinator.draw(2);
                let again = Play::new(&w, signers, b"approved too", coin, &seen.play.positions);
                Ok(run(&mut w, again).is_some_and(|x| key_from(&w, &seen, &x)))
            };
            let end = (0..8).map(|_| play()).find(|x| *x != Ok(false));
            assert_eq!(end, Some(want));
        }
    });
}

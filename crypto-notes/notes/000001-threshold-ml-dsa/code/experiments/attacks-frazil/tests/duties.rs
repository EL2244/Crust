//! Duties of hosts and limits of Frazil, on real batches. Each play stands beside the same move under the duty or
//! with no fault, or beside an honest run.
#[path = "../../../frazil/tests/common/mod.rs"]
mod common;
#[path = "../../../frazil/tests/copies/mod.rs"]
mod copies;
mod record;

use attacks_frazil::{each, forges, outcome, quotient};
use common::play::Play;
use common::{World, keys};
use frazil::key::Share;
use frazil::keygen::{Host, Keygen};
use frazil::profile::{Form, Profile};
use frazil::small::PACKED;
use frazil::sources::{self, Want};
use frazil::view::{self, Name};
use frazil::{Abort, Approval, Party, commit, draw, garble, lab};
use harness::seed::{Seeds, fixed};
use mldsa::{Q, ring};
use record::*;
use seed_engine::k::K;
use seed_engine::keys::{Keys, Long};
use seed_engine::large::{self, P, Six};
use seed_engine::name::Request;
use seed_engine::program::members;
use seed_engine::{Set, fq, hash, wire};
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};

/// The place of rho in a stored share.
const RHO: usize = 5 + 3 * 64;

/// The stored share with its point of g_0 Gamma_0 moved.
fn move_gamma(b: &mut Vec<u8>, by: u64) {
    let at = b.len() - wire::bytes(128, 49);
    let mut points = large::take(&b[at..], 128).unwrap();
    points[0] = large::add(points[0], by);
    b.truncate(at);
    wire::put_wide(b, &points, 49);
}

/// The verdict of a kit on a number, for the judge, from the points of f + 1 holders.
fn verdict(w: &World, kit: &Name, number: u64) -> u8 {
    let (e, panel) = (w.p.small(), w.p.arc(0, w.p.f + 1));
    let term = |j: usize| {
        let x = w.parties[j].kit(kit).unwrap().1;
        e.mul(e.lagrange_at(panel, j, w.p.slot(x.slot)), x.bits[w.p.first_cell(number)])
    };
    (0..=w.p.f).fold(0, |s, j| s ^ term(j))
}

/// The cheaters, the signers and the signer that is off.
type Roles = (Set, Set, usize);

/// The shift of D at which the blind of a keeper drops out, for each unit by which the number of signer h is off.
fn shift((cheaters, signers, h): Roles) -> u64 {
    large::mul(large::lagrange(signers, h), large::phi(cheaters, h))
}

/// Lists on which the coordinator takes signer h to be off by a known amount in its number, which it is if off is set.
/// It reports D at the shift, and a cheater takes the known part off its terms for the keys of the keepers. It counts
/// the lists whose bodies open, the responses that the true test refuses, and those of them that show.
fn false_numbers(p: &Profile, (cheaters, signers, h): Roles, amount: u64, off: bool) -> String {
    // The challenge has the weight 49 on Gamma_0.
    let change = |j: usize, b: &mut Vec<u8>, keys: &Keys| {
        move_gamma(b, large::mul(amount, large::inverse(49)) * (off && j == h) as u64);
        bind(b, keys);
    };
    let (mut w, all) = (rewritten(&copies::generated(p), change), members(signers));
    let (r, rank) =
        (batch(&mut w, order(p, 16, 0)), all.iter().position(|j| cheaters >> j & 1 == 1).unwrap());
    let (rid, part) =
        (Request::decode(&r.request).unwrap().name(&[]), large::mul(large::lagrange(signers, h), amount));
    let (by, mut keys, mut refused, mut opened) =
        (large::mul(shift((cheaters, signers, h)), amount), 0, 0, 0);
    for a in 0..16 {
        let mut play = Play::new(&w, signers, b"approved", r.name(a), &[(r.name(a), r.name(a))]);
        play.round(&mut w).and_then(|_| play.go(&mut w, 1)).unwrap();
        let seen = large::take(&play.reply, 1).unwrap()[0];
        let (pass, mut told) = (verdict(&w, &r.name(a), large::sub(seen, part * off as u64)), Vec::new());
        wire::put_wide(&mut told, &[large::add(large::sub(seen, part), by)], 49);
        play.step(&w, 0, &told);
        (0..p.t).for_each(|rank| play.hand(&mut w, rank).unwrap());
        for g in 0..=p.f {
            let want = [Want { block: sources::keeper_blind(a, all[g]), slot: 0, owner: 0 }];
            let (at, answer) = (32 * p.t + Six::BYTES * g, play.answers[rank].as_mut().unwrap());
            let (mut term, mut bytes) = (Six::decode(&answer[at..at + Six::BYTES]).unwrap(), Vec::new());
            for c in members(cheaters) {
                // The weight of the point of c at h, among the point 0 and those of the cheaters.
                let (others, ratio) =
                    (cheaters & !(1 << c), large::mul(h as u64 + 1, large::inverse(c as u64 + 1)));
                let weight = large::mul(large::phi(others, h), large::inverse(large::phi(others, c)));
                let blind = sources::expand(w.parties[c].secrets().1, &rid, &[], &want).p[0];
                term = term.minus(&blind.scale(large::mul(part, large::mul(ratio, weight))));
            }
            term.encode(&mut bytes);
            answer[at..at + Six::BYTES].copy_from_slice(&bytes);
        }
        play.read(&w);
        // The judge tests whether the key that was read for h is one of its two seeds.
        let seed = |by: usize| Want { block: sources::seed(a, h) + by, slot: a % p.slots, owner: 1 << h };
        let (own, mut seeds) =
            (sources::expand(w.parties[h].secrets().1, &rid, &[seed(0), seed(2)], &[]), Vec::new());
        [own.own_k[0], own.own_k[0].plus(&own.own_k[1])].iter().for_each(|x| x.encode(&mut seeds));
        keys += seeds.chunks(32).any(|x| *x == play.opened[0].0[0][all.iter().position(|j| *j == h).unwrap()])
            as u8;
        (refused, opened) = (refused + 1 - pass, opened + (pass == 0 && play.opened[0].1.is_some()) as u8);
        w.parties.iter_mut().for_each(Party::withdraw);
    }
    format!(
        "the bodies open on the false D in {keys} of 16 lists, and {opened} of {refused} refused responses show"
    )
}

fn known_error(name: &str, cells: &[Cell]) {
    let play = |&cell: &Cell| {
        let p = row(Form::Three, cell);
        let first = (p.arc(0, p.f), p.arc(0, p.t), p.t - 1);
        // The change makes D fall back by four fifths of the level. The digest is formed anew, which stands for a fault
        // after the load or a writer that reads the store.
        let back = P - (P as f64 * 0.8 * p.level as f64 / 2f64.powi(40)) as u64;
        let picked = large::mul(back, large::inverse(shift(first)));
        // An error of one moves D by the shift itself, which follows from the roles.
        let sets = |size: usize| (0..1u32 << p.n).filter(move |s| s.count_ones() as usize == size);
        let pairs = sets(p.t).flat_map(|s| sets(p.f).filter(move |c| c & !s == 0).map(move |c| (c, s)));
        let roles: Vec<Roles> =
            pairs.flat_map(|(c, s)| members(s & !c).into_iter().map(move |h| (c, s, h))).collect();
        let far = roles.iter().filter(|&&x| shift(x).min(P - shift(x)) > P / p.cells() as u64).count();
        let best = *roles.iter().min_by_key(|&&x| shift(x).abs_diff(back)).unwrap();
        let (w, two, h) = (copies::generated(&p), row(Form::Two, cell), first.2);
        let mut b = stored(&w, h);
        move_gamma(&mut b, large::mul(picked, large::inverse(49)));
        let loads = Party::new(Share::decode(&b).unwrap(), keys::again(w.parties[h].secrets().1));
        bind(&mut b, w.parties[h].secrets().1);
        let (tag, fits) = (
            |x: &[u8]| hash::short(&[7; 32], "host/tag", &[x]),
            Share::decode(&b).unwrap().fits(w.parties[h].secrets().1),
        );
        let tagged = tag(&b) == tag(&stored(&w, h));
        let change = |j: usize, b: &mut Vec<u8>, keys: &Keys| {
            move_gamma(b, picked * (j == h) as u64);
            bind(b, keys);
        };
        let mut w = rewritten(&copies::generated(&two), change);
        let checked = try_batch(&mut w, order(&two, p.n, 0), &|_| [0; 48], &|_, _| {}).err();
        let checked = checked == Some(vec![Some(Abort::Test); p.n]);
        let [c, s] = [best.0, best.1].map(members);
        [
            format!("a picked change of one point of Gamma, under a new digest: {}", false_numbers(&p, first, picked, true)),
            format!("the same move with no change: {}", false_numbers(&p, first, picked, false)),
            format!("the changed share is {} under its old digest; under a new one it fits its keys: {fits}, and the tag of its host: {tagged}", word(&loads)),
            format!("in two rounds all holders refuse a batch on such a share: {checked}"),
            format!("off by one, D moves by more than a cell in {far} of {} choices of cheaters, signers and holder", roles.len()),
            format!("cheaters {c:?}, signers {s:?} and holder {} move it by {:.2} of the circle: {}", best.2, shift(best) as f64 / P as f64, false_numbers(&p, best, 1, true)),
            format!("the same move with no error: {}", false_numbers(&p, best, 1, false)),
        ]
        .map(|x| format!("{}: {x}", named(&p)))
    };
    outcome(name, &each(cells, play).concat());
}

#[test]
fn a_signer_that_is_off_by_a_known_amount_opens_the_keys_of_keepers() {
    known_error("duties-known-error", &[(3, 3, 1), (3, 4, 1)]);
}

#[test]
#[ignore = "some minutes of processor time"]
fn a_known_error_opens_the_keys_of_keepers_among_five_to_ten() {
    known_error("duties-known-error-large", &[(5, 5, 2), (5, 7, 2), (7, 10, 3)]);
}

/// s_1, for the judge.
fn key(w: &World) -> Vec<u32> {
    let (panel, mut s) = (w.p.arc(0, w.p.f + 1), vec![0; 1280]);
    for j in members(panel) {
        let (by, points) = (fq::lagrange_at(panel, j, 1), &w.parties[j].secrets().0.points().0[0]);
        s.iter_mut().zip(points).for_each(|(x, y)| *x = ring::add(*x, ring::mul(by, *y)));
    }
    s
}

fn product(c: &Challenge, v: &[u32]) -> Vec<u32> {
    let c = c.map(|x| ring::from_signed(x as i32));
    v.as_chunks().0.iter().flat_map(|x| ring::multiply(&c, x)).collect()
}

fn minus(a: &[u32], b: &[u32]) -> Vec<u32> {
    a.iter().zip(b).map(|(x, y)| ring::sub(*x, *y)).collect()
}

fn deviation(x: &[u32]) -> f64 {
    (x.iter().map(|&v| (ring::centre(v) as f64).powi(2)).sum::<f64>() / x.len() as f64).sqrt()
}

/// The hosts of moved join their shares to a group with another rho under the same kid, and form the digest anew. From
/// each release the adversary forms, on public values and the state of the cheaters, a vector that the judge compares
/// with u c (A' - A) s_1.
fn other_matrix(p: &Profile, moved: Set) -> String {
    let base = copies::generated(p);
    let (g, s1, cheaters) = (base.parties[0].group().clone(), key(&base), p.arc(0, p.f));
    let change = |on: Set| {
        move |j: usize, b: &mut Vec<u8>, keys: &Keys| {
            b[RHO] ^= (on >> j & 1) as u8;
            bind(b, keys);
        }
    };
    let (mut w, other) =
        (rewritten(&base, change(moved)), rewritten(&base, change(1)).parties[0].group().clone());
    let gap = |v: &[u32]| minus(&view::times(&other, v), &view::times(&g, v));
    let (r, d, table) = (batch(&mut w, order(p, 16, 0)), gap(&s1), view::offsets(w.parties[0].group()));
    let own: Vec<_> = members(cheaters).iter().map(|&c| made_at(&w, &r, c)).collect();
    let (mut by, mut opened, mut signed) = (BTreeMap::new(), 0, 0);
    for a in 0..16 {
        let play = list(&mut w, p.arc(0, p.t), b"approved", r.name(a), &[(r.name(a), r.name(a))]).unwrap();
        let Some(z) = &play.opened[0].1 else { continue };
        let (c, kept) = (challenge(&w, &play, 0), w.coordinator.kept(&r.name(a)).unwrap());
        opened += 1;
        signed += signature(&g, b"approved", &pick(&w, &table, &play, 0).unwrap(), z).is_some() as usize;
        let whole: Vec<_> =
            kept.w.iter().map(|&x| ((x as u64 * Q as u64 + (1 << 13)) >> 14) as u32).collect();
        // A z - c t - w, under the matrix of the signers.
        let image = view::times(w.parties[0].group(), z);
        let (mut seen, shown) =
            (minus(&minus(&image, &product(&c, g.t().as_flattened())), &whole), product(&c, &d));
        let mut factor = vec![(moved == p.all()) as u32; 1536];
        if moved.count_ones() == 1 {
            // The point of mu at h follows from mu = z - e - c s_1 and the points of the cheaters.
            let h = moved.trailing_zeros() as usize;
            let of_value = fq::phi_at(cheaters, h, 0);
            let mut known: Vec<_> = minus(z, &kept.e).iter().map(|x| ring::mul(of_value, *x)).collect();
            for (j, state) in members(cheaters).into_iter().zip(&own) {
                let (others, ratio) =
                    (cheaters & !(1 << j), ring::mul(h as u32 + 1, fq::inverse(j as u32 + 1)));
                let weight = ring::mul(fq::phi_at(others, h, 0), fq::inverse(fq::phi_at(others, j, 0)));
                let add =
                    |(x, y): (&mut u32, &u32)| *x = ring::add(*x, ring::mul(ring::mul(ratio, weight), *y));
                known.iter_mut().zip(&state.nonces[a].mask).for_each(add);
            }
            let known = gap(&known);
            for (i, k) in places(p, 1, a, h) {
                let weight = fq::lagrange(p.panel(1, a, k), h);
                (seen[i], factor[i]) =
                    (ring::add(seen[i], ring::mul(weight, known[i])), ring::mul(weight, of_value));
            }
        }
        for i in 0..1536 {
            let class: &mut (Vec<_>, Vec<_>) = by.entry(ring::centre(factor[i])).or_default();
            class.0.push(seen[i]);
            class.1.push(ring::sub(seen[i], ring::mul(factor[i], shown[i])));
        }
    }
    let line = |(u, x): (&i32, &(Vec<u32>, Vec<u32>))| {
        let share = x.0.len() as f64 / (1536 * opened) as f64;
        format!(
            "u = {u} at {share:.2} of the places, size {:.0}, error {:.1}",
            deviation(&x.0) / 1e3,
            deviation(&x.1) / 1e3
        )
    };
    format!(
        "{opened} releases, {signed} signatures; in thousands {}",
        by.iter().map(line).collect::<Vec<_>>().join("; ")
    )
}

/// The lists whose coin opens if the signers of moved alone have the other rho, and each host approves under its own
/// group. The judge forms the coin from the seeds of f + 1 holders. No key of a list opens on a false coin.
fn coins(p: &Profile, moved: Set) -> usize {
    let change = |j: usize, b: &mut Vec<u8>, keys: &Keys| {
        b[RHO] ^= (moved >> j & 1) as u8;
        bind(b, keys);
    };
    let mut w = rewritten(&copies::generated(p), change);
    let (r, e, panel) = (batch(&mut w, order(p, 4, 0)), p.small(), p.arc(0, p.f + 1));
    let rid = Request::decode(&r.request).unwrap().name(&[]);
    let opens = |&a: &usize| {
        let mut play = Play::new(&w, p.arc(0, p.t), b"approved", r.name(a), &[(r.name(a), r.name(a))]);
        for (j, x) in w.parties.iter_mut().enumerate().take(p.t) {
            play.answers[j] =
                x.sign(Approval::new(x.group(), play.signers, b"", b"approved"), &play.out).ok();
        }
        play.read(&w);
        let (want, mut coin) =
            ([0, 2].map(|by| Want { block: sources::coin(a) + by, slot: 0, owner: 0 }), Vec::new());
        let term = |j: usize, i: usize| {
            sources::expand(w.parties[j].secrets().1, &rid, &want, &[]).k[i]
                .times(&K::embed(e, e.lagrange(panel, j)))
        };
        (0..2).for_each(|i| (0..=p.f).fold(K::ZERO, |s, j| s.plus(&term(j, i))).encode(&mut coin));
        coin == play.reply
    };
    (0..4).filter(opens).count()
}

/// calc/security/attacks-frazil-other-rho.py leads from such vectors to the key.
#[test]
#[ignore = "over a minute of processor time"]
fn another_rho_under_the_same_kid_shows_multiples_of_the_key() {
    let play = |p: &Profile| {
        let (w, h) = (copies::generated(p), p.n - 1);
        let mut b = stored(&w, h);
        b[RHO] ^= 1;
        let loads = Party::new(Share::decode(&b).unwrap(), keys::again(w.parties[h].secrets().1));
        [
            format!("at all holders: {}", other_matrix(p, p.all())),
            format!("at one preparer that does not sign: {}", other_matrix(p, 1 << h)),
            format!(
                "at one signer: the coin opens in {} of 4 lists, and at nobody in {}",
                coins(p, 1 << (p.t - 1)),
                coins(p, 0)
            ),
            format!("at nobody: {}", other_matrix(p, 0)),
            format!("with its old digest the changed share is {}", word(&loads)),
        ]
        .map(|x| format!("{}: {x}", named(p)))
    };
    let cells = [row(Form::Three, (3, 4, 1)), row(Form::Two, (3, 4, 1)), row(Form::Three, (5, 6, 2))];
    outcome("duties-other-rho", &each(&cells, play).concat());
}

/// A writer that cannot read tries each value of each byte of the first lane until the store loads. A host that stops
/// refuses each load after its first refusal. It tells whether the key shows beside f cheaters.
fn blind_writes(p: &Profile, tagged: bool, stops: bool) -> String {
    let (w, h, key) = (copies::generated(p), p.f, fixed("the key of the host", 0));
    let (store, keys, from) = (stored(&w, h), w.parties[h].secrets().1, OWN + 96);
    let tag = hash::short(&key, "host/tag", &[&store]);
    let stopped = AtomicBool::new(false);
    let loads = |b: &[u8]| {
        let tested = || !tagged || hash::short(&key, "host/tag", &[b]) == tag;
        let good = !stopped.load(Relaxed) && tested() && Share::decode(b).is_ok_and(|s| s.fits(keys));
        stopped.fetch_or(stops && !good, Relaxed);
        good
    };
    // Four writers on four images stand for one writer that takes four times as long.
    let part = |&k: &usize| {
        let (mut disk, mut read, mut count) = (store.clone(), vec![0; 920], 0u64);
        for (i, v) in (0..920).flat_map(|i| (0..=255).map(move |v| (i, v))) {
            if v > 0 && read[i] != 0 {
                continue;
            }
            disk[from + 920 * k + i] = v;
            count += 1;
            if loads(&disk) {
                read[i] = v as u16 + 1;
            }
        }
        (read, count)
    };
    let all = if stops { [0, 1, 2, 3].iter().map(part).collect() } else { each(&[0, 1, 2, 3], part) };
    let (read, counts): (Vec<_>, Vec<_>) = all.into_iter().unzip();
    let (panel, known) = (p.arc(0, p.f + 1), read.iter().flatten().filter(|x| **x != 0).count());
    let bytes: Vec<_> = read.iter().flatten().map(|x| x.saturating_sub(1) as u8).collect();
    let points = wire::take_values(&bytes, 1280, 23).unwrap();
    let of =
        |j: usize, i: usize| if j == h { points[i] % Q } else { w.parties[j].secrets().0.points().0[0][i] };
    let weights: Vec<_> = (0..=p.f).map(|j| fq::lagrange_at(panel, j, 1)).collect();
    let s: Vec<_> =
        (0..1280).map(|i| (0..=p.f).fold(0, |x, j| ring::add(x, ring::mul(weights[j], of(j, i))))).collect();
    let g = w.parties[0].group();
    format!(
        "{} writes read {known} of 3680 bytes, the key: {}",
        counts.iter().sum::<u64>(),
        forges(g.pk(), g.t(), &s)
    )
}

#[test]
fn blind_writes_with_loads_read_a_store_under_a_tag() {
    let p = row(Form::Three, (3, 3, 1));
    let w = copies::generated(&p);
    // A false store has seeds and vectors of the writer, under the public names and the true group.
    let (g, own) = (w.parties[0].group(), common::set_up(&p, Long::Aes, Seeds::Fixed("the writer")));
    let (mut seeds, mut share) =
        (own[1].encode().to_vec(), lab::deal(&p, &own, &[0; 64]).0[1].encode().to_vec());
    seeds[3..67].copy_from_slice(&g.holders);
    seeds[68..132].copy_from_slice(&g.setup);
    share[..OWN - 1].copy_from_slice(&g.encode());
    bind(&mut share, &Keys::forged(&seeds));
    let loads = Party::new(Share::decode(&share).unwrap(), Keys::forged(&seeds));
    let tag = |b: &[u8]| hash::short(&fixed("the key of the host", 0), "host/tag", &[b]);
    let lines = [
        format!(
            "a false store under the true group is {}, and fits the tag of the host: {}",
            word(&loads),
            tag(&share) == tag(&stored(&w, 1))
        ),
        format!("under a tag {}", blind_writes(&p, true, false)),
        format!("at a host that stops at a refused load {}", blind_writes(&p, true, true)),
    ];
    outcome("duties-blind-writes", &lines.map(|x| format!("{}: {x}", named(&p))));
}

#[test]
#[ignore = "some minutes of processor time"]
fn blind_writes_read_a_store_under_its_digest_alone() {
    let p = row(Form::Three, (3, 3, 1));
    outcome("duties-blind-writes-digest", &[format!("{}: {}", named(&p), blind_writes(&p, false, false))]);
}

/// mu from the seeds of these holders, and then s_1 from one recorded release.
fn from_seeds(w: &World, r: &Record, (z, c): (&[u32], &Challenge), read: Set) -> bool {
    let (rid, mut rest) = (
        Request::decode(&r.request).unwrap().name(&[]),
        minus(z, &w.coordinator.kept(&r.name(0)).unwrap().e),
    );
    for j in members(read) {
        let (drawn, by) =
            (draw::batch(w.parties[j].secrets().1, &w.p, &r.order, &rid, 0), fq::lagrange(read, j));
        rest.iter_mut().zip(&drawn.attempts[0].mask).for_each(|(x, y)| *x = ring::sub(*x, ring::mul(by, *y)));
    }
    let (g, c) = (w.parties[0].group(), c.map(|x| ring::from_signed(x as i32)));
    quotient(&rest, &[0; 1280], &c, &[0; 256]).is_some_and(|s| forges(g.pk(), g.t(), &s))
}

#[test]
fn lasting_seeds_rebuild_an_old_mask() {
    let play = |p: &Profile| {
        let mut w = copies::generated(p);
        let (r, play) = loop {
            let r = batch(&mut w, order(p, 1, 0));
            let play = list(&mut w, p.arc(0, p.t), b"approved", r.name(0), &[(r.name(0), r.name(0))]);
            if let Some(play) = play.filter(|x| x.passed().is_some()) {
                break (r, play);
            }
        };
        let (z, c) = (play.opened[0].1.as_ref().unwrap(), challenge(&w, &play, 0));
        let reads = |count| from_seeds(&w, &r, (z, &c), p.arc(p.n - count, count));
        format!(
            "{}: one recorded release and the seeds of f + 1 holders give the key: {}; of f: {}",
            named(p),
            reads(p.f + 1),
            reads(p.f)
        )
    };
    outcome("duties-old-seeds", &each(&both(&[(3, 3, 1), (3, 4, 1), (5, 7, 2)]), play));
}

/// A list of three positions from number first on, in which these ranks send zeros. After a pass the signers get the
/// showing, as after a miss of the format. It gives the signatures and the number of responses that open.
fn signed(w: &mut World, r: &Record, first: usize, message: &[u8], silent: Set) -> (Vec<Vec<u8>>, usize) {
    let (p, positions): (_, Vec<_>) = (w.p, (first..first + 3).map(|a| (r.name(a), r.name(a))).collect());
    let mut play = Play::new(w, p.arc(0, p.t), message, r.name(first), &positions);
    for count in [None, Some(3), Some(0)].into_iter().take(2 + (p.form == Form::Three) as usize) {
        count.into_iter().for_each(|x| play.step(w, x, &play.reply.clone()));
        if (0..p.t).filter(|rank| silent >> rank & 1 == 0).any(|rank| play.hand(w, rank).is_err()) {
            return (Vec::new(), 0);
        }
        let zeros = vec![0; play.answers[0].as_ref().unwrap().len()];
        members(silent).into_iter().for_each(|rank| play.answers[rank] = Some(zeros.clone()));
        play.read(w);
    }
    for (at, rank) in play.passed().into_iter().flat_map(|at| (0..p.t).map(move |rank| (at, rank))) {
        w.parties[rank].sign(None, &play.show(at, rank)).unwrap();
    }
    w.parties.iter_mut().for_each(Party::withdraw);
    let (g, table) = (w.parties[0].group(), view::offsets(w.parties[0].group()));
    let one = |i: usize| signature(g, message, &pick(w, &table, &play, i)?, play.opened[i].1.as_ref()?);
    ((0..3).filter_map(one).collect(), play.opened.iter().filter(|x| x.1.is_some()).count())
}

#[test]
fn each_new_approval_may_give_one_more_signature() {
    let play = |p: &Profile| {
        let mut w = copies::generated(p);
        let r = batch(&mut w, order(p, 24, 0));
        let lists: Vec<_> = (0..6).map(|i| signed(&mut w, &r, 3 * i, b"approved", 0)).collect();
        let mut all: Vec<_> = lists.iter().flat_map(|x| x.0.clone()).collect();
        all.sort();
        all.dedup();
        let again = Play::new(&w, p.arc(0, p.t), b"approved", r.name(18), &[(r.name(18), r.name(18))]);
        let refused = w.parties[p.t - 1].sign(None, &again.out);
        let short: usize =
            (0..2).map(|i| signed(&mut w, &r, 18 + 3 * i, b"approved by fewer", 1 << (p.t - 1)).1).sum();
        [
            format!(
                "hosts that approve again at each reported miss: {} signatures on one message from six lists",
                all.len()
            ),
            format!(
                "the most releases of one list: {}; a further List at a host that gives no approval is {}",
                lists.iter().map(|x| x.1).max().unwrap(),
                word(&refused)
            ),
            format!("with zeros in the place of one honest signer {short} responses open in two lists"),
        ]
        .map(|x| format!("{}: {x}", named(p)))
    };
    outcome("duties-approvals", &each(&both(&[(3, 4, 1), (5, 7, 2)]), play).concat());
}

/// The coordinator holds a signature back unless its first byte is even, and asks for a new approval.
#[test]
fn a_coordinator_biases_the_bytes_of_signatures() {
    let play = |p: &Profile| {
        let (mut w, mut lists, mut even, mut first) = (copies::generated(p), 0, 0, 0);
        let mut stock = (batch(&mut w, order(p, 36, 0)), 0);
        for message in 0..12u8 {
            let mut seen = 0;
            while even == message {
                if stock.1 == 36 {
                    stock = (batch(&mut w, order(p, 36, 0)), 0);
                }
                if let Some(x) = signed(&mut w, &stock.0, stock.1, &[message], 0).0.first() {
                    (even, first, seen) =
                        (even + 1 - x[0] % 2, first + (seen == 0 && x[0] % 2 == 0) as u8, seen + 1);
                }
                (lists, stock.1) = (lists + 1, stock.1 + 3);
            }
        }
        format!(
            "{}: {even} published signatures with an even first byte take {lists} approved lists; the first signature has one on {first} of the 12 messages",
            named(p)
        )
    };
    outcome("duties-bias", &each(&both(&[(3, 4, 1)]), play));
}

/// How lists end after holder 0 has changed these bytes of its Commit for each attempt, or a byte of its locked point.
/// An attempt with no such bytes is left out.
fn spoiled(p: &Profile, bytes: Option<&dyn Fn(usize) -> Vec<usize>>, point: bool) -> String {
    let mut w = copies::generated(p);
    let lie = |round: usize, sent: &mut Vec<Vec<u8>>| {
        for a in (0..8).filter(|_| round == usize::MAX) {
            bytes.iter().flat_map(|at| at(a)).for_each(|i| sent[0][i] ^= 1);
        }
    };
    let r = try_batch(&mut w, order(p, 8, 0), &|j| fixed("noise", j as u64), &lie).unwrap();
    let (table, mut lists, mut opened, mut signed) = (view::offsets(w.parties[0].group()), 0, 0, 0);
    for a in (0..8).filter(|&a| bytes.is_none_or(|at| !at(a).is_empty())) {
        let mut play = Play::new(&w, p.arc(0, p.t), b"approved", r.name(a), &[(r.name(a), r.name(a))]);
        play.round(&mut w).unwrap();
        if p.form == Form::Three {
            play.go(&mut w, 1).unwrap();
        }
        play.step(&w, (p.form == Form::Two) as usize, &play.reply.clone());
        (0..p.t).for_each(|rank| play.hand(&mut w, rank).unwrap());
        let answer = play.answers[0].as_mut().unwrap();
        let last = answer.len() - 9;
        answer[last] ^= 16 * point as u8;
        play.read(&w);
        let (g, picked, z) =
            (w.parties[0].group(), pick(&w, &table, &play, 0).unwrap(), play.opened[0].1.as_ref());
        signed += z.is_some_and(|z| signature(g, b"approved", &picked, z).is_some()) as usize;
        (lists, opened) = (lists + 1, opened + z.is_some() as usize);
        w.parties.iter_mut().for_each(Party::withdraw);
    }
    format!("{opened} short responses and {signed} signatures from {lists} lists")
}

/// No honest holder refuses a message of the lists, so only the coordinator sees that they fail.
#[test]
fn one_cheater_spoils_batches_and_lists() {
    let play = |p: &Profile| {
        let fails = |c: usize| {
            let lie = |round: usize, sent: &mut Vec<Vec<u8>>| {
                sent[c].iter_mut().take((round == 3) as usize).for_each(|x| *x ^= 1)
            };
            try_batch(&mut copies::generated(p), order(p, 1, 0), &|_| [0; 48], &lie).err().unwrap()
        };
        let alike = (0..p.n).filter(|&c| fails(c) == vec![Some(Abort::Test); p.n]).count();
        let before = |a: usize| (0..a).map(|b| commit::sent_bytes(p, b, 0)).sum::<usize>();
        let digits = |a: usize| (before(a + 1) - 70..before(a + 1) - 6).collect();
        let mut out = vec![
            format!(
                "a false bit fails a batch, with Test at all holders, from {alike} of {} places of the cheater",
                p.n
            ),
            format!("honest: {}", spoiled(p, None, false)),
            format!("false digits of w: {}", spoiled(p, Some(&digits), false)),
            format!("a false point: {}", spoiled(p, None, true)),
        ];
        if p.form == Form::Two {
            // A garbler sends its first tables first, and the terms of the rows come last.
            let start = |a: usize| before(8) + (0..a).map(|b| garble::sent_bytes(p, 0, b, 0)).sum::<usize>();
            let count = |a: usize| {
                (p.garblers(0, a) & 1) as usize * p.primes().iter().map(|x| *x as usize - 1).sum::<usize>()
            };
            let tables = |a: usize| (0..count(a)).map(|i| start(a) + PACKED * i).collect();
            let len = |a: usize| (p.row_panel(0, a) & 1) as usize * 32 * p.cells() * (p.f + 1);
            out.push(format!("false tables: {}", spoiled(p, Some(&tables), false)));
            out.push(format!(
                "false rows: {}",
                spoiled(p, Some(&|a| (start(a + 1) - len(a)..start(a + 1)).collect()), false)
            ));
        }
        out.iter().map(|x| format!("{}: {x}", named(p))).collect::<Vec<_>>()
    };
    outcome("duties-spoiled", &each(&both(&[(3, 4, 1), (5, 7, 2)]), play).concat());
}

#[test]
fn a_stall_spends_a_list_and_a_lost_preparer_ends_the_key() {
    let play = |p: &Profile| {
        let mut w = copies::generated(p);
        let r = batch(&mut w, order(p, 36, 0));
        let of = |from: usize, count: usize| {
            (from..from + count).map(|a| (r.name(a), r.name(a))).collect::<Vec<_>>()
        };
        // Holder 0 stays silent after the coin, and the honest signers time out.
        let (held, mut play) =
            (w.parties[1].held()[0], Play::new(&w, p.arc(0, p.t), b"approved", r.name(0), &of(0, 16)));
        play.round(&mut w).unwrap();
        play.step(&w, 3, &play.reply.clone());
        (1..p.t).for_each(|rank| play.hand(&mut w, rank).unwrap());
        w.parties.iter_mut().for_each(Party::withdraw);
        let (spent, signers) = (held - w.parties[1].held()[0], p.arc(1, p.t));
        let again = Play::new(&w, signers, b"approved", r.name(1), &of(0, 16)).hand(&mut w, 0);
        // After a pass the first signer times out, and the others get the showing.
        let mut play = Play::new(&w, signers, b"approved", r.name(16), &of(16, 16));
        play.round(&mut w).unwrap();
        while play.passed().is_none() {
            play.go(&mut w, 1).unwrap();
        }
        let at = play.passed().unwrap();
        w.parties[1].withdraw();
        (1..p.t).for_each(|rank| drop(w.parties[1 + rank].sign(None, &play.show(at, rank)).unwrap()));
        let left = [2, 1].map(|j| w.parties[j].held()[0] - 4);
        let mut next = Play::new(&w, signers, b"approved", r.name(17), &[(r.name(31), r.name(31))]);
        let next = [1, 0].map(|rank| word(&next.hand(&mut w, rank)));
        w.parties.iter_mut().for_each(Party::withdraw);
        // Holder 0 is lost. The others sign on the stock, and make no batch without it.
        let passes = |a| list(&mut w, signers, b"approved", r.name(a), &of(a, 1))?.passed();
        let last = (32..36).filter_map(passes).count();
        let mut ask = |preparers: Set| {
            let mut request = Request { preparers, ..Request::decode(&r.request).unwrap() };
            let bytes = fixed("salt", preparers as u64);
            let salt = |j: usize| w.parties[j].salt(&bytes, &[]).unwrap().try_into().unwrap();
            request.salts = members(preparers).into_iter().map(salt).collect();
            (1..p.n).filter(|&j| w.parties[j].join(&request.encode()).is_ok()).count()
        };
        let (without, with) = (ask(p.all() & !1), ask(p.all()));
        w.parties.iter_mut().for_each(Party::abandon);
        let zeros =
            try_batch(&mut w, order(p, 1, 0), &|_| [0; 48], &|_, sent| sent[0].fill(0)).err().unwrap();
        [
            format!(
                "a stall after the coin spends {spent} attempts, and a new List on them is {}",
                word(&again)
            ),
            format!(
                "after a pass at position {at} of 16 a showing leaves {} attempts and a timeout {}",
                left[0], left[1]
            ),
            format!(
                "a List on a freed attempt is {} after the showing and {} after the timeout",
                next[0], next[1]
            ),
            format!("without holder 0, releases from the last 4 attempts: {last}"),
            format!("{without} others join a request without it, and {with} a request that names it"),
            format!(
                "all others refuse a batch with zeros in the place of its messages: {}",
                zeros[1..].iter().all(|x| *x == Some(Abort::Test))
            ),
        ]
        .map(|x| format!("{}: {x}", named(p)))
    };
    outcome("duties-stall", &each(&both(&[(3, 4, 1), (5, 7, 2)]), play).concat());
}

/// A key generation that ends when the cheater has seen rho and sends nothing more, unless it likes the first byte.
fn first_byte(p: &Profile, (keys, kems): &keys::Listed, run: u64, likes: &dyn Fn(u8) -> bool) -> Option<u8> {
    let mut host = Host::new(p, &keys[0].terms, &keys[0].name).unwrap();
    let start = |j: usize| Keygen::new(p, &keys[j], kems, &fixed("keygen", 32 * run + j as u64)).unwrap();
    let (mut parties, mut sent): (Vec<_>, Vec<_>) = (0..p.n).map(start).unzip();
    for round in 0.. {
        let replies = host.round(&sent).ok()?;
        if parties[0].waits_for_verdict() {
            let end = |(j, x): (usize, Keygen)| x.finish(&keys[j], &replies[j], &[1; 32]).ok();
            return parties
                .into_iter()
                .enumerate()
                .map(end)
                .collect::<Option<Vec<_>>>()
                .map(|x| x[0].group().pk()[0]);
        }
        let (plan, l) = host.layout();
        let at = plan.place_of_public(l.rho);
        if round == plan.round(at) + 1 && !likes(replies[0][plan.reply_at(at, 0).start]) {
            return None;
        }
        sent = (0..p.n).map(|j| parties[j].step(&keys[j], &replies[j]).ok()).collect::<Option<_>>()?;
    }
    None
}

#[test]
fn a_cheater_that_has_seen_rho_stops_the_run() {
    let play = |&cell: &Cell| {
        let p = row(Form::Three, cell);
        let on = common::listed(&p, Long::Aes, Seeds::Fixed("duties"));
        let keys = |likes: &dyn Fn(u8) -> bool| {
            let all: Vec<_> = (0..24).filter_map(|run| first_byte(&p, &on, run, likes)).collect();
            format!("{} keys, {} with two zero bits", all.len(), all.iter().filter(|x| *x & 3 == 0).count())
        };
        format!(
            "{}: under a bound of 24 runs a cheater that stops gets {}; with no stop {}",
            named(&p),
            keys(&|x| x & 3 == 0),
            keys(&|_| true)
        )
    };
    outcome("duties-rho", &each(&[(3, 3, 1), (3, 4, 1)], play));
}

//! The attacks of Table 3 in proofs/adaptive-seed.md on the phase that makes Varve keys, on a log that is not taken as
//! timely. Honest members run the calls of the crates. The adversary runs the log and the parties that each play names.
#[path = "shared/adaptive.rs"]
mod adaptive;
#[path = "../../../varve-keys/tests/common/mod.rs"]
mod common;
#[path = "shared/rules.rs"]
mod shared;

use adaptive::*;
use attacks_varve_freshet::outcome;
use common::{Draft, With, World, bump, prepare};
use shared::*;
use varve::deal::{Frame, ROWS, Sharing, coins};
use varve::hash::{self, DIGEST, Digest};
use varve::lab::put_tails;
use varve::session::phase_seed;
use varve::setup::{COIN, TAIL, WIDTH};
use varve::source::Source;
use varve::{Table, field, log, open};
use varve_keys::ring::{self, VECTOR};
use varve_keys::secret::{self, DIGITS, SQUARES};
use varve_keys::{End, Keys, Member, Step};
use zeroize::Zeroizing;

/// Posts with their senders. A sender may have several.
type Entries = Vec<(u16, Vec<u8>)>;

fn entries(posts: &Posts) -> Entries {
    (1..).zip(posts.clone()).filter(|(_, post)| !post.is_empty()).collect()
}

fn deliver(list: &Entries, reader: u16) -> Vec<u8> {
    let mut out = Vec::new();
    for (sender, reply) in list {
        let (signed, part) = log::cut(reply, reader).unwrap();
        log::entry(*sender, &reply[signed.from..signed.to], &reply[part.from..part.to], &mut out);
    }
    out
}

/// These members read what is shown to each. One that cannot go on posts nothing.
fn step(w: &World, members: &mut [Member], who: &[u16], shown: impl Fn(u16) -> Entries) -> Posts {
    let next = |(j, m): (u16, &mut Member)| match who.contains(&j) {
        true => m.round(&w.setup, w.of(j), &deliver(&shown(j), j)).unwrap_or_default(),
        false => Vec::new(),
    };
    (1..).zip(members).map(next).collect()
}

fn under_lasting_key(w: &World, d: &Draft) -> (u16, Vec<u8>) {
    (
        d.sender,
        log::seal(w.of(d.sender).signing_key(), d.sender, &d.context, d.step, &d.body, &d.parts, &[0; 32])
            .unwrap(),
    )
}

/// The posts, with those of these drafts in place of their senders'. A corrupt party signs under both of its keys.
fn with(corrupt: &Corrupt, posts: &Posts, drafts: &[Draft]) -> Entries {
    let mut out = entries(&less(posts, &drafts.iter().map(|d| d.sender).collect::<Vec<_>>()));
    out.extend(drafts.iter().flat_map(|d| [(d.sender, corrupt.seal(d)), under_lasting_key(corrupt.0, d)]));
    out
}

/// The points of all values a that the seed of a batch gives to its owner.
fn points_of_a(w: &World, base: &Digest, joins: &Posts, deals: &Posts, seed: &Source) -> Vec<u16> {
    let (n, rows, me) = (w.setup.n, w.setup.n - w.setup.f, seed.owner());
    let listed: Vec<u8> =
        bodies(joins).iter().flat_map(|(j, key)| [&[*j as u8], &key[..]].concat()).collect();
    let len = (SQUARES + DIGITS).div_ceil(rows);
    let uniform = Sharing { degree: w.setup.f, len, zero: false };
    let zeros = Sharing { degree: 2 * w.setup.f, len: SQUARES.div_ceil(rows), zero: true };
    let (members, keys) = bodies(joins).into_iter().unzip();
    let frame = Frame { run: hash::run(base, &listed), n, members, keys, sharings: vec![uniform, zeros] };
    let bound = seed.under(&frame.run);
    let own = frame.deal(me, &[bound.values(4, 0, len), Default::default()], &bound).unwrap().own[0].to_vec();
    let got = |i: u16| received(&frame, i, &deals[i as usize - 1], me, seed).unwrap();
    let points: Vec<_> = span(1, n).into_iter().map(|i| if i == me { own.clone() } else { got(i) }).collect();
    let power =
        |l: usize| span(1, n).iter().map(|&i| (0..l).fold(1, |x, _| field::mul(x, i))).collect::<Vec<_>>();
    (0..rows)
        .flat_map(|l| field::combine(&power(l), &points, &field::first(n), 0, len))
        .take(SQUARES)
        .collect()
}

/// The seed of corrupt party j in this batch.
fn batch_seed(corrupt: &Corrupt, base: &Digest, j: u16) -> Source {
    Source::new(&phase_seed(&corrupt.seed(j), j, &corrupt.0.setup.sid).under(base).key(8, 0), j, base)
}

fn members(w: &World) -> (Table, Vec<Member>) {
    let (table, carried) = prepare(w, &[]);
    let new = |(j, carry): (u16, Option<_>)| Member::new(&w.setup, j, &table, carry.unwrap()).ok().unwrap();
    let all = (1..).zip(carried).map(new).collect();
    (table, all)
}

/// The members from the place "from" on run to the end on their own posts, and erase. It gives the keys and the slices.
fn finish(w: &World, table: &Table, m: &mut [Member], from: usize, mut posts: Posts) -> (Keys, Posts) {
    let (rest, mut slices) = (span(from, m.len()), Posts::new());
    while m[from - 1].posted().0 != Some(Step::Show) {
        posts = step(w, m, &rest, |_| entries(&less(&posts, &span(1, from - 1))));
        if m[from - 1].posted().0 == Some(Step::SpreadKeys) {
            slices = posts.clone();
        }
    }
    let end = m[from - 1].finish(&w.setup, &log::deliver(&posts, from as u16));
    let Ok(End::Keys(made, proof)) = end else { panic!("no keys") };
    assert!(varve_keys::certified(&w.setup, &table.root(), &made.root(), &proof));
    assert!(m[from - 1..].iter().all(Member::erased));
    (made, slices)
}

/// The last f parties are corrupt. One lies to N - 3f readers on the squares, and all show false results to the first
/// parties, for whom the squares do not decode. The others go on, make the key and erase. Then the disks of some of
/// them are read, and the first parties get a void from each key that the adversary holds.
fn void_beside_go(n: usize, failed: usize, reads: usize) -> String {
    let w = world(n);
    let (s, f, all) = (&w.setup, w.setup.f, span(1, n));
    let (table, mut m) = members(&w);
    let (corrupt, first, base) = (Corrupt(&w, span(n - f + 1, n)), span(1, failed), m[0].posted().1);
    let joins = step(&w, &mut m, &all, |_| Entries::new());
    let deals = step(&w, &mut m, &all, |_| entries(&joins));
    let said = step(&w, &mut m, &all, |_| entries(&deals));
    let slices = step(&w, &mut m, &all, |_| entries(&said));
    let counted = m[0].posted().1;
    let mut lie = Draft::of(n as u16, counted, &slices[n - 1]);
    lie.parts[..n - 3 * f].iter_mut().for_each(|part| bump(part, 0));
    let lie = with(&corrupt, &slices, &[lie]);
    let results =
        step(&w, &mut m, &all, |j| if j as usize <= n - 3 * f { lie.clone() } else { entries(&slices) });
    let spoil = |&j: &u16| {
        let mut d = Draft::of(j, counted, &results[j as usize - 1]);
        bump(&mut d.body[DIGEST..], 0);
        d
    };
    let spoiled = with(&corrupt, &results, &corrupt.1.iter().map(spoil).collect::<Vec<_>>());
    let decided =
        step(&w, &mut m, &all, |j| if first.contains(&j) { spoiled.clone() } else { entries(&results) });
    let (rest, made) = (span(failed + 1, n), finish(&w, &table, &mut m, failed + 1, decided.clone()).0);

    let void = |&sender: &u16| Draft {
        sender,
        step: Step::Decide as u8,
        context: base,
        body: vec![],
        parts: vec![],
    };
    let mut voids = with(&corrupt, &less(&decided, &rest), &corrupt.1.iter().map(void).collect::<Vec<_>>());
    voids.extend(span(failed + 1, failed + reads).iter().map(|j| under_lasting_key(&w, &void(j))));
    let later = step(&w, &mut m, &first, |_| voids.clone());
    let shown = |(j, post): (u16, Vec<u8>)| {
        let d = Draft::of(j, base, &post);
        (d.step == Step::Reveal as u8).then(|| Source::new(&d.body.try_into().unwrap(), j, &base))
    };
    let shown: Vec<_> = [entries(&decided), entries(&later)].concat().into_iter().filter_map(shown).collect();
    let (went, count) = (bodies(&decided).iter().filter(|post| post.1.len() == DIGEST).count(), shown.len());
    let seeds = corrupt.1.iter().map(|&j| batch_seed(&corrupt, &base, j)).chain(shown).take(f + 1);
    let (at, rows): (Vec<_>, Vec<_>) =
        seeds.map(|x| (x.owner(), points_of_a(&w, &base, &joins, &deals, &x))).unzip();
    let a = field::through(&at, &rows, SQUARES, 0);
    let squares: Vec<_> = a.iter().map(|&x| field::mul(x, x)).collect();
    let read =
        opens(s, &made, &secret::pack(&secret::secret(&a, &squares, &secret::inverse_roots()).unwrap()));
    format!(
        "N = {n}, corrupt {f}, read later {reads}: goes {went}, seeds shown {count}, sealed message read: {}",
        yes(read)
    )
}

#[test]
fn forged_voids() {
    let play = |n: usize| [0, 1].map(|less| void_beside_go(n, (n - 1) / 3, n - 3 * ((n - 1) / 3) - less));
    outcome("keys-forged-voids", &[4, 5, 7, 10].into_iter().flat_map(play).collect::<Vec<_>>());
}

/// The list whose columns have these values at f + 1 points.
fn list_of(f: usize, columns: &[(u16, &[u8])], len: usize) -> Vec<u16> {
    let width = open::columns(f, len);
    let (xs, rows): (Vec<_>, Vec<_>) =
        columns.iter().take(f + 1).map(|(x, bytes)| (*x, field::unpack(bytes, width).unwrap())).unzip();
    (1..=f as u16 + 1)
        .flat_map(|k| field::through(&xs, &rows, width, field::P as u16 - k))
        .take(len)
        .collect()
}

/// A member's points of t and of the offset, from its slices.
fn key_points(f: usize, slices: &Posts) -> Vec<u16> {
    list_of(f, &(1..).zip(slices.iter().map(|part| &part[..])).collect::<Vec<_>>(), VECTOR + TAIL)
}

/// The x with (A - B) x = y for the matrices of two seeds, as 128 systems of 8 unknowns.
fn solve(a: &[u8], b: &[u8], y: &[u16]) -> Vec<u16> {
    let at = |block: usize, r: usize| 256 * (r / 2) + 2 * block + r % 2;
    let column = |c: usize| {
        let mut unit = vec![0; VECTOR];
        (0..128).for_each(|block| unit[at(block, c)] = 1);
        let mut out = ring::matrix_times(a, &unit);
        field::sub_assign(&mut out, &ring::matrix_times(b, &unit));
        out
    };
    let (columns, mut x) = ((0..8).map(column).collect::<Vec<_>>(), vec![0; VECTOR]);
    for block in 0..128 {
        let row =
            |r: usize| columns.iter().map(|c| &c[..]).chain([y]).map(|c| c[at(block, r)]).collect::<Vec<_>>();
        let mut rows: Vec<_> = (0..8).map(row).collect();
        for c in 0..8 {
            let lead = (c..8).find(|&r| rows[r][c] != 0).unwrap();
            rows.swap(c, lead);
            let pivot: Vec<_> = rows[c].iter().map(|&v| field::mul(v, field::inverse(rows[c][c]))).collect();
            for row in rows.iter_mut() {
                *row = row.iter().zip(&pivot).map(|(&v, &p)| field::sub(v, field::mul(row[c], p))).collect();
            }
            rows[c] = pivot;
        }
        (0..8).for_each(|r| x[at(block, r)] = rows[r][8]);
    }
    x
}

/// The last f parties are corrupt. The first f are held after their points of the digits, and the others make the key
/// and erase. Then one disk is read, and f + 1 keys show the held parties another matrix B. Party 1 posts its point
/// of B s + e beside the known one of A s + e, which gives its point of s.
fn forged_digits(n: usize) -> String {
    let w = world(n);
    let (s, f, all, (table, mut m)) = (&w.setup, w.setup.f, span(1, n), members(&w));
    let (corrupt, first, base) = (Corrupt(&w, span(n - f + 1, n)), span(1, f), m[0].posted().1);
    let mut rounds = vec![Posts::new()];
    while m[0].posted().0 != Some(Step::Digits) {
        rounds.push(step(&w, &mut m, &all, |_| entries(rounds.last().unwrap())));
    }
    let (go, theirs) = (m[0].posted().1, less(&rounds[7], &span(f + 1, n)));
    let (made, spread) = finish(&w, &table, &mut m, f + 1, rounds[7].clone());

    let (digits, own) = ([7; DIGITS], bodies(&theirs));
    let zero = open::packed(&digits);
    let rows = [vec![(0, &zero[..])], borrowed(&own)].concat();
    let body = |j| open::packed(&through(s, &rows, DIGITS, j));
    let point =
        |&j: &u16| Draft { sender: j, step: Step::Digits as u8, context: go, body: body(j), parts: vec![] };
    let mut shown = with(&corrupt, &theirs, &corrupt.1.iter().map(point).collect::<Vec<_>>());
    shown.push(under_lasting_key(&w, &point(&(f as u16 + 1))));
    let later = step(&w, &mut m, &first, |_| shown.clone());
    let start = format!("digits, N = {n}, corrupt {f}, read later 1");
    if later[0].is_empty() {
        return format!("{start}: no second matrix");
    }
    let sent = |j: u16, post: &[u8]| key_points(f, &Draft::of(j, go, post).parts);
    let others = span(f + 1, 2 * f + 1);
    let known: Vec<_> = others.iter().map(|&j| sent(j, &spread[j as usize - 1])).collect();
    let mut gap = field::through(&others, &known, VECTOR, 1);
    field::sub_assign(&mut gap, &sent(1, &later[0]));
    let key = &made.keys[0].as_ref().unwrap().ek;
    let mut found = solve(&key[key.len() - 32..], &secret::matrix_seed(&digits), &gap);
    ring::inverse_ntt(&mut found);
    let results = bodies(&rounds[5]);
    let squares = list_of(f, &results.iter().map(|(j, b)| (*j, &b[DIGEST..])).collect::<Vec<_>>(), SQUARES);
    let held = |&j: &u16| {
        let a = points_of_a(&w, &base, &rounds[1], &rounds[2], &batch_seed(&corrupt, &base, j));
        secret::secret(&a, &squares, &secret::inverse_roots()).unwrap().to_vec()
    };
    let rows: Vec<_> = corrupt.1.iter().map(held).chain([found]).collect();
    let whole = field::through(&[&corrupt.1[..], &[1]].concat(), &rows, VECTOR, 0);
    format!("{start}: second matrix, sealed message read: {}", yes(opens(s, &made, &secret::pack(&whole))))
}

#[test]
fn forged_points_of_the_digits() {
    outcome("keys-forged-digits", &[4, 5, 6, 7, 10].map(forged_digits));
}

#[test]
fn a_split_void() {
    outcome("keys-split-void", &[4, 5, 7, 10].map(|n| void_beside_go(n, 1, 0)));
}

/// Party 1 alone is corrupt, and N = 3f + 1. It shows the last f members a second dealing, whose tail differs but at
/// the f members that follow it. As built these members stop and keep no tails. A host without the rule forms them
/// from the points at hand. The log may drop the slices of the other f members, which lie off the shifted offset.
fn stray_tails(n: usize, kept: bool, dropped: bool) -> String {
    let w = world(n);
    let (s, corrupt, last) = (&w.setup, Corrupt(&w, vec![1]), span(w.setup.t + 1, n));
    let mut main = Branch::new(&w, &span(1, n));
    let joins = main.round(&w, |_| Posts::new());
    let deals = main.round(&w, |_| joins.clone());
    let (frame, at) = (frame_of(s, &joins), s.plan.pad_at(KEYED) + WIDTH);
    let (bound, fresh) = (corrupt.seed(1).under(&frame.run), Source::new(&[5; 32], 1, &frame.run));
    let (mut values, shift) = (values_of(&corrupt, &frame, 1), fresh.values(4, 0, TAIL));
    field::add_assign(&mut values[at..at + TAIL], &shift);
    field::add_assign(&mut values[s.plan.pairs_len() + COIN..], &fresh.values(2, 0, ROWS));
    let streamed = |j: u16| j as usize <= s.f + 1;
    let other = Dealing::new(&frame, 1, values, |j| *coins(if streamed(j) { &bound } else { &fresh }, j));
    let (mut second, body) = (deals.clone(), other.response(&frame, 1, &other.parts));
    second[0] = corrupt.post(1, varve::Step::Deal, frame.run, body, other.parts);
    let mut strays = main.split(&last);
    let said = filled(&main.round(&w, |_| deals.clone()), &strays.round(&w, |_| second.clone()));
    let (signed, files) = (main.end(&w, said.clone()), strays.round(&w, |_| said.clone()));
    for (j, m) in &mut strays.members {
        assert!(m.as_mut().unwrap().round(s, w.of(*j), &log::deliver(&files, *j)).is_err());
    }
    let (table, mut carried) = (main.table(s).unwrap(), carries(n, &mut [&mut main, &mut strays]));
    assert!(main.certified(s, &signed));
    assert!(last.iter().all(|&j| carried[j as usize - 1].as_ref().unwrap().tails().is_empty()));

    let base = &table.head.dealers[..s.t];
    let tails =
        |shares: Vec<Vec<u16>>| Zeroizing::new(field::through(base, &shares, at + TAIL, 0)[at..].to_vec());
    let mut own = corrupt.shares(&frame, &deals, base, 1).unwrap();
    own[0] = other.own;
    put_tails(carried[0].as_mut().unwrap(), tails(own));
    for &j in last.iter().filter(|_| kept) {
        let host = Corrupt(&w, vec![j]);
        let stray = tails(host.shares(&frame, &second, base, j).unwrap());
        put_tails(carried[j as usize - 1].as_mut().unwrap(), stray);
    }
    let (mut seen, step) = (Vec::new(), Step::SpreadKeys as u8);
    let mut log = With::change(|d| {
        seen.extend((d.step == step && d.sender > 1).then(|| (d.sender, d.parts.clone())));
        false
    });
    log.silent = Box::new(|j, at| dropped && at == step && !streamed(j) && !last.contains(&j));
    let made = phase_on(&w, &table, carried, &mut log);
    drop(log);
    let count = |on| if on { s.f } else { 0 };
    let start = format!("N = {n}, stray tails {}, slices dropped {}", count(kept), count(dropped));
    let Some(made) = made else { return format!("{start}: no key is made") };

    let votes = lasting(&w, &span(2, s.t + 1), &table, &list(s, &joins), KEYED);
    let (xs, rows): (Vec<_>, Vec<_>) = votes.into_iter().unzip();
    let value = field::through(&xs, &rows, WIDTH + TAIL, 0);
    let stock = made.keys[0].as_ref().unwrap().released(&value).unwrap();
    let (mut undone, weight) = (stock.clone(), field::weights(base, 0)[0]);
    field::add_assign(&mut undone, &shift.iter().map(|&x| field::mul(weight, x)).collect::<Vec<_>>());
    let (xs, rows): (Vec<_>, Vec<_>) =
        seen.iter().take(s.f + 1).map(|(j, slices)| (*j, key_points(s.f, slices))).unzip();
    let mut sliced = field::through(&xs, &rows, VECTOR + TAIL, 0).split_off(VECTOR);
    field::add_assign(&mut sliced, &value[WIDTH..]);
    let [stock, undone, sliced] = [stock, undone, sliced].map(|y| yes(opens(s, &made, &y)));
    format!(
        "{start}: after T votes a reader opens the message: {stock}, the dealer: {undone}, a reader of slices: {sliced}"
    )
}

#[test]
fn stray_tails_shift_the_offset() {
    let play =
        |n| [(false, false), (false, true), (true, false), (true, true)].map(|(a, b)| stray_tails(n, a, b));
    outcome("keys-stray-tails", &[4, 7, 10].map(play).concat());
}

//! The attacks of Table 3 in proofs/adaptive-seed.md on the session of Varve. Honest members run the calls of the
//! crate. The adversary runs the log and the parties that each play names, and reads all posts. Gains come with no vote.
//! A member that is held in the session hands on what the phase of the keys needs, and its host keeps it alive.
#[path = "shared/adaptive.rs"]
mod adaptive;
#[path = "../../../varve-keys/tests/common/mod.rs"]
mod common;
#[path = "shared/rules.rs"]
mod shared;

use adaptive::*;
use attacks_varve_freshet::outcome;
use common::{Draft, Rng, World};
use shared::*;
use varve::count::COMPLAINT;
use varve::deal::coins;
use varve::ext::{self, CAPSULE};
use varve::hash::{self, DIGEST};
use varve::session::{phase_seed, process_seed};
use varve::setup::{COIN, TAIL, WIDTH};
use varve::{Step, count, field, log, open};

/// The first f dealers are held at the answer step, the others finish and erase, and all make the keys. Then the disk
/// of party f + 1 is read, and it complains to the held dealers under its long-term key. The next f are exposed.
fn late_complaints(n: usize) -> String {
    let w = world(n);
    let (s, f) = (&w.setup, w.setup.f);
    let (read, exposed) = (f as u16 + 1, Corrupt(&w, span(f + 2, 2 * f + 1)));
    let (mut rest, mut held) = (Branch::new(&w, &span(f + 1, n)), Branch::new(&w, &span(1, f)));
    let joins = round(&w, &mut [&mut rest, &mut held], &Posts::new());
    let deals = round(&w, &mut [&mut rest, &mut held], &joins);
    let mut said = round(&w, &mut [&mut rest, &mut held], &deals);
    let signed = rest.end(&w, said.clone());
    let (table, carried) = (rest.table(s).unwrap(), carries(n, &mut [&mut rest, &mut held]));
    assert!(rest.live().all(|m| m.erased()) && rest.certified(s, &signed));
    let made = phase(&w, &table, carried);

    let frame = frame_of(s, &joins);
    let mut body = Draft::of(read, frame.run, &said[f]).body;
    body.chunks_mut(1 + DIGEST).take(f).for_each(|entry| entry[0] = COMPLAINT);
    let key = w.of(read).signing_key();
    said[f] = log::seal(key, read, &frame.run, Step::State as u8, &body, &[], &[0; 32]).unwrap();
    let mut loot = Loot::new(s, &frame, &deals);
    exposed.1.iter().for_each(|&j| loot.seed(&exposed.seed(j)));
    let answers = loot.answers(&held.round(&w, |_| said.clone()));
    let joins = list(s, &joins);
    let points = |u| joined(lasting(&w, &[read], &table, &joins, u), loot.points(&table, u));
    let (gained, message) = (gains(&w, &table, &joins, points), sealed(s, &made, points(KEYED)));
    format!("N = {n}, exposed {f}, read 1: answers {answers}, {gained}, {message}")
}

#[test]
fn late_complaints_to_f_dealers() {
    outcome("varve-late-complaints", &[4, 5, 7, 10].map(late_complaints));
}

/// The first f members are held after their points of the coin, the others finish and erase, and all make the keys.
/// Then one disk is read. Its key and those of the last f parties, which are exposed, show each held member a coin
/// of its own. It differs from the true one in one place, so two check values show 21 values of a pad.
fn late_coins(n: usize) -> String {
    let w = world(n);
    let (s, f, all) = (&w.setup, w.setup.f, span(1, n));
    let (read, exposed, mut rest) = (f as u16 + 1, Corrupt(&w, span(n - f + 1, n)), Branch::new(&w, &all));
    let joins = rest.round(&w, |_| Posts::new());
    let deals = rest.round(&w, |_| joins.clone());
    let points = (0..3).fold(deals.clone(), |posts, _| rest.round(&w, |_| posts.clone()));
    let (context, mut held) = (rest.sent[&(Step::Coin as u8)].0, rest.split(&span(1, f)));
    let signed = rest.end(&w, points.clone());
    let (table, carried) = (rest.table(s).unwrap(), carries(n, &mut [&mut rest, &mut held]));
    assert!(rest.live().all(|m| m.erased()) && rest.certified(s, &signed));
    let made = phase(&w, &table, carried);

    let place = |h: u16| (WIDTH * (h as usize - 1)).min(TAIL);
    let coin = |h: u16| {
        let mut coin = table.head.coin.clone();
        field::add_assign(&mut coin[place(h) + WIDTH - 1..][..1], &[1]);
        coin
    };
    // The log shows which keys sign these posts.
    let theirs = less(&points, &span(f + 1, n));
    let lasting_keys =
        !log::read(n, &s.keys, &context, Step::Coin as u8, 1, &log::deliver(&theirs, 1)).unwrap().is_empty();
    let shown = |h: u16| {
        let (zero, own, mut out) = (open::packed(&coin(h)), bodies(&theirs), theirs.clone());
        let rows = [vec![(0, &zero[..])], borrowed(&own)].concat();
        for &j in exposed.1.iter().chain([&read]) {
            let (key, body) = (w.of(j).signing_key(), open::packed(&through(s, &rows, COIN, j)));
            out[j as usize - 1] = match j == read || lasting_keys {
                true => log::seal(key, j, &context, Step::Coin as u8, &body, &[], &[0; 32]).unwrap(),
                false => exposed.post(j, Step::Coin, context, body, Vec::new()),
            };
        }
        out
    };
    let (spread, frame) = (held.round(&w, shown), frame_of(s, &joins));
    let shares: Vec<_> =
        exposed.1.iter().map(|&j| (j, exposed.shares(&frame, &deals, &all, j).unwrap())).collect();
    let mut found = [1, 2, 3].map(|u| vec![0; s.plan.pad_len(u)]);
    for (h, post) in (1..).zip(&spread).filter(|(_, post)| !post.is_empty()) {
        let own = shares.iter().map(|(j, x)| (*j, slices(s, &all, &all, x, &coin(h))));
        let senders: Vec<_> = own.chain([(h, Draft::of(h, context, post).parts)]).collect();
        let checks = opened(s, &senders, (1..=3).map(|u| table.head.own_len(s, u)).sum());
        for u in (1..=3).filter(|&u| place(h) < s.plan.pad_len(u)) {
            let seen = window(s, &table, (u, place(h)), &coin(h), |j| check_at(s, &table, &checks, u, j));
            let (xs, rows): (Vec<_>, Vec<_>) = seen.into_iter().take(s.t).unzip();
            found[u - 1][place(h)..][..WIDTH].copy_from_slice(&field::through(&xs, &rows, WIDTH, 0));
        }
    }
    let truth = [1, 2, 3].map(|u| truth(&w, &table, &list(s, &joins), u));
    let seed =
        |u: usize| seed_of(&table, u as u64, &found[u - 1]) == seed_of(&table, u as u64, &truth[u - 1]);
    let tail = (WIDTH..WIDTH + TAIL).filter(|&i| found[KEYED - 1][i] == truth[KEYED - 1][i]).count();
    format!(
        "N = {n}, exposed {f}, read 1: further coins {}, seeds {}, values of the tail {tail} of {TAIL}, {}",
        bodies(&spread).len(),
        [1, 2, 3].map(|u| yes(seed(u))).join(" "),
        sealed(s, &made, Points::from([(0, found[KEYED - 1].clone())]))
    )
}

#[test]
fn late_points_of_the_coin() {
    outcome("varve-late-coins", &[4, 5, 6, 7, 10, 35].map(late_coins));
}

/// Some honest parties see another join list than the main one. The log drops their dealings and shows their
/// statements to all.
fn split(
    w: &World,
    corrupt: &[u16],
    all: &Posts,
    main: &Posts,
    misled: &[(u16, Posts)],
    mut rest: Branch,
) -> String {
    let s = &w.setup;
    let names: Vec<_> = misled.iter().map(|m| m.0).collect();
    let mut apart = rest.split(&names);
    let shown = |j: u16| misled.iter().find(|m| m.0 == j).unwrap().1.clone();
    let (deals, own) = (rest.round(w, |_| main.clone()), apart.round(w, shown));
    let theirs = apart.round(w, |j| filled(&deals, &less(&own, &varve::setup::others(all.len(), &[j]))));
    let made: usize = names.iter().map(|&j| complaints(&theirs[j as usize - 1])).sum();
    let said = filled(&rest.round(w, |_| deals.clone()), &theirs);
    let signed = rest.end(w, said);
    let (frame, corrupt) = (frame_of(s, main), Corrupt(w, corrupt.to_vec()));
    let mut loot = Loot::new(s, &frame, &deals);
    corrupt.1.iter().for_each(|&j| loot.seed(&corrupt.seed(j)));
    let answers = rest.posts(Step::Answer).map_or(0, |posts| loot.answers(posts));
    let start = format!("N = {}, misled {}: complaints {made}, answers {answers}", s.n, names.len());
    let Some(table) = rest.table(s) else { return format!("{start}, no table") };
    let carried = carries(s.n, &mut [&mut rest, &mut apart]);
    assert!(rest.certified(s, &signed));
    let message = sealed(s, &phase(w, &table, carried), loot.points(&table, KEYED));
    format!("{start}, {}, {message}", gains(w, &table, &list(s, main), |u| loot.points(&table, u)))
}

/// The first f parties are corrupt. Party N sees a second join of party 1, with another ML-KEM key.
fn split_by_a_key(n: usize) -> String {
    let w = world(n);
    let (corrupt, mut all) = (Corrupt(&w, span(1, w.setup.f)), Branch::new(&w, &span(1, n)));
    let joins = all.round(&w, |_| Posts::new());
    let (mut other, body) = (joins.clone(), Draft::of(1, w.setup.sid, &joins[0]).body);
    let body = [&ext::kem_key(&[9; 64])[..], &body[CAPSULE..]].concat();
    other[0] = corrupt.post(1, Step::Join, w.setup.sid, body, Vec::new());
    format!("another key, {}", split(&w, &corrupt.1, &joins, &joins, &[(n as u16, other)], all))
}

/// The main list lacks some parties, and the list of each misled party lacks as many others. A statement of the crate
/// has one entry for each member, so a complaint is read only where a dealer has the same place in both lists.
fn split_by_members(n: usize, corrupt: &[u16], absent: &[u16], misled: &[(u16, &[u16])]) -> String {
    let w = world(n);
    let mut all = Branch::new(&w, &span(1, n));
    let joins = all.round(&w, |_| Posts::new());
    let lists: Vec<_> = misled.iter().map(|&(j, out)| (j, less(&joins, out))).collect();
    format!("other members, {}", split(&w, corrupt, &joins, &less(&joins, absent), &lists, all))
}

#[test]
fn a_split_join_list() {
    let mut got = [4, 5, 7, 10].map(split_by_a_key).to_vec();
    got.push(split_by_members(4, &[3], &[4], &[(1, &[3])]));
    got.push(split_by_members(7, &[1, 6], &[7], &[(2, &[6])]));
    got.push(split_by_members(10, &[2, 6, 7], &[1, 4], &[(5, &[2, 6])]));
    got.push(split_by_members(11, &[2, 7, 8], &[1, 5], &[(6, &[2, 7])]));
    got.push(split_by_members(12, &[2, 8, 9], &[1, 6], &[(7, &[2, 8])]));
    got.push(split_by_members(13, &[1, 2, 6, 12], &[7, 13], &[(3, &[6, 12])]));
    outcome("varve-split-list", &got);
}

/// All join. The first T - f parties and the last f, which are corrupt, finish while the others are held. Then the
/// first parties lose their marks and start again on new fresh bytes, beside the corrupt and the held ones. The
/// second coin is uniform, so it gives 21 equations on the 226 values of a keyed pad.
fn rejoin(n: usize, restarts: usize) -> String {
    let (w, mut again) = (world(n), world(n));
    let s = &w.setup;
    let (back, corrupt) = (span(1, restarts), span(s.t + 1, n));
    let mut first = Branch::new(&w, &span(1, n));
    let joins = first.round(&w, |_| Posts::new());
    let held = first.split(&span(s.t - s.f + 1, s.t));
    let signed = first.end(&w, joins.clone());
    let table = first.table(s).unwrap();
    assert!(first.certified(s, &signed));
    again.fresh[..restarts].iter_mut().for_each(|bytes| bytes[0] ^= 1);
    let mut second = Branch::new(&again, &[back.clone(), corrupt.clone()].concat());
    let rejoined = filled(&second.round(&again, |_| Posts::new()), &joins);
    second.members.extend(held.members);
    second.end(&again, rejoined);

    let (joins, other) = (list(s, &joins), second.table(s));
    let own = |u| lasting(&w, &corrupt, &table, &joins, u);
    let solved = |b: &varve::Table, u| window(s, &table, (u, 0), &b.head.coin, |j| check_in(s, b, u, j));
    let points = |u| joined(own(u), other.as_ref().map_or(Points::new(), |b| solved(b, u)));
    let voters = [span(restarts + 1, s.t), back].concat();
    let claims =
        |shown: &Points| [points(1), own(1)].map(|p| claim(s, &table, 1, &joined(shown.clone(), p))).to_vec();
    format!(
        "N = {n}, corrupt {}, restarts {restarts}: second coin: {}, {}, votes for seed 1: {}",
        s.f,
        yes(other.is_some()),
        gains(&w, &table, &joins, points),
        votes_needed(&w, &table, &joins, &voters, claims)
    )
}

/// Nobody is corrupt. All finish, lose their marks and run the attempt again. An outsider reads both tables.
fn all_again(n: usize) -> String {
    let (w, mut again) = (world(n), world(n));
    again.fresh.iter_mut().for_each(|bytes| bytes[0] ^= 1);
    let run = |w: &World| {
        let mut all = Branch::new(w, &span(1, n));
        let joins = all.round(w, |_| Posts::new());
        all.end(w, joins.clone());
        (all.table(&w.setup).unwrap(), list(&w.setup, &joins))
    };
    let (s, (table, joins), (other, _)) = (&w.setup, run(&w), run(&again));
    let points = |u| window(s, &table, (u, 0), &other.head.coin, |j| check_in(s, &other, u, j));
    format!("N = {n}, corrupt 0, restarts {n}: {}", gains(&w, &table, &joins, points))
}

#[test]
fn a_party_joins_again() {
    let play = |n: usize| [0, 1].map(|less| rejoin(n, n - 3 * ((n - 1) / 3) - less));
    let some = [4, 5, 7, 10].into_iter().flat_map(play);
    outcome("varve-rejoin", &some.chain([4, 7].map(all_again)).collect::<Vec<_>>());
}

/// Party N alone is corrupt. Under one set of parts, the f parties before it get points of another part of the coin,
/// and a response that fits them. Each side reads the points of the coin that suit it. The two coins differ in their
/// first 21 places alone, so their gap reads the head of each pad.
fn two_responses(n: usize) -> String {
    let w = world(n);
    let (s, me) = (&w.setup, n as u16);
    let (corrupt, mut one) = (Corrupt(&w, vec![me]), Branch::new(&w, &span(1, n)));
    let joins = one.round(&w, |_| Posts::new());
    let mut deals = one.round(&w, |_| joins.clone());
    let (frame, others) = (frame_of(s, &joins), span(s.t, n - 1));
    let (bound, values) = (corrupt.seed(me).under(&frame.run), values_of(&corrupt, &frame, me));
    let mut moved = values.clone();
    field::add_assign(&mut moved[s.plan.pairs_len()..][..WIDTH], &Rng(1).values(WIDTH));
    let [a, b] = [values, moved].map(|zero| Dealing::new(&frame, me, zero, |j| *coins(&bound, j)));
    let part = |j: u16| if others.contains(&j) { &b } else { &a }.parts[j as usize - 1].clone();
    let parts: Posts = (1..=me).map(part).collect();
    let post =
        |d: &Dealing| corrupt.post(me, Step::Deal, frame.run, d.response(&frame, me, &parts), parts.clone());
    deals[n - 1] = post(&a);
    let mut second = deals.clone();
    second[n - 1] = post(&b);

    let mut two = one.split(&others);
    let said = filled(&one.round(&w, |_| deals.clone()), &two.round(&w, |_| second.clone()));
    // These members may stop, so they hand on what the phase needs now, with no tails.
    let apart = carries(n, &mut [&mut two]);
    let echoes = round(&w, &mut [&mut one, &mut two], &said);
    let (points, theirs) = (one.round(&w, |_| echoes.clone()), two.round(&w, |_| echoes.clone()));
    let signed = one.end(&w, points.clone());
    let (table, all) = (one.table(s).unwrap(), span(1, n));
    let carried = carries(n, &mut [&mut one]).into_iter().zip(apart).map(|(a, b)| a.or(b)).collect();
    assert!(one.certified(s, &signed));
    let mut shares = corrupt.shares(&frame, &deals, &all, me).unwrap();
    shares[n - 1] = b.own;
    let mut shown = filled(&theirs, &less(&points, &span(s.f + 1, n)));
    shown[n - 1] =
        corrupt.post(me, Step::Coin, one.sent[&(Step::Coin as u8)].0, coin_point(s, &shares), Vec::new());
    two.round(&w, |_| shown.clone());

    let second = two.posts(Step::Spread).map(|spread| {
        let coin = through(s, &borrowed(&bodies(&less(&shown, &span(1, s.f)))), COIN, 0);
        let sent = |&j: &u16| (j, Draft::of(j, frame.run, &spread[j as usize - 1]).parts);
        let senders: Vec<_> =
            others.iter().map(sent).chain([(me, slices(s, &all, &all, &shares, &coin))]).collect();
        (coin, opened(s, &senders, (1..=3).map(|u| table.head.own_len(s, u)).sum()))
    });
    let joins = list(s, &joins);
    let solved = |(coin, checks): &(Vec<u16>, Vec<u16>), u: usize| {
        window(s, &table, (u, 0), coin, |j| check_at(s, &table, checks, u, j))
    };
    let own = |u| lasting(&w, &[me], &table, &joins, u);
    let points = |u| joined(own(u), second.as_ref().map_or(Points::new(), |found| solved(found, u)));
    let message = sealed(s, &phase(&w, &table, carried), points(KEYED));
    format!(
        "N = {n}, corrupt 1: second coin: {}, {}, {message}",
        yes(second.is_some()),
        gains(&w, &table, &joins, points)
    )
}

#[test]
fn two_responses_under_one_header() {
    outcome("varve-two-responses", &[4, 5, 7, 10].map(two_responses));
}

/// All finish the session and erase. Then k parties are read: their disks, and what they hold for the keys.
fn reads_in_the_phase(n: usize, k: usize) -> String {
    let w = world(n);
    let (s, mut all) = (&w.setup, Branch::new(&w, &span(1, n)));
    let joins = all.round(&w, |_| Posts::new());
    let deals = all.round(&w, |_| joins.clone());
    all.end(&w, deals.clone());
    let (table, frame) = (all.table(s).unwrap(), frame_of(s, &joins));
    assert!(all.live().all(|m| m.erased()));
    let mut loot = Loot::new(s, &frame, &deals);
    carries(n, &mut [&mut all]).iter().take(k).for_each(|carry| loot.seed(carry.as_ref().unwrap().seed()));
    let joins = list(s, &joins);
    let points = |u| joined(lasting(&w, &span(1, k), &table, &joins, u), loot.points(&table, u));
    format!("N = {n}, reads {k}: {}", gains(&w, &table, &joins, points))
}

#[test]
fn one_seed_for_two_phases() {
    let play = |n: usize| [1, 0].map(|more| reads_in_the_phase(n, (n - 1) / 3 + more));
    outcome("varve-phase-seed", &[4, 7, 10].into_iter().flat_map(play).collect::<Vec<_>>());
}

/// The stand-in for a failure of decapsulation, one ciphertext in 1,024. The variant makes these fail.
fn fails(capsule: &[u8]) -> bool {
    let digest = hash::part(capsule);
    digest[0] == 0 && digest[1] < 64
}

/// Fresh bytes of party 1 under which its ciphertext to party N is such a one, with the number of tries.
fn search(w: &World, joins: &Posts) -> ([u8; 32], usize) {
    let (s, last) = (&w.setup, w.setup.n as u16);
    let (tail, key) = (list(s, &less(joins, &[1])), Draft::of(last, s.sid, &joins[s.n - 1]).body);
    let hit = |fresh: &[u8; 32]| {
        let seed = process_seed(w.of(1), 1, fresh, &s.sid);
        let signers = [&seed, &phase_seed(&seed, 1, &s.sid)].map(|x| count::signer(x).unwrap().1).concat();
        let listed = [&[1][..], &ext::kem_key(&count::kem_seed(&seed)), &signers, &tail].concat();
        let m = coins(&seed.under(&hash::run(&s.sid, &listed)), last);
        fails(&ext::encapsulate(&key[..CAPSULE], &m).unwrap().0)
    };
    let bytes = |k: usize| hash::part(&k.to_le_bytes())[..32].try_into().unwrap();
    (1..).map(|k| (bytes(k), k)).find(|(fresh, _)| hit(fresh)).unwrap()
}

/// The first f parties are corrupt, and may fall silent after the echo. Party 1 searches on its fresh bytes, so that
/// it can run the calls of the crate. The crate names nobody, so the play shows what a judge would read, and the cost.
fn failed_capsule(n: usize, silent: bool) -> String {
    let mut w = world(n);
    let (fresh, tries) = search(&w, &Branch::new(&w, &span(1, n)).round(&w, |_| Posts::new()));
    w.fresh[0] = fresh;
    let (s, mut all) = (&w.setup, Branch::new(&w, &span(1, n)));
    let joins = all.round(&w, |_| Posts::new());
    let deals = all.round(&w, |_| joins.clone());
    let said = all.round(&w, |_| deals.clone());
    let mut posts = all.round(&w, |_| said.clone());
    let passed = Loot::new(s, &frame_of(s, &joins), &deals).answers(&posts);
    if all.posts(Step::Echo).is_none() {
        posts = all.round(&w, |_| posts.clone());
    }
    if silent {
        all.split(&span(1, s.f));
    }
    let signed = all.end(&w, posts);
    let fields =
        |t| span(1, n).iter().filter(|&&j| point_of(&w, &t, &list(s, &joins), j, 1).is_some()).count();
    format!(
        "N = {n}, tries {tries}, silent {}: complaints of honest parties {}, answers that pass {passed}, fields {}, table certified: {}",
        if silent { s.f } else { 0 },
        said[s.f..].iter().map(|post| complaints(post)).sum::<usize>(),
        all.table(s).map_or(0, fields),
        yes(all.certified(s, &signed))
    )
}

#[test]
fn a_searched_failure() {
    outcome(
        "varve-failed-capsule",
        &[4, 7].map(|n| [false, true].map(|silent| failed_capsule(n, silent))).concat(),
    );
}

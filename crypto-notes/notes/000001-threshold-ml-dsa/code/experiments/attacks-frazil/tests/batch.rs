//! Batches of Frazil under copies and salts that repeat. Set-up, key generation and batches are those of the crates. A
//! copy is a new process on the stored forms and the old bytes of its salt. The adversary is the coordinator, with its
//! record and the stores of the cheaters. No play but the last takes a message.
#[path = "../../../frazil/tests/common/mod.rs"]
mod common;
mod replay;

use attacks_frazil::{each, forges, outcome};
use common::World;
use common::play::Play;
use frazil::coordinator::entry;
use frazil::items::Order;
use frazil::levers::ADDERS;
use frazil::profile::{Form, Profile};
use frazil::view;
use frazil::{Abort, Party};
use harness::Meter;
use harness::seed::{Seeds, fixed};
use mldsa::ring;
use replay::slots::{all, false_squares, gap_signs, shift};
use replay::*;
use seed_engine::keys::Long;
use seed_engine::program::{Place, members};
use seed_engine::relay::Relay;
use seed_engine::rule::ROUND_VIEW;
use seed_engine::{Set, gr};

const FORMS: [Form; 2] = [Form::Three, Form::Two];
/// The places of both parts of a nonce.
const PLACES: [usize; 2] = [1280, 1536];

fn nonce(short: bool) -> Order {
    Order { attempts: 1, kits: 0, coins: 0, short, turn: 0 }
}

/// How the second view leaves the first.
struct Split<'a> {
    roles: Roles,
    /// The good holders that see the second view alone.
    astray: Set,
    /// Whether the hit holders run again in their old processes, after they have given up the batch.
    same: bool,
    /// The first round with a false reply.
    from: usize,
    /// Whether later replies on the second view are sums on this view, for which its good holders wait.
    waits: bool,
    /// The change of the messages of a round before they are added up for the second view.
    bend: &'a dyn Fn(&World, &Record, usize, &mut Messages),
}

/// The coordinator leads a batch of one nonce on two views. It gives what opened on both up to e_u, or the view that
/// lacks a sender.
fn split(w: &mut World, order: Order, s: Split) -> Result<(Record, [Relay; 2]), &'static str> {
    let mut x = begin(w, order, 0);
    let (last, mut bent) = (x.round(x.layout.nonces[0].shown), Vec::new());
    let [mut first, mut second] = [(); 2].map(|_| Relay::new(x.plan.clone(), &x.rid));
    let step = |w: &mut World, who: Set, replies: &Messages| -> Vec<(usize, Vec<u8>)> {
        members(who).into_iter().map(|j| (j, w.parties[j].step(&replies[j]).unwrap())).collect()
    };
    let mut aside = Vec::new();
    for r in 0..=last {
        x.replies.push(first.round(&x.sent[r]).unwrap());
        if r < last && (r <= s.from || !s.waits) {
            let mut other = x.sent[r].clone();
            (s.bend)(w, &x, r, &mut other);
            bent.push(second.round(&other).unwrap());
        }
        if r < last {
            let away = s.astray * (r >= s.from) as Set;
            let on = step(w, w.p.all() & !away, &x.replies[r]);
            aside = if s.waits { aside } else { step(w, away, &bent[r]) };
            x.sent.push(all(&w.p, &x.plan, r + 1, on).ok_or("the first view lacks a sender")?);
        }
    }
    for j in members(s.roles.both()) {
        let mut party = copy(w, j, 0);
        if s.same && s.roles.hit >> j & 1 == 1 {
            core::mem::swap(&mut party, &mut w.parties[j]);
            party.abandon();
            // A party refuses the bytes of its newest salt, so other bytes come between.
            party.salt(&[7; 64], &[]).unwrap();
        }
        x.join(w, &mut party, j).unwrap();
        w.parties[j] = party;
    }
    for r in 0..last {
        let mut on = step(w, s.roles.both() | (s.astray * (s.waits && r >= s.from) as Set), &bent[r]);
        if r + 1 == bent.len() {
            on.append(&mut aside);
            let mut other = all(&w.p, &x.plan, r + 1, on).ok_or("the second view lacks a sender")?;
            (s.bend)(w, &x, r + 1, &mut other);
            bent.push(second.round(&other).unwrap());
        }
    }
    Ok((x, [first, second]))
}

fn squares(w: &World, x: &Record, r: usize, sent: &mut Messages) {
    if r == 1 {
        let square = x.layout.nonces[0].lifts[0][0].square.unwrap();
        false_squares(&w.p, &x.plan, (square, &x.public(square, w.p.ring(0))), sent);
    }
}

/// Whether e_u on both views gives the key.
fn key(p: Profile, short: bool, roles: Roles, astray: Set, same: bool) -> &'static str {
    let mut w = generated(&p);
    let s = Split { roles, astray, same, from: 1, waits: false, bend: &squares };
    let (x, [first, second]) = match split(&mut w, nonce(short), s) {
        Ok(both) => both,
        Err(why) => return why,
    };
    let shown = x.layout.nonces[0].shown;
    word(gap_signs(w.parties[0].group(), first.public_wide(shown), second.public_wide(shown)))
}

fn word(found: bool) -> &'static str {
    if found { "the key" } else { "no key" }
}

/// The first f holders cheat, the next one is hit, and the last f see the second view.
fn one_hit(&(form, cell, short): &(Form, Cell, bool)) -> String {
    let p = row(form, cell);
    let (cheaters, astray, circuits) =
        (p.arc(0, p.f), p.arc(2 * p.f + 1, p.f), if short { "short" } else { "deep" });
    let play = |hit, same| key(p, short, Roles { cheaters, hit }, astray, same);
    format!(
        "{}, {circuits} circuits, f cheaters, one resumption, no message: a copy gives {}, and a salt that repeats later gives {}. \
         Control, no hit: {}",
        name(&p),
        play(1 << p.f, false),
        play(1 << p.f, true),
        play(0, false)
    )
}

fn settings(cells: &[Cell]) -> Vec<(Form, Cell, bool)> {
    cells.iter().flat_map(|&c| FORMS.map(|form| [(form, c, true), (form, c, false)])).flatten().collect()
}

#[test]
fn on_slots_one_hit_opens_e_u_twice() {
    outcome("batch-slots", &each(&settings(&[(3, 4, 1), (5, 7, 2), (7, 10, 3), (9, 13, 4)]), one_hit));
}

/// Each set of f cheaters. Its number picks the hit holder.
fn sets(cell: Cell) -> String {
    let p = row(Form::Three, cell);
    let all: Vec<Set> = (0..1 << p.n).filter(|s: &Set| s.count_ones() as usize == p.f).collect();
    let play = |&(i, cheaters): &(usize, Set)| {
        let mut honest = members(p.all() & !cheaters);
        honest.rotate_left(i % (p.n - p.f));
        key(p, true, Roles { cheaters, hit: 1 << honest[0] }, set(&honest[1..=p.f]), true)
    };
    let ends = each(&all.iter().copied().enumerate().collect::<Vec<_>>(), play);
    let won = ends.iter().filter(|x| **x == word(true)).count();
    format!(
        "{}: one salt that repeats gives the key beside {won} of {} sets of cheaters",
        name(&p),
        all.len()
    )
}

#[test]
fn each_set_of_cheaters_serves() {
    outcome("batch-sets", &[sets((3, 4, 1)), sets((5, 7, 2))]);
}

#[test]
#[ignore = "five minutes on four cores"]
fn each_set_among_10_and_13() {
    outcome("batch-sets-more", &[sets((7, 10, 3)), sets((9, 13, 4))]);
}

/// The first f holders cheat, the next ones are hit, and the last ones see the second view.
fn fewer(&(form, cell, short): &(Form, Cell, bool)) -> String {
    let p = row(form, cell);
    let (f, hits) = (p.f, 3 * p.f + 2 - p.n);
    let play = |&(hit, astray): &(usize, usize)| {
        key(p, short, Roles { cheaters: p.arc(0, f), hit: p.arc(f, hit) }, p.arc(p.n - astray, astray), true)
    };
    let few = f + 1 - hits;
    let ends = each(&[(hits, few), (hits - 1, few), (hits - 1, few + 1)], play);
    format!(
        "{}, {} circuits, f cheaters: {hits} hits give {}. Controls, one hit fewer with {few} or {} good holders on the \
         second view: {}, or {}",
        name(&p),
        if short { "short" } else { "deep" },
        ends[0],
        few + 1,
        ends[1],
        ends[2]
    )
}

#[test]
fn among_six_two_hits_serve() {
    outcome("batch-fewer", &each(&settings(&[(5, 6, 2)]), fewer));
}

#[test]
#[ignore = "four minutes on four cores"]
fn among_19_seven_hits_serve() {
    outcome("batch-fewer-more", &[fewer(&(Form::Three, (17, 19, 8), true))]);
}

/// No slots, f cheaters, f copies and one good holder. After an honest batch the copies run five times more, each time on
/// one false square. The change of the term of a copy for e_u, less its pads, is its change of one place times its points
/// of one polynomial of the key. The sum over the copies holds no pads but those with the good holder.
fn beside_one_good(p: Profile, rules: u64) -> bool {
    let mut w = generated(&p);
    let x = record(&mut w, nonce(true), rules);
    let (e, l, bits) = (p.small(), &x.layout.nonces[0], p.ring(0));
    let (roles, last) = (Roles { cheaters: p.arc(0, p.f), hit: p.arc(p.f, p.f) }, x.round(l.shown));
    let (square, at) = (l.lifts[0][0].square.unwrap(), x.plan.place_of_public(l.shown));
    let element = |planes: &[u64], lane: usize| -> gr::Element {
        core::array::from_fn(|c| if c < e.m { planes[2816 * c + lane] } else { 0 })
    };
    // The point of holder j, from a value and the points of the cheaters.
    let point = |j: usize, value: i64, of: &[gr::Element]| {
        let own = gr::phi(e, roles.cheaters, j as u8 + 1, 0).map(|v| v.wrapping_mul(-value as u64));
        let less = |s, (c, y)| gr::sub(&s, &gr::mul(e, &toward(&p, roles, c, j), y));
        gr::sub(&gr::lift(0), &members(roles.cheaters).into_iter().zip(of).fold(own, less))
    };
    let polynomial = |y: usize| -> Option<Vec<i64>> {
        let view = |to: usize, bent: bool| {
            let (mut replies, mut v) = (x.to(to, last), x.public(square, bits));
            v[256 * y] = if bent { moved_square(v[256 * y], 2, bits) } else { v[256 * y] };
            put(&mut replies[1], &x.plan, (square, to), &v[..1280], bits);
            replies
        };
        let mut gap = [0u64; 256];
        for j in members(roles.hit) {
            let term =
                |sent: &[u8], bent| x.unpadded(&w, (at, j), (sent, &view(j, bent)), roles.cheaters, bits);
            let (new, old) = (term(&x.resume(&w, j, &view(j, true)), true), term(&x.sent[last][j], false));
            (0..256).for_each(|i| gap[i] = gap[i].wrapping_add(new[i].wrapping_sub(old[i])));
        }
        let place = |c, bent| x.inside(&w, c, &view(c, bent), |run, _| element(run.wide(l.x), 256 * y));
        let moved: Vec<_> =
            members(roles.cheaters).into_iter().map(|c| gr::sub(&place(c, true), &place(c, false))).collect();
        let under = |change: i64| -> Option<Vec<i64>> {
            let by = |j| (j, gr::mul(e, &gr::lagrange(e, p.all(), j, 0), &point(j, change, &moved)));
            let by: Vec<_> = members(roles.hit).into_iter().map(by).collect();
            let coefficient = |b: usize| {
                let of = |c: usize| element(&w.parties[c].secrets().0.points().1[0], 256 * y + b);
                let known: Vec<_> = members(roles.cheaters).into_iter().map(of).collect();
                let sum = |s| {
                    by.iter()
                        .fold(0u64, |t, (j, by)| t.wrapping_add(gr::mul(e, by, &point(*j, s, &known))[0]))
                };
                let (zero, step) = (sum(0), sum(1).wrapping_sub(sum(0)));
                let want = if b == 0 { gap[0] } else { gap[256 - b].wrapping_neg() };
                (-4..=4).find(|&s: &i64| {
                    (zero.wrapping_add(step.wrapping_mul(s as u64)) ^ want) & gr::mask(bits) == 0
                })
            };
            (0..256).map(coefficient).collect()
        };
        under(2).or_else(|| under(-2))
    };
    let found: Option<Vec<Vec<i64>>> = (0..5).map(polynomial).collect();
    let g = w.parties[0].group();
    found.is_some_and(|s| {
        forges(g.pk(), g.t(), &s.concat().into_iter().map(ring::reduce_signed).collect::<Vec<_>>())
    })
}

#[test]
fn if_all_are_hit_e_u_opens_twice_with_no_slots_too() {
    let play = |&(form, cell): &(Form, Cell)| {
        let p = row(form, cell);
        let hit = key(p, true, Roles { cheaters: 0, hit: p.all() }, 0, true);
        let mut line = format!("{}: all salts repeat once, no cheater: {hit}", name(&p));
        if p.slots == 1 {
            let [good, twin] = [0, ROUND_VIEW].map(|rules| word(beside_one_good(p, rules)));
            line += &format!(
                ". Control, f cheaters and f copies beside one good holder: {good}. Its twin, on pads that read no \
                 view: {twin}"
            );
        }
        line
    };
    let cells = [(3, 3, 1), (5, 5, 2), (9, 9, 4), (3, 4, 1), (5, 7, 2)];
    outcome("batch-all-hit", &each(&cells.map(|c| FORMS.map(|form| (form, c))).concat(), play));
}

/// With adders on pieces: the round that keeps the bits of the magnitudes of part a, and these places.
fn magnitudes(x: &Record, a: usize) -> (usize, Vec<Place>) {
    let r = x.round(x.layout.nonces[0].added[a].shown[0]) - 1;
    let of_part = |at: &Place| 8 * x.plan.reply_at(*at, 0).len() == PLACES[a];
    let places: Vec<_> = x.plan.places_in(r).into_iter().filter(of_part).collect();
    assert_eq!(places.len(), 4 + a);
    (r, places)
}

/// All bits of all magnitudes are flipped.
fn flips(w: &World, x: &Record, r: usize, sent: &mut Messages) {
    for (a, at) in (0..2).flat_map(|a| magnitudes(x, a).1.into_iter().map(move |at| (a, at))) {
        if x.plan.round(at) == r {
            let by: Vec<_> = (0..PLACES[a]).map(|lane| (lane, 1)).collect();
            shift(&w.p, &x.plan, (at, 8 * x.plan.reply_at(at, 0).start), &by, 1, sent);
        }
    }
}

/// The opened sums of both views differ as the two nonces do, which gives the bits of each place up to its sign. It counts
/// the places of the nonce that show, and those that show if the second view is that of a batch on new salts.
fn opened_twice(p: Profile, roles: Roles, astray: Set) -> String {
    let mut w = generated(&p);
    let from = {
        let x = begin(&mut generated(&p), nonce(false), 0);
        magnitudes(&x, 0).0.min(magnitudes(&x, 1).0)
    };
    let mut batch = || {
        w.parties.iter_mut().for_each(Party::abandon);
        w.coordinator.fail();
        split(&mut w, nonce(false), Split { roles, astray, same: true, from, waits: true, bend: &flips })
            .unwrap()
    };
    let ((x, [first, second]), (_, [_, other])) = (batch(), batch());
    let count = |second: &Relay| {
        let place = |(a, lane): (usize, usize)| {
            let (width, shown) = (4 + a, &x.layout.nonces[0].added[a].shown);
            let bit = |v: &Relay, c: usize| (v.public_bits(shown[c])[lane / 64] >> (lane % 64) & 1) as i64;
            let gap: i64 = (0..=width).map(|c| (bit(&first, c) - bit(second, c)) << c).sum();
            let low = (gap + (1 << width) - 1).rem_euclid(2 << width) / 2;
            (if low < 1 << (width - 1) { low } else { low + 1 - (1 << width) }) << a
        };
        let found: Vec<_> = (0..2).flat_map(|a| (0..PLACES[a]).map(move |i| (a, i))).map(place).collect();
        open::right(&w, &x, &found)
    };
    format!(
        "{} of 2816 places of the nonce show. Control, new salts: {}, where chance gives about 150",
        count(&second),
        count(&other)
    )
}

#[test]
fn adders_open_two_nonces_on_the_same_pieces() {
    let play = |&form: &Form| {
        let [three, four] = [(3, 3, 1), (3, 4, 1)].map(|c| row(form, c).with_levers(ADDERS));
        let (all, one) = (Roles { cheaters: 0, hit: 0b111 }, Roles { cheaters: 1, hit: 0b10 });
        [
            format!("{}, adders, all salts repeat once: {}", name(&three), opened_twice(three, all, 0)),
            format!(
                "{}, adders, a cheater and one repeated salt: {}",
                name(&four),
                opened_twice(four, one, 0b1000)
            ),
        ]
    };
    outcome("batch-adders", &each(&FORMS, play).concat());
}

/// Holder j draws a salt from these bytes and is led through the recorded batch. It gives its Commit.
fn once_more(
    x: &mut Party,
    (request, replies): (&[u8], &[Messages]),
    j: usize,
    bytes: &[u8; 64],
) -> Result<Vec<u8>, Abort> {
    let (last, rest) = replies.split_last().unwrap();
    x.salt(bytes, &[])?;
    x.join(request)?;
    rest.iter().try_for_each(|to| x.step(&to[j]).map(drop))?;
    x.verdict(&fixed("new noise", 0), &last[j])
}

#[test]
fn a_repeated_salt_brings_a_dropped_batch_back() {
    let play = |&(form, cell): &(Form, Cell)| {
        let (p, seeds) = (row(form, cell), Seeds::Fixed("again"));
        let mut w = World::with_no_dealer(&mut Meter::new(p.n), &p, Long::Aes, seeds);
        let order =
            Order { attempts: 2, kits: 2 * (form == Form::Three) as usize, coins: 2, short: true, turn: 0 };
        let asks = w.coordinator.ask();
        let salts: Messages =
            (0..p.n).map(|j| w.parties[j].salt(&seeds.get("salt", j, 1), &asks[j]).unwrap()).collect();
        let request = w.coordinator.request(&order, &salts).unwrap();
        let mut sent: Messages = w.parties.iter_mut().map(|x| x.join(&request).unwrap()).collect();
        let mut replies = Vec::new();
        loop {
            let (to, last) = w.coordinator.batch(&sent).unwrap();
            let next = |j: usize| {
                if last { w.parties[j].verdict(&[j as u8; 48], &to[j]) } else { w.parties[j].step(&to[j]) }
            };
            sent = (0..p.n).map(next).map(Result::unwrap).collect();
            replies.push(to);
            if last {
                break;
            }
        }
        let shown = w.coordinator.committed(&sent).unwrap();
        w.parties.iter_mut().for_each(|x| x.take(&shown).unwrap_or(()));
        // One list spends an attempt.
        let (j, signers) = (1, w.signers(0));
        let mut list = Play::fresh(&mut w, signers, b"approved", 1);
        list.round(&mut w).unwrap();
        list.go(&mut w, 1).unwrap();
        if form == Form::Three {
            list.go(&mut w, 0).unwrap();
        }
        let (old, party, (attempt, kit)) = (seeds.get("salt", j, 1), &mut w.parties[j], list.positions[0]);
        let end = |x: Result<Vec<u8>, Abort>| match x {
            Ok(commit) if commit == sent[j] => "passes with the old Commit",
            Ok(_) => "passes with a new Commit",
            Err(Abort::Used) => "refuses a batch that it holds",
            Err(Abort::Order) => "refuses the request",
            Err(_) => "stops",
        };
        let free = |x: &Party| if x.free(&attempt, &kit)[0] { "free" } else { "not free" };
        // A party refuses the bytes of its newest salt, so other bytes come between.
        assert!(party.salt(&old, &[]) == Err(Abort::Used) && party.salt(&[7; 64], &[]).is_ok());
        let (spent, first) = (free(party), end(once_more(party, (&request, &replies), j, &old)));
        if !w.p.signs(j) {
            let fresh = end(once_more(party, (&request, &replies), j, &[8; 64]));
            return format!(
                "{}, a helper of fixed signers on degree 3: on the old bytes it {first}, and on new bytes it {fresh}",
                name(&p)
            );
        }
        party.salt(&[9; 64], &entry(view::SPEND, &list.coin, &[&[3]])).unwrap();
        let fresh = end(once_more(party, (&request, &replies), j, &[8; 64]));
        let second = end(once_more(party, (&request, &replies), j, &old));
        party.take(&shown).unwrap();
        format!(
            "{}, a signer: after a list its attempt is {spent}, and on the old bytes it {first}. After one Spend, on new \
             bytes it {fresh}, on the old bytes it {second}, and the attempt is {}",
            name(&p),
            free(party)
        )
    };
    outcome(
        "batch-dropped",
        &each(&[(3, 3, 1), (3, 4, 1), (5, 9, 3)].map(|c| FORMS.map(|form| (form, c))).concat(), play),
    );
}

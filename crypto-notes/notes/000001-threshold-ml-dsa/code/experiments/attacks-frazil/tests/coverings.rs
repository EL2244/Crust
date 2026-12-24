//! Frazil on coverings: stores that are read beside the record of the coordinator, and stores that are torn. Set-ups, key
//! generation and moves are real runs, unless a play says otherwise.
#[path = "../../../frazil/tests/common/mod.rs"]
mod common;
mod covering;

use attacks_frazil::{each, forges, outcome, solve};
use common::play::Play;
use common::{World, keys, schedule};
use covering::{Key, Messages, SEEDS, gain, rounds, run};
use frazil::fixed::{Host, Moved, Mover};
use frazil::items::Order;
use frazil::key::Share;
use frazil::profile::{Form, Profile};
use frazil::{Coordinator, Party, families, lab, view};
use harness::Meter;
use mldsa::{Q, ring};
use seed_engine::family::Family;
use seed_engine::hash::{self, Digest};
use seed_engine::keys::{Keys, Long, Terms, sets};
use seed_engine::name::Request;
use seed_engine::pieces::Pieces;
use seed_engine::program::members;
use seed_engine::setup::{self, Setup};
use seed_engine::{Set, fq, wire};
use std::collections::BTreeMap;

fn count(all: &[Set], works: impl Fn(Set) -> bool) -> String {
    format!("{} of {}", all.iter().filter(|s| works(**s)).count(), all.len())
}

/// As built each pair lies on a line of the covering, whose seed it lacks.
#[test]
fn holders_in_no_member_read_the_key_generation() {
    let play = |&(t, form): &(usize, Form)| match Key::new(Profile::row(form, t, 9, 3).unwrap()) {
        Ok(key) => {
            let [pairs, triples] = [2, 3].map(|size| count(&sets(9, size, 0), |s| key.read(s)));
            format!(
                "{t} of 9, {}: seeds and the record give the key to {pairs} pairs and {triples} triples",
                rounds(form)
            )
        }
        Err(why) => format!("{t} of 9, {}: {why}", rounds(form)),
    };
    outcome("coverings-generation", &each(&[(7, Form::Three), (7, Form::Two), (5, Form::Three)], play));
}

/// A second set-up, with the replies that the coordinator has recorded.
struct Second {
    family: Family,
    keys: Vec<Keys>,
    replies: Vec<Messages>,
}

impl Second {
    fn new(key: &Key, signers: Set) -> Second {
        let family = families::for_signers(&key.p, signers).unwrap();
        let start = |j: usize| Setup::beside(&key.first[j], &family, &SEEDS.get("second", j, 0)).unwrap();
        let (keys, replies) =
            run((&key.first[0].terms, &family), (0..key.p.n).map(start).collect(), &[1, 3, 4]);
        Second { family, keys, replies }
    }

    /// The second keys of a holder, from its first keys and the record.
    fn rebuilt(&self, first: &Keys) -> Keys {
        let start =
            Setup::beside(first, &self.family, &[1; 64]).unwrap().0.without(seed_engine::rule::OWN_SALT);
        let end = self.replies[..2].iter().fold(start, |x, replies| x.step(&replies[first.me]).unwrap().0);
        end.finish(&self.replies[2][first.me]).unwrap()
    }
}

/// A move up to round 1, after which the coordinator sends nothing. It gives the name of the move and the sums by piece.
/// Of a silent holder the coordinator gets no message in round 1, and it puts zeros there.
fn stopped(key: &Key, family: &Family, second: &[&Keys], run: u64, silent: Set) -> (Digest, Vec<Vec<u32>>) {
    let (p, on) = (key.p, |j: usize| (&key.first[j], second[j]));
    let mut host = Host::new(key.group(), &key.first[0].terms, family.signers(), &second[0].name).unwrap();
    let new = |j: usize| Mover::new(&key.shares[j], on(j), family, &SEEDS.get("move", j, run)).unwrap();
    let (mut movers, salts): (Vec<_>, Vec<_>) = (0..p.n).map(new).unzip();
    let mut replies = host.round(&salts).unwrap();
    let rid = Request::decode(&replies[0]).unwrap().name(&[]);
    for round in 0..2 {
        let mut sent: Vec<_> =
            (0..p.n).map(|j| movers[j].step(&key.shares[j], on(j), &replies[j]).unwrap()).collect();
        members(silent * round).into_iter().for_each(|j| sent[j].fill(0));
        replies = host.round(&sent).unwrap();
    }
    let mut at = 0;
    let piece = |k: usize| {
        let count = p.piece(0, k).1 - p.piece(0, k).0;
        at += wire::bytes(count, 23);
        wire::take_residues(&replies[0][at - wire::bytes(count, 23)..at], count).unwrap()
    };
    (rid, (0..p.n).map(piece).collect())
}

/// The piece of the mask of a move that the seed of this set gives.
fn piece(keys: &Keys, set: Set, rid: &Digest) -> Vec<u32> {
    let (mut pieces, mut words) = (Pieces::new(keys, &hash::digest("frazil/key-move", &[rid])), vec![0; 640]);
    let at = pieces.sets().iter().position(|x| *x == set).unwrap();
    pieces.read(at, &[(0, 320)], &mut words);
    let short = |i: usize| Some((words[i / 2] >> (32 * (i % 2))) as u32 & 0x7f_ffff).filter(|x| *x < Q);
    (0..1280).map(|i| short(i).unwrap_or_else(|| pieces.spare(at, i))).collect()
}

/// The sum of the pieces over all seeds that these keys hold. Of two that hold a set, the earlier in the list counts.
fn mask(known: &[&Keys], rid: &Digest) -> Vec<u32> {
    let mut from = BTreeMap::new();
    for keys in known.iter().rev() {
        from.extend(Pieces::new(keys, rid).sets().iter().map(|x| (*x, *keys)));
    }
    from.iter().fold(vec![0; 1280], |s, (set, keys)| plus(&s, &piece(keys, *set, rid)))
}

fn plus(a: &[u32], b: &[u32]) -> Vec<u32> {
    a.iter().zip(b).map(|(x, y)| ring::add(*x, *y)).collect()
}

#[test]
fn a_move_that_nobody_passes_gives_the_key_to_holders_in_no_member() {
    let play = |&(form, signers): &(Form, Set)| {
        let key = Key::new(Profile::row(form, 5, 9, 3).unwrap()).unwrap();
        let second = Second::new(&key, signers);
        let (rid, sums) = stopped(&key, &second.family, &second.keys.iter().collect::<Vec<_>>(), 0, 0);
        let rebuilt: Vec<_> = key.first.iter().map(|x| second.rebuilt(x)).collect();
        let read = |from: &[Keys], s: Set| {
            let known: Vec<_> = members(s).iter().map(|&j| &from[j]).collect();
            key.signs(&plus(&sums.concat(), &mask(&known, &rid)))
        };
        let inside = |s: &Set| second.family.sets().iter().any(|v| v & s == *s);
        let (within, outside): (Vec<_>, Vec<_>) = sets(9, 3, 0).into_iter().partition(inside);
        let among: Vec<_> = sets(9, 3, !signers);
        let covering = families::covering(&key.p).unwrap();
        let on_lines =
            |all: &[Set]| all.iter().copied().filter(|s| covering.sets().contains(s)).collect::<Vec<_>>();
        let (lines, shut) = (on_lines(&outside), on_lines(&within));
        let both = |all: &[Set]| {
            format!(
                "{} (from rebuilt ones {})",
                count(all, |s| read(&second.keys, s)),
                count(all, |s| read(&rebuilt, s))
            )
        };
        vec![
            format!(
                "5 of 9, {}, signers {:?}: sets that get the key from second keys and round 1 of a move",
                rounds(form),
                members(signers)
            ),
            format!("  triples in no member of the second family: {}", both(&outside)),
            format!("  triples of signers: {}", both(&among)),
            format!(
                "  lines of the covering in no member: {}, and {} from the key generation",
                both(&lines),
                count(&lines, |s| key.read(s))
            ),
            format!("  triples inside a member, from the move: {}", both(&within)),
            format!(
                "  lines of the covering inside a member, from the key generation: {}",
                count(&shut, |s| key.read(s))
            ),
            format!("  pairs: {}", both(&sets(9, 2, 0))),
        ]
    };
    let all = each(&[(Form::Three, 0b101010101), (Form::Three, 0b11111), (Form::Two, 0b110010011)], play);
    outcome("coverings-move", &all.concat());
}

/// In each move one holder outside the read ones sends nothing in round 1, so only the arcs without it open. The read
/// triples are lines of the covering, to which the key generation shows nothing.
#[test]
fn moves_that_stop_inside_round_one_add_up() {
    let key = Key::new(Profile::row(Form::Three, 5, 9, 3).unwrap()).unwrap();
    let (second, p) = (Second::new(&key, 0b101010101), key.p);
    let all: Vec<_> = second.keys.iter().collect();
    let play = |&(read, silent): &(Set, [usize; 4])| {
        let (known, mut s, mut steps): (Vec<_>, _, _) =
            (members(read).iter().map(|&j| all[j]).collect(), vec![0; 1280], Vec::new());
        for (run, j) in silent.into_iter().enumerate() {
            let (rid, sums) = stopped(&key, &second.family, &all, run as u64, 1 << j);
            let mask = mask(&known, &rid);
            for k in (0..9).filter(|&k| p.arc(k, p.second_senders()) >> j & 1 == 0) {
                let (from, to) = p.piece(0, k);
                s[from..to].copy_from_slice(&plus(&sums[k], &mask[from..to]));
            }
            let right = s.iter().zip(key.secret()).filter(|x| *x.0 == x.1 && ring::centre(x.1) != 0).count();
            steps.push(format!("{right}, {}", gain(key.signs(&s))));
        }
        format!("stores of {:?}, silent {silent:?} in turn: {}", members(read), steps.join("; "))
    };
    let nonzero = key.secret().iter().filter(|x| **x != 0).count();
    let mut lines = vec![format!(
        "5 of 9, signers [0, 2, 4, 6, 8]: coefficients of s_1 that are read, of {nonzero} that are not zero"
    )];
    lines.extend(each(
        &[(0b1010100, [0, 3, 5, 7]), (0b100010001, [1, 5, 7, 2]), (0b10100, [0, 3, 5, 7])],
        play,
    ));
    outcome("coverings-stops", &lines);
}

/// A stored form of keys on a family with its digest formed anew, as a reader with no test of this digest takes it.
fn taken(family: &Family, stored: &[u8]) -> Keys {
    let body = &stored[..stored.len() - 64];
    let end = hash::digest("seed-engine/stored", &[family.digest(), body]);
    Keys::decode_on(family, &[body, &end].concat()).unwrap()
}

/// One member holds both cheaters, and an honest holder is the only sender of a piece outside it. Its seed for this
/// member is torn to zeros.
#[test]
fn one_zero_seed_shows_a_piece_in_a_move() {
    let key = Key::new(Profile::row(Form::Three, 5, 9, 3).unwrap()).unwrap();
    let (p, mut fits) = (key.p, Vec::new());
    for (signers, cheaters) in
        sets(9, 5, 0).into_iter().flat_map(|s| sets(9, 2, 0).into_iter().map(move |c| (s, c)))
    {
        let family = families::for_signers(&p, signers).unwrap();
        let over: Vec<_> = family.sets().iter().filter(|v| *v & cheaters == cheaters).collect();
        let alone = |k: &usize| over.len() == 1 && (p.arc(*k, 6) & !over[0]).count_ones() == 1;
        fits.extend((0..9).filter(alone).map(|k| (signers, cheaters, k, *over[0])));
    }
    let play = |&(signers, cheaters, k, member): &(Set, Set, usize, Set)| {
        let (second, j) = (Second::new(&key, signers), members(p.arc(k, 6) & !member)[0]);
        let (seed, mut stored) = (second.keys[j].seed(member).unwrap(), second.keys[j].encode().to_vec());
        let at = stored.windows(32).position(|x| x == seed).unwrap();
        stored[at..at + 32].fill(0);
        let (torn, own): (_, Vec<_>) =
            (taken(&second.family, &stored), members(cheaters).iter().map(|&l| &second.keys[l]).collect());
        let guess = Keys::shadow(&second.family, &own, j);
        let read = |at_j: &Keys| {
            let all: Vec<_> = (0..9).map(|l| if l == j { at_j } else { &second.keys[l] }).collect();
            let ((rid, sums), (from, to)) = (stopped(&key, &second.family, &all, 0, 0), p.piece(0, k));
            let piece = plus(&sums[k], &mask(&[own[0], own[1], &guess], &rid)[from..to]);
            format!(
                "{} of {}",
                piece.iter().zip(&key.secret()[from..to]).filter(|x| x.0 == x.1).count(),
                to - from
            )
        };
        format!(
            "signers {:?}, cheaters {:?}, piece {k}, torn at {j}: {} coefficients of s_1; on the whole store {}; the torn store reads as {:?}",
            members(signers),
            members(cheaters),
            read(&torn),
            read(&second.keys[j]),
            Keys::decode_on(&second.family, &stored).err().unwrap()
        )
    };
    let mut lines = vec![format!(
        "5 of 9: {} of 40,824 choices of signers, two cheaters and a piece have one honest sender outside the one member over the cheaters",
        fits.len()
    )];
    lines.extend(each(&[fits[0], fits[fits.len() / 2], fits[fits.len() - 1]], play));
    outcome("coverings-zero-seed", &lines);
}

/// Where the seeds start in a stored form among nine, after terms, number, name and pair keys.
const SEEDS_AT: usize = 132 + 32 * 8;

/// Whether a key serves covers, and the holders that lack it.
type Kind = (bool, Set);

/// The keys of holder v in their stored order.
fn kept(terms: &Terms, family: &Family, v: usize) -> Vec<Kind> {
    let crews = if family.signers() == 0 { terms.covers_beside(family.cheaters()) } else { Vec::new() };
    let seeds = family.sets().iter().filter(|u| *u >> v & 1 == 0).map(|u| (false, *u));
    seeds
        .chain(crews.iter().filter(|u| *u >> v & 1 == 1).map(|u| (true, !u & ((1 << terms.n) - 1))))
        .collect()
}

/// Among nine, the padded keys in the reply to v, by maker and place in the stream of pads from this maker.
fn padded<'a>(keys: &[Kind], v: usize, reply: &'a [u8]) -> BTreeMap<(usize, usize), (Kind, &'a [u8])> {
    let from = |m| keys.iter().filter(move |x| setup::makers(9, x.1).0 == m && setup::makers(9, x.1).1 != v);
    let all = (0..9).filter(|&m| m != v).flat_map(|m| from(m).enumerate().map(move |(i, x)| ((m, i), *x)));
    all.zip(reply.chunks(32)).map(|(x, bytes)| (x.0, (x.1, bytes))).collect()
}

/// Two cheaters add a padded seed of the second set-up, the padded key at the same place of the first and this key,
/// which they hold. If both set-ups read one stream of pads, the sum is the seed.
#[test]
fn pads_of_the_first_set_up_would_show_second_seeds() {
    let key = Key::new(Profile::row(Form::Three, 5, 9, 3).unwrap()).unwrap();
    let (terms, covering) = (key.first[0].terms, families::covering(&key.p).unwrap());
    let play = |&signers: &Set| {
        let second = Second::new(&key, signers);
        let (rid, sums) = stopped(&key, &second.family, &second.keys.iter().collect::<Vec<_>>(), 0, 0);
        let read = |cheaters: Set| {
            let (mut known, mut all) = (BTreeMap::new(), Vec::new());
            let own: Vec<_> = members(cheaters).iter().map(|&l| &second.keys[l]).collect();
            for l in members(cheaters) {
                let stored = key.first[l].encode().to_vec();
                known.extend(
                    kept(&terms, &covering, l)
                        .into_iter()
                        .zip(stored[SEEDS_AT..].chunks(32).map(<[u8]>::to_vec)),
                );
            }
            for &member in second.family.sets().iter().filter(|v| *v & cheaters == cheaters) {
                let through = |v: usize| {
                    let keys = kept(&terms, &second.family, v);
                    let now = padded(&keys, v, &second.replies[1][v]);
                    let (place, (_, hidden)) = now.iter().find(|x| x.1.0.1 == member)?;
                    let (name, old) = *padded(&kept(&terms, &covering, v), v, &key.padded[v]).get(place)?;
                    let (seed, at) =
                        (known.get(&name)?, SEEDS_AT + 32 * keys.iter().position(|x| x.1 == member)?);
                    let mut stored = Keys::shadow(&second.family, &own, v).encode().to_vec();
                    (0..32).for_each(|i| stored[at + i] = hidden[i] ^ old[i] ^ seed[i]);
                    Some((member, taken(&second.family, &stored)))
                };
                all.push((0..9).find_map(through)?);
            }
            // Each of these stores serves for the one seed that was written into it.
            let mut s = plus(&sums.concat(), &mask(&own, &rid));
            for (member, keys) in &all {
                s = plus(&s, &piece(keys, *member, &rid));
            }
            Some(key.signs(&s))
        };
        let ends: Vec<_> = sets(9, 2, 0).into_iter().filter_map(read).collect();
        (ends.len(), ends.iter().filter(|x| **x).count())
    };
    let (fit, won) = each(&sets(9, 5, 0), play).iter().fold((0, 0), |s, x| (s.0 + x.0, s.1 + x.1));
    let line = format!(
        "5 of 9, 126 sets of signers, 36 pairs each: {fit} pairs hold a first key at the place of each second seed that they lack, and {won} get the key"
    );
    outcome("coverings-pads", &[line]);
}

/// The factor of coefficient k of a polynomial in coefficient i of its product with c.
fn turned(c: &[i64; 256], i: usize, k: usize) -> u32 {
    ring::from_signed(if i >= k { c[i - k] } else { -c[256 + i - k] } as i32)
}

/// The u for which the values z + u by are shortest, with the square of their length. It looks among those whose first
/// three values lie under 600,000, about six deviations of a response.
fn shortest(z: &[u32], by: &[u32]) -> (i64, u32) {
    let (over, most, mut best) = (fq::inverse(by[0]), 600_000, (i64::MAX, 0));
    let u = |v: u32| ring::mul(ring::sub(v, z[0]), over);
    let step = [1, 2].map(|s| ring::mul(by[s], over));
    let mut next = [1, 2].map(|s| ring::add(ring::add(z[s], most), ring::mul(by[s], u(Q - most))));
    for v in 0..2 * most {
        if next[0] < 2 * most && next[1] < 2 * most {
            let u = u(ring::add(Q - most, v));
            let sizes = z.iter().zip(by).map(|(x, y)| ring::centre(ring::add(*x, ring::mul(*y, u))) as i64);
            best = best.min((sizes.map(|x| x * x).sum(), u));
        }
        next = [ring::add(next[0], step[0]), ring::add(next[1], step[1])];
    }
    best
}

/// Approved lists of one position, up to twelve passes. In each bundle of a response the points are off by one unknown,
/// c times the lost points of signer j, and the shortest reading gives it. At the two end signers the weights have a short
/// multiple, so a few readings are wrong, and this solver bears no wrong row.
fn lists(w: &mut World, j: usize, cheaters: &[(usize, &Moved)]) -> String {
    let (p, signers, lanes) = (w.p, w.signers(0), w.p.lanes());
    let (mut rows, mut passes, mut off, three) =
        (vec![(Vec::new(), Vec::new()); 5], 0, 0, p.form == Form::Three);
    let by: Vec<_> = (0..lanes).map(|s| fq::lagrange_at(signers, j, s + 1)).collect();
    for list in 0.. {
        if list % 15 == 0 {
            let order = Order { attempts: 15, kits: 15 * three as usize, coins: 15, short: false, turn: 0 };
            w.batch(&mut Meter::new(p.n), &order).unwrap();
        }
        let mut x = Play::fresh(w, signers, b"approved", 1);
        x.round(w).and_then(|_| x.go(w, 1)).and_then(|_| if three { x.go(w, 0) } else { Ok(()) }).unwrap();
        let (g, kept) = (&w.parties[0].group().clone(), w.coordinator.kept(&x.positions[0].0).unwrap());
        let c = view::picked((g, &view::offsets(g)), (&x.mu, &x.shown, &x.first), 0, &kept.w).unwrap().pick.c;
        let mut z = kept.e.clone();
        for (rank, l) in members(signers).into_iter().enumerate() {
            let mut point = x.locked[rank].clone();
            x.lock(w, &x.d, (0, l), &x.opened[0].0[1][rank], &mut point);
            let values = wire::take_residues(&point, p.bundles()).unwrap_or(vec![0; p.bundles()]);
            for i in 0..1280 {
                let weight = fq::lagrange_at(signers, l, i % lanes + 1);
                z[i] = ring::add(z[i], ring::mul(weight, values[i / lanes]));
            }
        }
        let spent = frazil::coordinator::entry(view::CLOSE, &x.coin, &[]);
        members(signers).into_iter().for_each(|l| drop(w.parties[l].sign(None, &spent)));
        // After a refusal the keys open nothing, and no reading of a bundle is as short as a response.
        if (0..3).any(|t| shortest(&z[lanes * t..][..lanes], &by).0 > 1 << 39) {
            continue;
        }
        passes += 1;
        let bundles: Vec<_> = (0..1280 / lanes).collect();
        for (t, u) in each(&bundles, |&t| shortest(&z[lanes * t..][..lanes], &by).1).into_iter().enumerate() {
            let at = lanes * t + 1;
            off += (u != 0) as usize;
            rows[at / 256].0.push((0..256).map(|k| turned(&c, at % 256, k)).collect::<Vec<_>>());
            rows[at / 256].1.push(u);
        }
        let enough = rows.iter().all(|x| x.1.len() >= 256);
        let found = enough.then(|| each(&rows, |x| solve(x.0.clone(), x.1.clone())));
        let found =
            found.and_then(|x| x.into_iter().collect::<Option<Vec<_>>>()).unwrap_or_default().concat();
        // The lost points under their weight, and the points of the cheaters in the same lane, give s_1.
        let set = cheaters.iter().fold(1 << j, |s, x| s | 1 << x.0);
        let own = ring::mul(fq::lagrange_at(set, j, 2), fq::inverse(view::lane_weight(&p, 1, j)));
        let value = |(i, v): (usize, &u32)| {
            let term = |x: &(usize, &Moved)| ring::mul(fq::lagrange_at(set, x.0, 2), x.1.points().0[1][i]);
            cheaters.iter().map(term).fold(ring::mul(own, *v), ring::add)
        };
        let key = enough && forges(g.pk(), g.t(), &found.iter().enumerate().map(value).collect::<Vec<_>>());
        if key || passes == 12 {
            return format!(
                "{} after {passes} passes in {} lists, {off} bundles read as off",
                if key || off == 0 { gain(key) } else { "not solved" },
                list + 1
            );
        }
    }
    unreachable!()
}

/// Lane 1 in the stored move of one honest signer is torn to zeros. Eight signers and the coordinator cheat. The first
/// set-up, the key and the batches are dealt here, and the second set-up, the move, Commit and lists are real. Each case
/// names the signer, and whether its move is torn.
fn torn_moves(form: Form, cases: &[(usize, bool)]) -> Vec<String> {
    let p = Profile::row(form, 17, 25, 10).unwrap();
    let first = common::set_up(&p, Long::Aes, SEEDS);
    let (shares, secret) = lab::deal(&p, &first, &SEEDS.get("key", 0, 0));
    let key = Key { p, shares, first, padded: Vec::new(), rid: [0; 64], opened: Vec::new() };
    let (signers, covering) = (p.arc(8, 17), families::covering(&p).unwrap());
    let second = Second::new(&key, signers);
    let on = (&key.first[..], &second.keys[..]);
    let (moved, names) =
        keys::move_key(&mut Meter::new(25), &key.shares, on, &second.family, (SEEDS, 0), &mut |_, _| {})
            .unwrap();
    let moved: Vec<_> = moved.into_iter().map(Result::unwrap).collect();
    let parts = |l: usize, torn: bool| {
        let share = Share::decode(&key.shares[l].encode()).unwrap();
        let first = Keys::decode_on(&covering, &key.first[l].encode()).unwrap();
        let next = Keys::decode_on(&second.family, &second.keys[l].encode()).unwrap();
        let mut stored = moved[l].encode().to_vec();
        // Names and digest take 196 bytes, and a lane 3,680.
        if torn {
            stored[196 + 3680..196 + 2 * 3680].fill(0);
        }
        let moved = Moved::decode(&share, &stored).unwrap();
        (share, first, next, moved)
    };
    let play = |&(j, torn): &(usize, bool)| {
        // This call makes a party with no test of its stores. All but the torn one would pass.
        let party = |l: usize| {
            let x = parts(l, torn && l == j);
            Party::fixed_without(x.0, (x.1, x.2), x.3, (0, 0))
        };
        let terms = key.first[0].terms;
        let lead = Coordinator::for_signers(key.group(), &terms, schedule(&p), &names).unwrap();
        let w = World::around((0..25).map(party).collect(), lead, SEEDS, terms, 0);
        // The dealer of batches reads the degree of the signers' form from the profile of these shares.
        let low = lab::deal(&Profile { f: 8, signers, ..p }, &key.first, &[0; 64]).0;
        let mut w = World { secret: secret.clone(), ideal: Some(low), ..w };
        let cheaters: Vec<_> = (1..9).map(|i| 8 + (j - 8 + i) % 17).map(|l| (l, &moved[l])).collect();
        let x = parts(j, torn);
        let tested =
            Party::for_signers(x.0, x.1, x.2, x.3).map_or_else(|e| format!("{e:?}"), |_| "taken".into());
        let state = if torn { "torn" } else { "whole" };
        format!(
            "{}, signer {j}, {state} ({tested} under the test): {}",
            rounds(form),
            lists(&mut w, j, &cheaters)
        )
    };
    each(cases, play)
}

const ROW: &str = "17 of 25, f = 8, signers 8 to 24, with no test of the digest of a move";

#[test]
#[ignore = "over a minute of processor time"]
fn a_torn_move_gives_the_key() {
    let mut lines = vec![ROW.into()];
    lines.extend(torn_moves(Form::Three, &[(16, true), (24, true), (16, false)]));
    lines.extend(torn_moves(Form::Two, &[(16, true)]));
    outcome("coverings-torn-move", &lines);
}

#[test]
#[ignore = "about five minutes on four cores"]
fn a_torn_move_at_each_signer() {
    let mut lines = vec![ROW.into()];
    lines.extend(torn_moves(Form::Three, &(8..25).map(|j| (j, true)).collect::<Vec<_>>()));
    outcome("coverings-torn-move-each", &lines);
}

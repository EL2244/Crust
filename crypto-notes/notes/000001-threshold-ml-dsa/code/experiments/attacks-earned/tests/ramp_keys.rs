//! Key generation of Rime on a ramp at 7 of 10: repeated and copied runs, a rushing cheater, a veto and stalls.
//!
//! Honest parties take the steps of the crate. A cheater runs them too, and signs another body where a play says so.
//! The play relays the entries of a run, unless it names the crate's relay, and sessions have the crate's coordinator.
//! A run on the bytes of an earlier run is a repeat, and on its messages too it is a copy. A good party either runs once,
//! so that a second run has only its recorded entries, or draws anew. Where seeds are missing, a forgery that fails shows
//! that the sum of the others is not the key, and no more.
extern crate self as rime_wider;
include!("common/ramp_source.rs");
#[path = "common/judge.rs"]
mod judge;
#[allow(dead_code)]
#[path = "common/ramp_runs.rs"]
mod runs;

use attacks_earned::{algebra, source};
use mldsa::{Poly, ring};
use params::{K, L};
use runs::*;

#[track_caller]
fn compare(name: &str, outcomes: &[String]) {
    attacks_earned::compare(name, outcomes, include_str!("../results/ramp-keys.txt"));
}

fn whole(label: u64, draw: impl Fn(usize) -> u64) -> Run {
    let mut run = Run::start(label, draw);
    run.until(9);
    run
}

/// Puts the recorded entries of party 10 in place of a process, and goes on until a party refuses.
fn beside_a_good_party(run: &mut Run, first: &Run) -> String {
    run.states[9] = None;
    while run.round < 9 {
        run.entries[9] = first.past[run.round - 1][9].clone();
        let refusals = run.step();
        if !refusals.is_empty() {
            return format!("{} runs stop before round {}, {:?}", refusals.len(), run.round, refusals[0].1);
        }
    }
    "certified".to_string()
}

#[test]
fn repeated_runs_give_the_same_key() {
    let first = whole(1, |_| 0).key.unwrap().0;
    let (again, other) = (whole(1, |_| 0).key.unwrap().0, whole(1, |i| u64::from(i == 9)).key.unwrap().0);
    let all = format!("all repeat, the same record {}", again == first);
    compare(
        "again",
        &[all, format!("party 10 draws anew, the same key {}", other[69..2021] == first[69..2021])],
    );
}

/// Party 1 has seen the openings of the first run. In round 5 of the second it cancels them and adds its own key.
fn plant(second: &mut Run, first: &Run) -> Vec<Poly> {
    second.until(4);
    let coins = second.entries.clone();
    second.until(5);
    let (own, image) = own_secret(&second.toss(&coins).1);
    let value = cancelling(&(2..=10).map(|j| first.opening(j)).collect::<Vec<_>>(), &image);
    second.entries[0] = second.state(1).recommit(|v| v.copy_from_slice(&value));
    own
}

#[test]
fn one_cheater_plants_a_key_beside_repeated_runs() {
    let first = whole(2, |_| 0);
    let outcome = |draw: &dyn Fn(usize) -> u64| {
        let mut second = Run::start(2, draw);
        let own = plant(&mut second, &first);
        let g = second.until(9).checked().expect("a certified key");
        let honest = signed(&g, &second.signers(127 << 3), 0..12, |_| None);
        format!(
            "CheckRecord passes, forgery {}, honest signers sign {honest} of 12",
            judge::forges(&g.pk, &own)
        )
    };
    let mut second = Run::start(2, |_| 0);
    plant(&mut second, &first);
    let out = [
        format!("nine honest runs again, {}", outcome(&|_| 0)),
        format!("party 10 draws anew, {}", outcome(&|i| u64::from(i == 9))),
        format!("party 10 ran once, {}", beside_a_good_party(&mut second, &first)),
    ];
    compare("plant", &out);
}

#[test]
fn new_seeds_under_a_known_salt_stop_beside_a_good_party() {
    let first = whole(3, |_| 0);
    let start = || {
        let mut run = Run::start(3, |_| 0);
        run.state(1).seeds_mut().fill(7);
        run
    };
    let mut all = start();
    let g = all.until(9).checked().expect("a certified key");
    let old = first.checked().unwrap();
    let out = [
        format!("all repeat, certified, the old salt {}, the old key {}", g.salt == old.salt, g.pk == old.pk),
        format!("party 10 ran once, {}", beside_a_good_party(&mut start(), &first)),
    ];
    compare("new seeds", &out);
}

#[test]
fn the_coordinator_picks_among_mixes_of_repeated_runs() {
    // Nobody is corrupt. Two runs have shown their coins, and each party repeats both.
    let seen = [whole(4, |_| 0), whole(4, |_| 1)];
    let toss = |mix: u64| {
        let of =
            |r: usize| (0..10).map(|i| seen[(mix >> i & 1) as usize].past[r][i].clone()).collect::<Vec<_>>();
        let did = seen[0].did();
        let coins: Vec<u8> = of(3).iter().flat_map(|e| body(e).to_vec()).collect();
        labels::salt(&did, &labels::view(&did, 1, &of(0).concat()), &coins)
    };
    let mix = (0..1024).min_by_key(|&m| u32::from_be_bytes(toss(m).1[..4].try_into().unwrap())).unwrap();
    let outcome = |anew: bool| {
        let draw = |i: usize, x: u64| if anew && i == 9 { 2 + x } else { x };
        let (mut run, mut other) = (Run::start(4, |i| draw(i, 0)), Run::start(4, |i| draw(i, 1)));
        for i in (0..10).filter(|i| mix >> i & 1 == 1) {
            (run.states[i], run.entries[i]) = (other.states[i].take(), other.entries[i].clone());
        }
        let g = run.until(9).checked().expect("a certified key");
        let zeros = u32::from_be_bytes(g.pk[..4].try_into().unwrap()).leading_zeros();
        let foreseen = (g.salt, g.pk[..32].try_into().unwrap()) == toss(mix);
        format!("salt and rho as foreseen {foreseen}, {zeros} leading zero bits")
    };
    let best = format!("the best of 1,024, {}", outcome(false));
    compare("mix", &[best, format!("party 10 draws anew, {}", outcome(true))]);
}

/// The parties of a key with bound sessions.
fn bound_key(draw: impl Fn(usize) -> u64) -> Vec<Signer> {
    let (seeds, keys) = enrolled(5);
    let description = bound::describe(&ramp(), &keys).unwrap();
    let start =
        |i: usize| bound::KeyGen::start(&seeds[i], i as Party + 1, &description, &source("run", i, draw(i)));
    let (mut states, mut entries): (Vec<_>, Vec<_>) = (0..10).map(|i| start(i).unwrap()).unzip();
    let mut done = Vec::new();
    for _ in 0..8 {
        let reply = std::mem::take(&mut entries).concat();
        for k in std::mem::take(&mut states) {
            match k.on_reply(&reply) {
                Ok(Heard::Done(bound::Next::Send(k, entry))) => (states.push(*k), entries.push(entry)).0,
                Ok(Heard::Done(bound::Next::Done(p, record, certificate))) => {
                    assert!(bound::check_record(&description, &record, &certificate).is_ok());
                    done.push(p.0);
                }
                _ => panic!("a refusal"),
            }
        }
    }
    done
}

#[test]
fn two_certified_keys_share_their_seeds() {
    // Parties 1 to 7 deal all pieces. The good party draws anew.
    let held = |good: usize| {
        let mut run = Run::start(5, |i| u64::from(i == good));
        run.until(8);
        let mut seeds = vec![None; 210];
        run.read(127 << 3, &mut seeds);
        let g = run.until(9).checked().expect("a certified key");
        (seeds, g, run)
    };
    let (unused, first, mut out) = (held(10), bound_key(|_| 0), Vec::new());
    for good in [9, 0] {
        let (seeds, live, run) = held(good);
        let same = seeds.iter().zip(&unused.0).filter(|(a, b)| a == b).count();
        let other = live.pk != unused.1.pk;
        out.push(format!("good party {}, another key {other}, {same} of 210 seeds equal", good + 1));
        // Seven runs of the unused key are read before their last delivery.
        let forged = judge::forges(&live.pk, &key_of(&live.row, &live.salt, &unused.0));
        out.push(format!("seven runs of the unused key forge under the live one {forged}"));
        // Party 4 of the unused key is read after it, and its pair keys meet a response under the live key.
        let (signers, read) = (run.signers(127 << 3), unused.2.signers(8)[0]);
        let played = (0..20).map(|n| (n, session(&live, &signers, n, |_| None).unwrap()));
        let (n, seen) = played.into_iter().find(|x| !x.1.asked.is_empty()).unwrap();
        let ((k, pick), mut z) = (&seen.asked[0], seen.sent[0][0].clone());
        seen.unmask(4, *k, |j| *read.keys[usize::from(j) - 1].0, &mut z);
        let (mut bare, x) = (nonce_of(signers[0], n, *k), share_of(signers[0], seen.set));
        (0..L).for_each(|l| ring::add_assign(&mut bare[l], &ring::multiply(&pick.c, &x[l])));
        out.push(format!("party 4 of the unused key unmasks its response under the live one {}", z == bare));
        let second = bound_key(|i| u64::from(i == good));
        let keys = first.iter().zip(&second).flat_map(|(a, b)| a.keys.iter().zip(&b.keys));
        let (keys, other) = (keys.filter(|(a, b)| a.0 == b.0).count(), first[0].g.pk != second[0].g.pk);
        out.push(format!("bound form, another key {other}, {keys} of 100 pair and own keys equal"));
    }
    compare("shared seeds", &out);
}

/// variants/ramp-keys-open-at-once.toml sends the values of round 5 with no pad.
#[test]
fn a_rushing_cheater_meets_closed_values() {
    let mut run = Run::start(6, |_| 0);
    run.until(4);
    let coins = run.entries.clone();
    run.until(5);
    let (own, image) = own_secret(&run.toss(&coins).1);
    let seen: Vec<Vec<u8>> = run.entries[..9].iter().map(|e| body(e)[64..].to_vec()).collect();
    let mut value = cancelling(&seen, &vec![[0; 256]; K]);
    let mut left = parts_of(&value).1;
    (0..K).for_each(|l| left[l] = std::array::from_fn(|j| (left[l][j] % mldsa::Q + image[l][j]) % mldsa::Q));
    pack::put(&left, 23, &mut value, ramp().fraction_len());
    run.entries[9] = run.state(10).recommit(|v| v.copy_from_slice(&value));
    let g = run.until(9).checked().expect("a certified key");
    let forged = judge::forges(&g.pk, &own);
    compare("rush", &[format!("party 10 speaks last in round 5, certified, forgery {forged}")]);
}

/// Party 1 adds this to the image in its contribution. The seeds are those of the nine others, who hold all pieces.
fn shifted(label: u64, by: impl Fn(&Key) -> Vec<Poly>) -> (Run, Group, Vec<Option<Key>>) {
    let mut run = Run::start(label, |_| 0);
    run.until(4);
    let coins = run.entries.clone();
    run.until(5);
    let more = by(&run.toss(&coins).1);
    run.entries[0] = run.state(1).recommit(|v| {
        let mut image = parts_of(v).1;
        (0..K).for_each(|l| ring::add_assign(&mut image[l], &more[l]));
        pack::put(&image, 23, v, ramp().fraction_len());
    });
    run.until(8);
    let mut seeds = vec![None; 210];
    run.read(1022, &mut seeds);
    let g = run.until(9).checked().expect("a certified key");
    (run, g, seeds)
}

#[test]
fn one_cheater_spoils_the_key_or_keeps_a_veto() {
    let (honest, with, mut out) = (127 << 3, 127, Vec::new());
    let (run, g, _) = shifted(7, |_| vec![[0; 256]; K]);
    let count = signed(&g, &run.signers(honest), 0..20, |_| None);
    out.push(format!("no change, honest signers sign {count} of 20"));
    let (run, g, _) = shifted(7, |_| vec![[mldsa::Q / 3; 256]; K]);
    let count = signed(&g, &run.signers(honest), 0..20, |_| None);
    out.push(format!("a false image, certified, honest signers sign {count} of 20 with no refusal"));

    let (run, g, seeds) = shifted(7, |rho| own_secret(rho).1);
    let e1 = own_secret(&g.pk[..32].try_into().unwrap()).0;
    let fix = |c: &Poly| Some(e1.iter().map(|e| ring::multiply(c, e)).collect());
    let cases = [("honest signers", honest), ("a set with the cheater", with)];
    for (a, (name, set)) in (0..).zip(cases) {
        let alone = signed(&g, &run.signers(set), 40 * a..40 * a + 20, |_| None);
        let fixed = signed(&g, &run.signers(set), 40 * a + 20..40 * a + 40, fix);
        out.push(format!(
            "the image of e, {name} sign {alone} of 20, and {fixed} with c e1 added to one response"
        ));
    }
    let mut s1 = key_of(&g.row, &g.salt, &seeds);
    let alone = judge::forges(&g.pk, &s1);
    (0..L).for_each(|l| ring::add_assign(&mut s1[l], &e1[l]));
    out.push(format!(
        "the seeds of the nine others forge {alone}, and with e1 {}",
        judge::forges(&g.pk, &s1)
    ));

    // Signers take the responses that they sent, the offset and c times the fraction off the signature.
    let rest = |set: Parties, from: usize| {
        let played = (100 + 40 * from as u64..140 + 40 * from as u64)
            .map(|n| (n, session(&g, &run.signers(set), n, fix).unwrap()));
        let (n, seen) = played.into_iter().find(|x| x.1.sig.is_some()).unwrap();
        let (c, mut z) = algebra::parts(mldsa::Set::MlDsa65, seen.sig.as_ref().unwrap()).unwrap();
        let m = seen.asked.iter().position(|p| p.1.c == c).unwrap();
        let u = steer::offset(seen.asked[m].1.offset);
        for l in 0..L {
            ring::add_assign(&mut z[l], &ring::multiply(&c, &g.fraction[l]));
            ring::sub_assign(&mut z[l], &u[l]);
            seen.sent[from..].iter().for_each(|x| ring::sub_assign(&mut z[l], &x[m][l]));
        }
        (z, c, n, seen.asked[m].0, seen)
    };
    let shows =
        |z: &[Poly], c: &Poly| algebra::from_responses(z, c, &vec![[0; 256]; L], &[0; 256]).unwrap() == e1;
    let (z, c, ..) = rest(honest, 0);
    out.push(format!("a bare correction shows e1 {}", shows(&z, &c)));
    // Beside the cheater the nine others also take off its masks and c times its share, which their seeds give.
    let (mut z, c, n, k, seen) = rest(with, 1);
    let own: Vec<u8> = sets::holding(&g.holders, 1).iter().flat_map(|&m| seeds[m].unwrap()).collect();
    let formed = Signer::unchecked(run.checked().unwrap(), 1, &own).unwrap();
    seen.unmask(1, k, |j| *run.signers(sets::one(j))[0].keys[0].0, &mut z);
    let x = share_of(&formed, with);
    (0..L).for_each(|l| ring::sub_assign(&mut z[l], &ring::multiply(&c, &x[l])));
    let hidden = shows(&z, &c);
    let y = nonce_of(run.signers(1)[0], n, k);
    (0..L).for_each(|l| ring::sub_assign(&mut z[l], &y[l]));
    out.push(format!(
        "one inside the cheater's response shows e1 {hidden}, and less its nonce {}",
        shows(&z, &c)
    ));
    compare("veto", &out);
}

/// A run through the crate's relay, up to a round.
fn relayed(draw: u64, round: usize) -> (Run, Relay) {
    let mut run = Run::start(8, |_| draw);
    let mut relay = Relay::new(&run.description).unwrap();
    while run.round < round {
        relay.round(&run.entries).unwrap();
        assert_eq!(run.step(), []);
    }
    (run, relay)
}

/// What a changed entry does: the relay drops it and then takes the true entries, or it takes it, and the parties that
/// refuse the reply name nobody while their true entries come too late.
fn outcome(run: &mut Run, relay: &mut Relay, at: usize, entry: Vec<u8>) -> String {
    let sent = run.entries.clone();
    run.entries[at] = entry;
    if let Err(why) = relay.round(&run.entries) {
        return format!("the relay gives {why:?}, and takes the true entries {}", relay.round(&sent).is_ok());
    }
    let refusals = run.step();
    let unnamed = refusals.iter().filter(|r| r.1 == Abort::Nobody).count();
    format!(
        "the relay takes it, {unnamed} refuse unnamed, and it takes the true entries {}",
        relay.round(&sent).is_ok()
    )
}

fn spoiled(entry: &[u8]) -> Vec<u8> {
    [&entry[..entry.len() - 1], &[entry[entry.len() - 1] ^ 1]].concat()
}

#[test]
fn a_late_entry_or_silence_at_the_relay() {
    let mut out = Vec::new();
    let cases =
        [("a late coin", 7, 4), ("a late echo", 8, 6), ("a spoiled signature", 7, 0), ("no change", 7, 7)];
    for (name, round, from) in cases.into_iter().chain([("an entry of another run", 1, 1)]) {
        let (mut run, mut relay) = relayed(0, round);
        let entry = match from {
            0 => spoiled(&run.entries[2]),
            1 => relayed(1, 1).0.entries[2].clone(),
            7 => run.entries[2].clone(),
            _ => run.past[from - 1][2].clone(),
        };
        out.push(format!("{name} in round {round}, {}", outcome(&mut run, &mut relay, 2, entry)));
    }
    // Party 10 sees the nine other coins, and stays silent unless rho begins with four zero bits.
    let (mut ended, mut zeros, mut all) = (0, Vec::new(), Vec::new());
    for n in 1..=40 {
        let (mut run, mut relay) = relayed(n, 4);
        all.push(run.toss(&run.entries).1[0].leading_zeros());
        if all[all.len() - 1] < 4 {
            run.entries[9].clear();
            ended += usize::from(relay.round(&run.entries) == Err(Abort::Nobody));
        } else {
            zeros.push(run.until(9).checked().expect("a certified key").pk[0].leading_zeros());
        }
    }
    out.push(format!(
        "of 40 runs {ended} stall unnamed, and rho of the keys begins with {zeros:?} zero bits"
    ));
    out.push(format!("the coins of the first runs give {:?}", &all[..10]));
    compare("stall", &out);
}

#[test]
fn a_last_delivery_that_four_parties_miss_loses_the_key() {
    let mut out = Vec::new();
    for missing in [3, 4] {
        let mut run = Run::start(9, |_| 0);
        run.until(8);
        // Parties 8 to 10 cheat, and keep their seeds. The first party gets a spoiled reply, and the next ones none.
        let (mut read, sent) = (vec![None; 210], run.entries.clone());
        run.read(7 << 7, &mut read);
        assert_eq!(run.deliver(1023 ^ ((1 << missing) - 1)), []);
        run.entries[9] = spoiled(&sent[9]);
        assert_eq!(run.deliver(1), [(1, Abort::Nobody)]);
        let g = run.checked().expect("a certified key");
        run.read((1 << missing) - 1, &mut read);
        let forged = judge::forges(&g.pk, &key_of(&g.row, &g.salt, &read));
        out.push(format!("{missing} waiting runs are read beside three cheaters, forgery {forged}"));
        // The hosts drop the waiting runs, so a late delivery finds none.
        run.states.iter_mut().for_each(|k| *k = None);
        run.entries = sent;
        run.step();
        let left: Vec<&Signer> = run.done.iter().flatten().map(|p| &**p).collect();
        let outcome = match session(&g, &left, 0, |_| None) {
            Ok(_) => format!("they sign {} of 12", signed(&g, &left, 1..13, |_| None)),
            Err(why) => format!("a session among them gives {why:?}"),
        };
        out.push(format!("{missing} runs are dropped, CheckRecord passes, {} shares, {outcome}", left.len()));
    }
    compare("loss", &out);
}

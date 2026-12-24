//! The stored share of majority Moulin, at 5 of 7 with the sealed layer on. The coordinator and parties 1 and 2 are
//! corrupt, and the two parties follow the protocol. The victim is party 3.
#[path = "stores/marks.rs"]
mod marks;
#[path = "stores/moulin.rs"]
mod moulin;
#[path = "../../../moulin/majority/support/run.rs"]
mod run;
mod stores;

use attacks_general::report;
use harness::Meter;
use harness::seed::{Seeds, fixed};
use marks::{Host, Rule};
use moulin::{KEY, Seen, forges_from, key_from_opening, listening, through};
use moulin_core::field::{Fp, Fq};
use moulin_core::hash::{encode, spans};
use moulin_core::pack::{Vector, read_values};
use moulin_majority::channel::chained;
use moulin_majority::committee::{Share, Shared, Task};
use moulin_majority::coordinator::Turn;
use moulin_majority::host::{Kept, Keyed, Keying, Keys, StoreKey, ToMake, order};
use moulin_majority::sealed::{self, Chain, HASH, Source, sealed_task};
use moulin_majority::wire::parts;
use run::World;
use std::ops::Range;
use stores::{HostKey, PAGE, Store, forges, next_page, read_blind, stopping, zeroed};

const SET: [u8; 5] = [1, 2, 3, 4, 5];
const VICTIM: usize = 2;
/// The step of a plain batch in which each party sends its share less its point of the key's mask.
const OPENING: usize = 17;

fn keyed(label: &'static str) -> (World, Shared) {
    let mut world = World::new(7, Seeds::Fixed(label));
    let committee = world.committee(5, 0, 7);
    let on = world.keygen(&mut Meter::new(7), &committee, 0).ok().unwrap();
    (world, on)
}

fn share(world: &World, machine: usize) -> &Share {
    world.nodes[machine].share.as_ref().unwrap()
}

/// Where part k of a stored share lies. All shares of a committee have one layout, so a corrupt party reads it off its own.
fn place(world: &World, k: usize) -> Range<usize> {
    let own = share(world, 0).write();
    let part = spans(&own[..own.len() - 64], 8).unwrap()[k].of(&own).as_ptr_range();
    part.start.addr() - own.as_ptr().addr()..part.end.addr() - own.as_ptr().addr()
}

/// The inner messages of the opening, as the coordinator opens them under the tags that it got.
fn opened(task: Task, seen: &Seen) -> Option<Vec<Vec<Fp>>> {
    let (seen, task, mut chain) = (seen.borrow(), sealed_task(task), Chain::new(true));
    let sent = Vec::from_iter(
        seen.iter().filter(|(hop, _)| hop.step == OPENING && hop.from_party).map(|m| Some(m.1.clone())),
    );
    for step in 1..=if sent.len() == SET.len() { OPENING } else { return None } {
        let reply = &seen.iter().find(|(hop, _)| hop.step == step && !hop.from_party)?.1;
        let ([start, end], list) = (parts(reply), &reply[reply.len() - HASH * SET.len()..]);
        let before = if step == 1 { task.session(&reply[start..end]) } else { chain.view };
        (chain.view, chain.round) = (chained(&before, &reply[start..end], list), step + 1);
    }
    let opened = chain.open(&task.group, &SET, &[], &sent).ok()?;
    opened.messages.iter().map(|m| Some(read_values(&m.as_ref()?[..Vector::values(KEY).len()]))).collect()
}

/// One batch on the shares that the machines hold. The adversary takes the victim's share for zeros, and gives what it
/// then finds for s1 and s2, or nothing if the batch ends before the opening.
fn batch(world: &mut World, on: &Shared) -> Option<Vec<Fp>> {
    let (task, (mut meter, seen)) = (Task::batch(on, &SET, 4, 0, 0).unwrap(), listening(7));
    let _ = world.prepare(&mut meter, on, 0, task.clone());
    let sent = opened(task, &seen)?;
    let corrupt = [0, 1].map(|i| (SET[i], share(world, i).mod_p[..KEY].to_vec()));
    key_from_opening(&corrupt, (SET[VICTIM], vec![Fp::ZERO; KEY]), 4, |i| Some(sent[i as usize - 1].clone()))
}

/// A crash leaves whole pages of zeros inside the values modulo P, and the host starts again on what it reads. The
/// adversary trusts the values in these pages, and seeks the others by linear algebra alone.
fn torn(play: &str, pages: usize, crash: bool) {
    let (mut world, on) = keyed("stores/majority/torn");
    let truth = through(&[0, 1, 2].map(|i| (SET[i], share(&world, i).mod_p[..KEY].to_vec())), 0);
    let values = place(&world, 5);
    let hole = next_page(values.start)..next_page(values.start) + PAGE * pages;
    world.nodes[VICTIM].share =
        Share::read(&zeroed(&share(&world, VICTIM).write(), if crash { hole.clone() } else { 0..0 }));
    if world.nodes[VICTIM].share.is_none() {
        assert!(batch(&mut world, &on).is_none());
        return report(play, false, false, "the load is refused");
    }
    let found = batch(&mut world, &on).unwrap();
    let bits = 8 * (hole.start - values.start)..8 * (hole.end - values.start);
    let known = |k: usize| bits.contains(&(44 * k)) && bits.contains(&(44 * k + 43));
    let right = (0..KEY).filter(|&k| known(k) && found[k] == truth[k]).count();
    let figures = format!(
        "the load passes; true coefficients of s1 and s2 after one batch: {right}; linear algebra needs 1,280"
    );
    report(play, forges_from(&on.key, &found, known), false, &figures);
}

#[test]
fn torn_shares() {
    torn("majority Moulin, two pages of zeros in a stored share", 2, true);
    torn("majority Moulin, one page of zeros in a stored share", 1, true);
    torn("majority Moulin, the share as it was written", 2, false);
}

/// A share of zeros under the true name, with these pair keys.
fn false_share(on: &Shared, pair_keys: Vec<u8>) -> Share {
    let (mod_p, mod_q) = (vec![Fp::ZERO; 2_944].into(), vec![Fq::ZERO; 1_280].into());
    Share { public: on.clone(), index: SET[VICTIM], mod_p, mod_q, pair_keys: pair_keys.into() }
}

/// The victim's pair keys: those with corrupt parties from their shares, and those with parties 4 and 5 as given.
fn pair_keys(world: &World, given: &[u8]) -> Vec<u8> {
    let with = |i: usize| &share(world, i).pair_keys[64 * VICTIM..64 * (VICTIM + 1)];
    [with(0), with(1), &[0; 64], given, &[0; 128]].concat()
}

#[test]
fn a_whole_false_share() {
    let (mut world, on) = keyed("stores/majority/false");
    let written = false_share(&on, pair_keys(&world, &[7; 128])).write();
    world.nodes[VICTIM].share = Share::read(&written);
    let (loaded, found) = (world.nodes[VICTIM].share.is_some(), batch(&mut world, &on));
    let figures = format!("it loads: {loaded}; the batch reaches the opening: {}", found.is_some());
    let gained = found.is_some_and(|found| forges_from(&on.key, &found, |_| true));
    report(
        "majority Moulin, a share written from public values and the cheaters' pair keys",
        gained,
        false,
        &figures,
    );
}

/// With the bytes that it read as the victim's pair keys, the adversary joins a batch in the victim's place, on a
/// machine of its own.
fn in_the_victims_place(world: &mut World, on: &Shared, read: &[u8]) -> bool {
    let keys = pair_keys(world, &[read, &[0; 128][read.len()..]].concat());
    let mut machine = run::Node::default();
    (machine.hedge, machine.share) = (vec![9; 64], Some(false_share(on, keys)));
    world.nodes[VICTIM] = machine;
    batch(world, on).is_some_and(|found| forges_from(&on.key, &found, |_| true))
}

#[test]
fn blind_writes_on_two_pair_keys() {
    let (mut world, on) = keyed("stores/majority/blind");
    let (stored, keys) = (share(&world, VICTIM).write(), place(&world, 7));
    let wanted = keys.start + 192..keys.start + 320;
    let read = Store::new(&stored, stopping(|b| Share::read(b).is_some())).read_blind(wanted.clone()).0;
    let figures = format!("{} of 128 bytes", read.len());
    let gained = in_the_victims_place(&mut world, &on, &read);
    report("majority Moulin, blind writes at a host that stops at a refused load", gained, false, &figures);
    let (read, count) = read_blind(&stored, |b| Share::read(b).is_some(), wanted);
    let figures = format!("two pair keys, {} bytes in {count} loads, then one batch", read.len());
    let gained = in_the_victims_place(&mut world, &on, &read);
    report("majority Moulin, blind writes under the closing hash", gained, true, &figures);
}

/// A model of a host tags its store under a key that the writer lacks, and a mark stops it after a refused load.
#[test]
fn the_mark_that_stops_a_host() {
    let (mut world, on) = keyed("stores/majority/mark");
    let (key, keys) = (HostKey(fixed("stores/majority/tag", 0)), place(&world, 7));
    let stored = key.tagged(&share(&world, VICTIM).write());
    let load = |b: &[u8]| key.untagged(b).and_then(Share::read).is_some();
    for (rule, name) in [
        (Rule::WrittenBefore, "a reset after each refusal, against a mark that is written before the test"),
        (Rule::NeverRestored, "a restore after each refusal, against a mark that no restore sets back"),
        (Rule::OneAtATime, "256 tests at once, against tests one at a time"),
    ] {
        for dropped in [None, Some(rule)] {
            let (read, count) =
                Host::new(load, dropped).read_blind(&stored, keys.start + 192..keys.start + 320, rule);
            let play = format!(
                "a model host of majority Moulin, {name}, rule {}",
                if dropped.is_none() { "kept" } else { "dropped" }
            );
            let figures = format!("{} of 128 bytes; tests: {count}", read.len());
            report(&play, in_the_victims_place(&mut world, &on, &read), dropped.is_some(), &figures);
        }
    }
}

/// At 3 of 3 with one corrupt party, where the stored share is shorter.
#[test]
fn blind_writes_on_the_share() {
    let mut world = World::new(3, Seeds::Fixed("stores/majority/share"));
    let committee = world.committee(3, 0, 3);
    let on = world.keygen(&mut Meter::new(3), &committee, 0).ok().unwrap();
    let (stored, places, load) =
        (share(&world, 2).write(), place(&world, 6), |b: &[u8]| Share::read(b).is_some());
    let judge = |play: &str, expected: bool, (mut read, count): (Vec<u8>, u64)| {
        let figures =
            format!("bytes of the share of s1 modulo q: {} of 3,680; loads asked: {count}", read.len());
        read.resize(3_680, 0);
        let s1 = through(&[(1, share(&world, 0).mod_q.to_vec()), (3, read_values::<Fq>(&read))], 0);
        report(
            play,
            forges(on.key.bytes(), &Vec::from_iter(s1.iter().map(|x| x.value()))),
            expected,
            &figures,
        );
    };
    let play = "majority Moulin at 3 of 3, one corrupt share, blind writes under the closing hash";
    judge(play, true, read_blind(&stored, load, places.clone()));
    judge(
        "the same at a host that stops at a refused load",
        false,
        Store::new(&stored, stopping(load)).read_blind(places),
    );
}

/// Another store: the seed of the victim's KEM key, with no check value. A start of key generation passes only if the
/// seed gives a listed key, which reads its first 32 bytes. Each start that passes spends an approval of the victim's
/// operator, so the move needs 32 of them. The adversary then takes the victim's place in the run.
#[test]
fn blind_writes_on_a_kem_seed() {
    for stops in [false, true] {
        let mut world = World::new(7, Seeds::Fixed("stores/majority/seed"));
        let committee = world.committee(5, 0, 7);
        let (task, source) = (sealed::Keying::keygen(&committee, true).1, Source::new(&[1; 64], &[2; 64], 0));
        let starts =
            |b: &[u8]| sealed::KeyGen::start(&committee, b.try_into().unwrap(), &task, &source).is_ok();
        let stored = &world.nodes[VICTIM].kem;
        let (mut read, count) = match stops {
            true => Store::new(stored, stopping(starts)).read_blind(0..32),
            false => Store::new(stored, starts).read_blind(0..32),
        };
        let figures = format!("{0} of 32 bytes; starts asked: {count}; approvals spent: {0}", read.len());
        read.resize(64, 0);
        (world.nodes[VICTIM].kem, world.nodes[VICTIM].hedge) = (read, vec![9; 64]);
        let gained = world.keygen(&mut Meter::new(7), &committee, 0).is_ok_and(|on| {
            let s1 = through(&[0, 1, VICTIM].map(|i| (SET[i], share(&world, i).mod_q.to_vec())), 0);
            forges(on.key.bytes(), &Vec::from_iter(s1.iter().map(|x| x.value())))
        });
        let host = if stops { "stops at a refused start" } else { "starts again" };
        report(
            &format!("majority Moulin, blind writes on a KEM seed at a host that {host}"),
            gained,
            !stops,
            &figures,
        );
    }
}

/// Key generation on the module for hosts. It gives each party's record as the module writes it.
fn hosted(world: &mut World, key: impl Fn(usize) -> StoreKey) -> (Shared, Vec<Vec<u8>>) {
    let committee = world.committee(5, 0, 7);
    let (mut desk, task) = sealed::Keying::keygen(&committee, true);
    let bound = |(i, node): (usize, &run::Node)| {
        let [kem, hedge] = [&node.kem, &node.hedge].map(|seed| seed[..].try_into().unwrap());
        let stored = Keys::given(&key(i), kem, hedge, order(&committee));
        Keys::bind((&key(i), &stored), &committee, i as u8 + 1, None).unwrap()
    };
    let keys = Vec::from_iter(world.nodes.iter().enumerate().map(bound));
    let start = |i: usize| {
        let own = Keys::read(&key(i), &keys[i]).unwrap();
        let source = Source::new(&world.seeds.get("host", i, 0), own.hedge(), 0);
        let approved = &mut Some(ToMake { to: committee.hash() });
        let (party, first) = Keying::make(approved, &committee, (&own, None), &task, source).unwrap();
        (party, Some(first))
    };
    let (mut parties, mut messages): (Vec<_>, Vec<_>) = (0..7).map(start).unzip();
    let mut records = Vec::new();
    loop {
        let reply = match desk.round(&messages).unwrap() {
            Turn::Reply(reply) => reply,
            Turn::Done(on, _) => return (on, records),
        };
        for (i, party) in parties.iter_mut().enumerate() {
            messages[i] = Some(match party.round(&reply.to(i)).unwrap() {
                Keyed::Send(message) | Keyed::Leave(message) => message,
                Keyed::Store => {
                    records.push(party.record(&key(i), (&keys[i], None)).unwrap().to_vec());
                    let kept = Kept::read(&key(i), &records[i]).unwrap();
                    world.nodes[i].share = Share::read(&kept.share().write());
                    party.stored(&key(i), &records[i]).unwrap()
                }
            });
        }
    }
}

#[test]
fn blind_writes_on_the_tagged_store() {
    let key = |i| StoreKey::new(&fixed("stores/majority/store key", i as u64)).unwrap();
    let mut world = World::new(7, Seeds::Fixed("stores/majority/tagged"));
    let (on, records) = hosted(&mut world, key);
    // After the pair keys stand the closing hash, the empty old name and the tag.
    let (stored, own) = (&records[VICTIM], key(VICTIM));
    let keys = stored.len() - 64 - encode(&[&[]]).len() - 64 - 64 * 7;
    let (read, count) = read_blind(stored, |b| Kept::read(&own, b).is_some(), keys + 192..keys + 320);
    let figures =
        format!("{} stored bytes in {count} loads, taken as two pair keys, then one batch", read.len());
    let gained = in_the_victims_place(&mut world, &on, &read);
    report(
        "majority Moulin, blind writes on the tagged store of the module for hosts",
        gained,
        false,
        &figures,
    );
}

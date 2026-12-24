//! The ML-KEM seeds, fresh bytes and lasting secrets of a resharing leave no copy in freed heap or in dead stack when
//! a caller moves the states between rounds. Nor do the shares, or the last tags when the caller sends none.
#[path = "../../core/tests/common/mod.rs"]
mod common;
#[path = "../../core/tests/common/search.rs"]
mod search;

use common::clear::{self, Clear};
use graupel::Abort;
use graupel::dealer::{Dealt, deal_with};
use graupel::key::KeyShare;
use graupel::table::Table;
use graupel_reshare::{Committee, Coordinator, NewStored, kem_public_key, start_new, start_old};
use harness::seed::fixed;
use search::{Search, Sought, boxed, in_freed_heap, sought};
#[cfg(target_os = "linux")]
use std::collections::HashSet;

#[global_allocator]
static SEARCH: Search = Search;

/// A key of 2 of 3 that moves from parties 1 and 3 to 2 of 4, with the secrets of three old and four new parties.
struct World {
    dealt: Dealt,
    table: Table<Clear>,
    old: Committee,
    new: Committee,
    hosts: Vec<[u8; 64]>,
    fresh: Vec<[u8; 48]>,
    lasting: Vec<[u8; 32]>,
}

fn world() -> World {
    let hosts: Vec<[u8; 64]> = (0..7).map(|k| fixed("host", k)).collect();
    let committee = |order, hosts: &[[u8; 64]]| Committee {
        threshold: 2,
        order,
        keys: hosts.iter().map(kem_public_key).collect(),
    };
    let (old, new) = (committee(0, &hosts[..3]), committee(1, &hosts[3..]));
    let mut dealt = deal_with(2, 3, &fixed("graupel/wipe key", 0), &mut |secrets, table| {
        table.extend_from_slice(&clear::part(secrets))
    });
    old.register(&mut dealt).unwrap();
    let table = Table::load_with(&dealt.table, Clear::load).unwrap();
    let (fresh, lasting) =
        ((0..7).map(|k| fixed("fresh", k)).collect(), (0..7).map(|k| fixed("lasting", k)).collect());
    World { dealt, table, old, new, hosts, fresh, lasting }
}

/// The secret of the last capsule to the last new party, which keys its pair with the party before it.
fn last_secret(w: &World) -> [u8; 32] {
    let group = &w.dealt.group;
    let (mut coordinator, task) = Coordinator::start(group, &w.old, &w.new, &[1, 3]).unwrap();
    let old = |k: usize| start_old(&w.dealt.shares[k], &w.hosts[k], &w.old, &w.new, &task, &w.fresh[k]);
    let new = |k: usize| {
        start_new(
            &w.hosts[k],
            &w.lasting[k],
            k as u8 - 2,
            &[],
            group,
            &w.table,
            &w.old,
            &w.new,
            &task,
            &w.fresh[k],
        )
    };
    let messages: Vec<_> =
        [0, 2].map(|k| old(k).unwrap().1).into_iter().chain((3..7).map(|k| new(k).unwrap().1)).collect();
    let reply = coordinator.greetings(&messages).unwrap().pop().unwrap();
    *kem::decapsulate(kem::Set::MlKem1024, &w.hosts[6], &reply[reply.len() - 1_568..]).unwrap()
}

const LEFT: &[u8] = b"a value that a call left behind.";

/// Each state's step on its reply, out of a box. If refuse holds, one state takes an empty reply after a value was left
/// on the stack, and the run ends. The step refuses at once, so that no deep call covers the value.
fn step<S, T>(
    states: Vec<S>,
    replies: &[Vec<u8>],
    refuse: bool,
    f: impl Fn(S, &[u8]) -> Result<(T, Vec<u8>), Abort>,
) -> Option<(Vec<T>, Vec<Vec<u8>>)> {
    let mut states = boxed(states);
    if refuse {
        let state = states.pop().unwrap();
        search::leave(LEFT);
        assert!(f(*state, &[]).is_err());
        return None;
    }
    Some(states.into_iter().zip(replies).map(|(state, reply)| f(*state, reply).unwrap()).unzip())
}

/// Runs this many rounds, and drops all states. After seven it gives the last party's share and record of tags, and
/// after eight the record has been sealed and loaded. No last message leaves.
#[inline(never)]
fn run(w: &World, rounds: usize) -> Option<(KeyShare, NewStored)> {
    run_with(w, rounds, true, 0)
}

/// The same. With no new parties in the last of the first two rounds, no later wipe covers the old signers' frames.
/// The seven steps on replies count from 1, and step number refused refuses.
#[inline(never)]
fn run_with(w: &World, rounds: usize, new_last: bool, refused: usize) -> Option<(KeyShare, NewStored)> {
    let (group, ring) = (&w.dealt.group, w.table.ring());
    let (mut coordinator, task) = Coordinator::start(group, &w.old, &w.new, &[1, 3]).unwrap();
    let old =
        |k: usize| start_old(&w.dealt.shares[k], &w.hosts[k], &w.old, &w.new, &task, &w.fresh[k]).unwrap();
    let new = |k: usize| {
        let (host, index) = (&w.hosts[k], k as u8 - 2);
        start_new(host, &w.lasting[k], index, &[], group, &w.table, &w.old, &w.new, &task, &w.fresh[k])
            .unwrap()
    };
    let (olds, mut messages): (Vec<_>, Vec<_>) = [0, 2].into_iter().map(old).unzip();
    (rounds > 1 || new_last).then_some(())?;
    let (news, more): (Vec<_>, Vec<_>) = (3..7).map(new).unzip();
    (rounds > 1).then_some(())?;
    messages.extend(more);
    let replies = coordinator.greetings(&messages).unwrap();
    let (olds, mut messages) = step(olds, &replies[..2], refused == 1, |s, r| s.join(r))?;
    (rounds > 2 || new_last).then_some(())?;
    let (news, more) = step(news, &replies[2..], refused == 2, |s, r| s.join(r))?;
    (rounds > 2).then_some(())?;
    messages.extend(more);
    let replies = coordinator.joined(&messages).unwrap();
    let (_, messages) = step(olds, &replies, refused == 3, |s, r| Ok(((), s.deal(ring, r)?)))?;
    (rounds > 3).then_some(())?;
    let replies = coordinator.dealt(&messages).unwrap();
    let (news, messages) = step(news, &replies, refused == 4, |s, r| s.add(ring, r))?;
    (rounds > 4).then_some(())?;
    let replies = vec![coordinator.fresh(&messages).unwrap(); 4];
    let (news, messages) = step(news, &replies, refused == 5, |s, r| s.weigh(r))?;
    (rounds > 5).then_some(())?;
    let replies = coordinator.weighed(&messages).unwrap();
    let (news, messages) = step(news, &replies, refused == 6, |s, r| s.list(&w.table, r))?;
    (rounds > 6).then_some(())?;
    let lists = vec![coordinator.lists(&messages).unwrap().0; 4];
    let (mut stored, _) = step(news, &lists, refused == 7, |s, r| {
        let (share, kept, tags) = s.store(ring, &[], r)?;
        drop(tags);
        if rounds == 7 {
            return Ok(((share, kept), Vec::new()));
        }
        let name = graupel::mark::name(&share);
        let loaded = NewStored::unseal(&kept.sealed(&name), &name)?;
        Ok(((share, loaded), Vec::new()))
    })?;
    stored.pop()
}

/// The three tags that the last party owes, and the first and the last that it expects, which other parties owe.
fn last_tags(kept: &NewStored) -> Sought {
    let record = kept.encode();
    assert_eq!((record.len(), &record[66..162]), (258, kept.sent()));
    sought(&[&record[66..], &record[98..], &record[130..], &record[162..], &record[226..]])
}

/// The secrets of the last old signer: its seed, fresh bytes, coin key and key with the first party.
fn old_secrets(w: &World) -> Sought {
    let share = &w.dealt.shares[2];
    sought(&[&w.hosts[2], &w.hosts[2][32..], &w.fresh[2], share.coin_key(), share.pair_keys()])
}

fn bytes(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|word| word.to_le_bytes()).collect()
}

/// The share of the last old signer under its Lagrange weight, which is what it deals.
fn weighted(w: &World) -> Vec<u32> {
    let mut share = w.dealt.shares[2].share().to_vec();
    w.table.ring().scale(&mut share, &graupel::sharing::lagrange(&[1, 3], 0, 3));
    share
}

#[test]
fn no_freed_block_holds_a_secret_of_the_run() {
    let w = world();
    let share = run(&w, 7).unwrap().0;
    let old = old_secrets(&w);
    let new = sought(&[&w.hosts[6], &w.hosts[6][32..], &w.fresh[6], &w.lasting[6], &last_secret(&w)]);
    let packed = graupel::sharing::write(share.share());
    let words = bytes(&share.share()[..8]);
    let stored = sought(&[share.coin_key(), share.pair_keys(), &packed, &packed[1 << 18..], &words]);
    let (ring, held, weighted) = (w.table.ring(), w.dealt.shares[2].share(), weighted(&w));
    let (old_slots, new_slots) = (ring.from_residues(held), ring.from_residues(share.share()));
    let forms = [held, &weighted, &old_slots, &new_slots].map(|form| bytes(&form[..4]));
    let shares = sought(&[&forms[0], &forms[1], &forms[2], &forms[3], &graupel::sharing::write(held)]);
    for list in [old, new, stored, shares] {
        assert_eq!(in_freed_heap(list, || drop(run(&w, 8))), 0);
    }
    // The control: a plain copy is found.
    assert_eq!(in_freed_heap(new, || drop(std::hint::black_box(w.hosts[6].to_vec()))), 1);
}

#[test]
fn no_freed_block_holds_a_tag_that_was_not_sent() {
    let w = world();
    let kept = run(&w, 7).unwrap().1;
    let tags = last_tags(&kept);
    assert_eq!(in_freed_heap(tags, || drop(run(&w, 8))), 0);
    // The control: the copy that a caller makes to send them is found.
    assert_eq!(in_freed_heap(tags, || drop(std::hint::black_box(kept.sent().to_vec()))), 1);
}

#[cfg(target_os = "linux")]
#[test]
fn no_dead_stack_holds_a_secret_of_the_run() {
    let w = world();
    let (share, kept) = run(&w, 7).unwrap();
    let old = old_secrets(&w);
    let new = sought(&[&w.hosts[6], &w.hosts[6][32..], &w.fresh[6], &w.lasting[6], &last_secret(&w)]);
    let stored = sought(&[share.coin_key(), share.pair_keys(), &share.pair_keys()[64..]]);
    for rounds in 1..=8 {
        for (k, list) in [old, new, stored, last_tags(&kept)].into_iter().enumerate() {
            assert!(!search::in_dead_stack(list, || drop(run(&w, rounds))), "list {k} after round {rounds}");
        }
    }
    for rounds in 1..=2 {
        assert!(
            !search::in_dead_stack(old, || drop(run_with(&w, rounds, false, 0))),
            "old signers, round {rounds}"
        );
    }
    let seed = sought(&[&w.hosts[6], &w.hosts[6][32..]]);
    assert!(!search::in_dead_stack(seed, || drop(kem_public_key(&w.hosts[6]))), "the seed of a key");
    assert!(search::in_dead_stack(new, || search::leave(&w.hosts[6])));
}

/// Each run of eight bytes of a share, as residues, in slots and packed.
#[cfg(target_os = "linux")]
fn pieces(w: &World, share: &[u32]) -> HashSet<[u8; 8]> {
    let forms =
        [bytes(share), bytes(&w.table.ring().from_residues(share)), graupel::sharing::write(share).to_vec()];
    forms.iter().flat_map(|form| form.windows(8).map(|piece| piece.try_into().unwrap())).collect()
}

/// Whether one of these pieces lies in dead stack after the work, which runs on a new thread.
#[cfg(target_os = "linux")]
fn piece_in_dead_stack(pieces: &HashSet<[u8; 8]>, work: impl FnOnce() + Send) -> bool {
    use std::os::unix::fs::FileExt;
    let search = || {
        let (memory, mut bytes) = (std::fs::File::open("/proc/self/mem").unwrap(), vec![0; 4 << 20]);
        work();
        memory.read_exact_at(&mut bytes, std::ptr::from_ref(&memory) as u64 - (4 << 20)).unwrap();
        bytes.windows(8).any(|piece| pieces.contains(piece))
    };
    let thread = std::thread::Builder::new().stack_size(16 << 20);
    std::thread::scope(|scope| thread.spawn_scoped(scope, search).unwrap().join().unwrap())
}

#[cfg(target_os = "linux")]
#[test]
fn no_dead_stack_holds_a_piece_of_a_share() {
    let w = world();
    let new = run(&w, 7).unwrap().0;
    for (k, share) in [w.dealt.shares[2].share(), &weighted(&w), new.share()].into_iter().enumerate() {
        let pieces = pieces(&w, share);
        for rounds in 1..=8 {
            assert!(
                !piece_in_dead_stack(&pieces, || drop(run(&w, rounds))),
                "share {k} after round {rounds}"
            );
        }
        for rounds in 1..=2 {
            let old_last = || drop(run_with(&w, rounds, false, 0));
            assert!(!piece_in_dead_stack(&pieces, old_last), "share {k}, old signers, round {rounds}");
        }
        let packed = graupel::sharing::write(share);
        assert!(
            piece_in_dead_stack(&pieces, || search::leave(&packed[1_001..1_009])),
            "the control is found"
        );
    }
}

#[cfg(target_os = "linux")]
#[test]
fn each_step_overwrites_its_own_stack() {
    let w = world();
    let (mut share, kept) = run(&w, 7).unwrap();
    let left = |work: &mut (dyn FnMut() + Send)| search::in_dead_stack(sought(&[LEFT]), work);
    let after = |call: &mut (dyn FnMut() + Send)| {
        left(&mut || {
            search::leave(LEFT);
            call();
        })
    };
    assert!(after(&mut || ()), "the control is found");
    for refused in 1..=7 {
        assert!(!left(&mut || assert!(run_with(&w, 7, true, refused).is_none())), "step {refused}");
    }
    let (group, host, seed) = (&w.dealt.group, &w.hosts[3], &w.fresh[3]);
    let old = || start_old(&w.dealt.shares[0], &w.hosts[0], &w.old, &w.new, &[], seed);
    let new = || start_new(host, &w.lasting[3], 1, &[], group, &w.table, &w.old, &w.new, &[], seed);
    assert!(!after(&mut || assert!(old().is_err())), "start_old");
    assert!(!after(&mut || assert!(new().is_err())), "start_new");
    assert!(!after(&mut || assert!(kept.finish(&mut share, &[]).is_err())), "finish");
    // Either wipe serves here: that of the call, or that of common/kem below it.
    assert!(!after(&mut || drop(kem_public_key(host))), "kem_public_key");
}

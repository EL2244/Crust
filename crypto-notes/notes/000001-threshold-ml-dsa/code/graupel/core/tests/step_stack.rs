//! What each single call of a party leaves in dead stack. Each call runs on a new thread with a painted stack, so no
//! later wipe hides a step that lacks its own.
#![cfg(target_os = "linux")]
mod common;

use common::clear::{self, Clear};
use graupel::commit::OPENER;
use graupel::dealer::{Dealt, deal, deal_with};
use graupel::engine::{Engine, NONCE, public_vectors};
use graupel::fips::{LEN_L, Q};
use graupel::key::{GroupKey, KeyShare};
use graupel::party::{self, Approval};
use graupel::sampler::{self, DITHER_Y, round_noisily};
use graupel::session::Task;
use graupel::sharing::Weighted;
use graupel::table::Table;
use graupel::{Abort, coordinator, hash, mark, stored};
use harness::seed::fixed;
use std::collections::HashSet;
use std::hint::black_box;
use std::os::unix::fs::FileExt;

/// Bytes of stack that are read, more than any call uses.
const DEPTH: usize = 2 << 20;
const PAINT: u8 = 0xa5;
/// The bytes that a step of the protocol overwrites, and those that a call on a record overwrites.
const STEP: usize = 1 << 19;
const RECORD: usize = 1 << 14;

#[inline(never)]
fn here() -> u64 {
    let x = 0u8;
    black_box(&raw const x) as u64
}

#[inline(never)]
fn paint() {
    black_box(&mut [PAINT; DEPTH + (1 << 16)]);
}

/// Calls f below some room, which the read of the stack then takes for its own frames.
#[inline(never)]
fn below_room(f: &mut dyn FnMut()) -> u64 {
    let room = [0u8; 1 << 14];
    black_box(&room);
    let top = here();
    black_box(f)();
    black_box(&room);
    top
}

/// The result of a call on a state, and the stack below its caller afterwards, lowest byte first.
fn dead<S: Send, T: Send>(state: S, call: impl Fn(S) -> T + Sync) -> (T, Vec<u8>) {
    // State and result lie with this thread, so that no call of the allocator follows and covers what is left.
    let (mut state, mut out) = (Some(state), None);
    let read = || {
        let (memory, mut stack) = (std::fs::File::open("/proc/self/mem").unwrap(), vec![0; DEPTH]);
        paint();
        let top = below_room(&mut || out = Some(call(state.take().unwrap())));
        memory.read_exact_at(&mut stack, top - DEPTH as u64).unwrap();
        stack
    };
    let thread = std::thread::Builder::new().stack_size(8 << 20);
    let stack = std::thread::scope(|scope| thread.spawn_scoped(scope, read).unwrap().join().unwrap());
    (out.unwrap(), stack)
}

/// The zero bytes in a row at the lowest place that the call wrote. The frame of a wipe leaves some bytes below them.
fn zeros_at_the_bottom(stack: &[u8]) -> usize {
    let lowest = stack.iter().position(|&b| b != PAINT).unwrap();
    let run = |from: usize| stack[from..].iter().take_while(|&&b| b == 0).count();
    (lowest..stack.len().min(lowest + 128)).map(run).max().unwrap()
}

/// Each 7 bytes in a row of a party's secrets (two residues of a stored share), and each two values in a row of y.
struct Secrets {
    strings: HashSet<[u8; 7]>,
    y: HashSet<[u8; 16]>,
}

/// Strings with many zeros also stand in public values.
fn strings(list: &[u8]) -> impl Iterator<Item = [u8; 7]> {
    let rich = list.windows(7).filter(|w| w.iter().filter(|&&b| b != 0).count() >= 6);
    rich.map(|w| w.try_into().unwrap())
}

impl Secrets {
    fn of<E>(share: &KeyShare, table: &Table<E>, fresh: &[u8]) -> Self {
        let record = share.encode();
        let weighted = Weighted::new(table.ring(), share.share(), &SIGNERS, share.party());
        let bytes = |words: &[u32]| words.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>();
        // The group key and the number stand before the secrets of a record, and 137 public bytes after them.
        let secret = &record[GroupKey::BYTES + 1..record.len() - 137];
        let lists = [secret, &bytes(share.share()), &bytes(weighted.slots()), fresh];
        Self { strings: lists.into_iter().flat_map(strings).collect(), y: HashSet::new() }
    }

    /// Adds y and the opener of each attempt of a batch, formed as the party forms them. Gives the commitments.
    fn add_attempts(&mut self, share: &KeyShare, fresh: &[u8], id: &[u8; 64], x: &[u128]) -> Vec<u8> {
        let mut commitments = Vec::new();
        for (k, x) in x.chunks(NONCE).enumerate() {
            let draw = |purpose, length| {
                hash::draw(share.coin_key(), share.party(), fresh, purpose, k, id, None, length)
            };
            let y = round_noisily(&draw(b"y", sampler::BYTES * LEN_L), DITHER_Y, &x[..LEN_L], Q);
            self.y.extend(y.windows(2).map(|w| (w[0] as u128 | (w[1] as u128) << 64).to_le_bytes()));
            let opener = draw(b"opener", OPENER);
            self.strings.extend(strings(&opener));
            commitments.extend(hash::commit_w(id, k, share.party(), &opener).0);
        }
        commitments
    }

    fn found(&self, stack: &[u8]) -> usize {
        let written = &stack[stack.iter().position(|&b| b != PAINT).unwrap()..];
        written.windows(7).filter(|w| self.strings.contains(*w)).count()
            + written.windows(16).filter(|w| self.y.contains(*w)).count()
    }

    /// The call left none of them, and overwrote this many bytes from the lowest one that it wrote. The caller's next
    /// frames take the top of these.
    fn check(&self, name: &str, wipes: usize, stack: &[u8]) {
        let (found, zeros) = (self.found(stack), zeros_at_the_bottom(stack));
        assert!(found == 0 && zeros + 1024 >= wipes, "{name}: {found} found, {zeros} zeros");
    }

    fn call<S: Send, T: Send>(&self, name: &str, wipes: usize, state: S, call: impl Fn(S) -> T + Sync) -> T {
        let (out, stack) = dead(state, call);
        self.check(name, wipes, &stack);
        out
    }
}

const SIGNERS: [u8; 2] = [1, 3];

/// One batch with a refused request, a session to its end and two that are given up.
fn each_step<E: Engine + Sync>(dealt: &Dealt, table: &Table<E>)
where
    E::Attempt: Send,
{
    let (shares, fresh) =
        ([&dealt.shares[0], &dealt.shares[2]], [fixed::<48>("fresh", 1), fixed("fresh", 3)]);
    let mut secrets = [0, 1].map(|i| Secrets::of(shares[i], table, &fresh[i]));
    // The step at each signer.
    macro_rules! both {
        ($name:literal, $wipes:expr, $states:expr, $call:expr) => {
            $states.into_iter().zip(&secrets).map(|(state, own)| own.call($name, $wipes, state, $call))
        };
    }
    let (started, task) = coordinator::start(&dealt.group, 1, &SIGNERS).unwrap();
    let start = |i: usize| party::start(shares[i], table, &task, &fresh[i]).unwrap();
    let (states, replies): (Vec<_>, Vec<_>) = both!("P1", STEP, [0, 1], start).unzip();
    let (listed, commitments) = started.list_commitments(&replies).unwrap();
    let (states, replies): (Vec<_>, Vec<_>) =
        both!("P2", STEP, states, |s| s.open_coin(&commitments).unwrap()).unzip();
    let (listed, openers) = listed.list_openers(&replies).unwrap();
    let commit = |s: party::CoinOpened| s.commit_nonces(table, &openers).unwrap();
    let ((states, replies), stacks): ((Vec<_>, Vec<_>), Vec<_>) =
        states.into_iter().map(|s| dead(s, commit)).unzip();
    let coin = Task::decode(&dealt.group, &task).unwrap().coin(&commitments, &openers).unwrap();
    let block = table.engine().evaluate(&public_vectors(&hash::block_id(&coin, 0)));
    for i in 0..2 {
        let weighted = Weighted::new(table.ring(), shares[i].share(), &SIGNERS, SIGNERS[i]);
        let x = table.engine().nonce_shares(&block, weighted.slots(), weighted.first());
        let id = replies[i][..64].try_into().unwrap();
        let commitments = secrets[i].add_attempts(shares[i], &fresh[i], id, &x);
        assert_eq!(commitments, replies[i][64..64 + commitments.len()]);
        secrets[i].check("P3", STEP, &stacks[i]);
    }
    let (batch, reply) = listed.collect(&replies).unwrap();
    let parties: Vec<_> = both!("end", STEP, states, |s| s.finish(&reply).unwrap()).collect();
    let approval = common::approve(&parties[0], b"", b"m");
    let parties: Vec<_> =
        both!("R1 refused", STEP, parties, |p| p.open_w(&[0; 65], &approval).err().unwrap().batch).collect();

    let (requested, request) = batch.request(&[0, 1, 2], b"", b"m").unwrap();
    let (states, replies): (Vec<_>, Vec<_>) =
        both!("R1", STEP, parties, |p| p.open_w(&request, &approval).unwrap()).unzip();
    let (picked, reply) = requested.list_openers(&replies).unwrap();
    let (states, replies): (Vec<_>, Vec<_>) =
        both!("R2", STEP, states, |s| s.share_statistic(table, &reply).unwrap()).unzip();
    let (returned, reply) = picked.return_v(&replies).unwrap();
    assert!(!reply.is_empty(), "an attempt is live");
    let (parties, replies): (Vec<_>, Vec<_>) =
        both!("R3", STEP, states, |s| s.respond(table, &reply).unwrap()).unzip();
    let batch = returned.finish(&replies).unwrap().0;

    let (requested, request) = batch.request(&[3], b"", b"m").unwrap();
    let states = parties.into_iter().map(|p| p.open_w(&request, &approval).unwrap().0);
    let parties: Vec<_> = both!("given up after R1", STEP, states, |s| s.abandon()).collect();
    let (requested, request) = requested.abandon().request(&[4, 5, 6], b"", b"m").unwrap();
    let (states, replies): (Vec<_>, Vec<_>) =
        parties.into_iter().map(|p| p.open_w(&request, &approval).unwrap()).unzip();
    let reply = requested.list_openers(&replies).unwrap().1;
    let states = states.into_iter().map(|s| s.share_statistic(table, &reply).unwrap().0);
    let parties: Vec<_> = both!("given up after R2", STEP, states, |s| s.abandon()).collect();
    both!("dropped", 0, parties, drop).for_each(drop);
}

fn clear_key() -> (Dealt, Table<Clear>) {
    let dealt = deal_with(2, 3, &fixed("graupel/wipe key", 0), &mut |secrets, table| {
        table.extend_from_slice(&clear::part(secrets))
    });
    let table = Table::load_with(&dealt.table, Clear::load).unwrap();
    (dealt, table)
}

#[test]
fn each_step_overwrites_its_frames() {
    let (dealt, table) = clear_key();
    each_step(&dealt, &table);
}

/// A step that refuses drops the secrets of its batch, and overwrites its frames as a step that passes does.
#[test]
fn each_refusal_overwrites_its_frames() {
    let (dealt, table) = clear_key();
    let other = deal_with(2, 3, &fixed("graupel/wipe key", 2), &mut |secrets, table| {
        table.extend_from_slice(&clear::part(secrets))
    });
    let other = Table::load_with(&other.table, Clear::load).unwrap();
    let (share, fresh) = (&dealt.shares[0], [fixed::<48>("fresh", 1), fixed("fresh", 3)]);
    let mut secrets = Secrets::of(share, &table, &fresh[0]);
    let changed = |bytes: &[u8], at: usize| {
        let mut bytes = bytes.to_vec();
        bytes[at] ^= 1;
        bytes
    };
    let (started, task) = coordinator::start(&dealt.group, 1, &SIGNERS).unwrap();
    let p1 = |i: usize| party::start(&dealt.shares[2 * i], &table, &task, &fresh[i]).unwrap();
    let (listed, commitments) = started.list_commitments(&[p1(0).1, p1(1).1]).unwrap();
    let p2 = |i| p1(i).0.open_coin(&commitments).unwrap();
    let (listed, openers) = listed.list_openers(&[p2(0).1, p2(1).1]).unwrap();
    let p3 = |i| p2(i).0.commit_nonces(&table, &openers).unwrap();
    let (batch, sums) = listed.collect(&[p3(0).1, p3(1).1]).unwrap();
    let end = |i| p3(i).0.finish(&sums).unwrap();
    let coin = Task::decode(&dealt.group, &task).unwrap().coin(&commitments, &openers).unwrap();
    let block = table.engine().evaluate(&public_vectors(&hash::block_id(&coin, 0)));
    let weighted = Weighted::new(table.ring(), share.share(), &SIGNERS, 1);
    let x = table.engine().nonce_shares(&block, weighted.slots(), weighted.first());
    secrets.add_attempts(share, &fresh[0], end(0).id(), &x);
    let (approval, (requested, request)) =
        (common::approve(&end(0), b"", b"m"), batch.request(&[0, 1], b"", b"m").unwrap());
    let r1 = |i| end(i).open_w(&request, &approval).unwrap();
    let listed = requested.list_openers(&[r1(0).1, r1(1).1]).unwrap().1;

    let aborts = [
        secrets.call("P1", STEP, &other, |other| party::start(share, other, &task, &fresh[0]).err()),
        secrets.call("P2", STEP, p1(0).0, |s| s.open_coin(&changed(&commitments, 0)).err()),
        secrets.call("P3", STEP, p2(0).0, |s| s.commit_nonces(&table, &changed(&openers, OPENER)).err()),
        secrets.call("end", STEP, p3(0).0, |s| s.finish(&changed(&sums, 0)).err()),
        secrets.call("R2", STEP, r1(0).0, |s| s.share_statistic(&table, &changed(&listed, 3 * OPENER)).err()),
        secrets.call("R3", STEP, r1(0).0.share_statistic(&table, &listed).unwrap().0, |s| {
            s.respond(&table, &[0xff; 10]).err()
        }),
    ];
    use Abort::{BadOpening, Malformed, OwnEntryChanged, WrongTable};
    assert_eq!(
        aborts,
        [WrongTable, OwnEntryChanged, BadOpening, OwnEntryChanged, BadOpening, Malformed].map(Some)
    );
}

#[test]
#[ignore = "deals a whole table and evaluates a block three times"]
fn each_step_overwrites_its_frames_on_the_homomorphic_engine() {
    let dealt = deal(2, 3, &fixed("graupel/wipe key", 1));
    each_step(&dealt, &Table::load(&dealt.table).unwrap());
}

#[test]
fn calls_on_a_record_leave_no_secret() {
    let (dealt, table) = clear_key();
    let share = &dealt.shares[2];
    let secrets = Secrets::of(share, &table, &[]);
    let record = secrets.call("encode", RECORD, share, KeyShare::encode);
    let sealed = secrets.call("seal", RECORD, &record, |record| stored::seal(record));
    assert_eq!(sealed, secrets.call("sealed", RECORD, share, KeyShare::sealed));
    secrets.call("open", RECORD, &sealed, |sealed| stored::open(sealed).unwrap());
    secrets.call("decode", RECORD, &record, |record| KeyShare::decode(record).unwrap());
    secrets.call("unseal_dealt", RECORD, &sealed, |sealed| KeyShare::unseal_dealt(sealed).unwrap());
    let mut loaded = secrets.call("unseal", RECORD, &sealed, |sealed| KeyShare::unseal(sealed).unwrap());
    // A record that is refused once its share and keys have been read.
    let mut erased = record.to_vec();
    let coin_key = erased.len() - 137 - 32;
    erased[coin_key..coin_key + 32].fill(0);
    secrets.call("decode refused", RECORD, &erased, |erased| KeyShare::decode(erased).err().unwrap());
    let stored = secrets.call("to_store", RECORD, share, |share| mark::to_store(share).unwrap());
    secrets.call("restore", RECORD, &mut loaded, |loaded| mark::restore(loaded, &stored).unwrap());
    secrets.call("key_file", 0, share, |share| Approval::key_file(share, &SIGNERS).unwrap());
    secrets.call("dropped", 0, loaded, drop);
}

#[test]
fn the_controls_are_seen() {
    let (dealt, table) = clear_key();
    let (share, fresh) = (&dealt.shares[2], fixed::<48>("fresh", 3));
    let secrets = Secrets::of(share, &table, &fresh);
    // Eight bytes of each kind of secret.
    let words = |x: &[u32]| (x[0] as u64 | (x[1] as u64) << 32).to_le_bytes();
    let (record, weighted) = (share.encode(), Weighted::new(table.ring(), share.share(), &SIGNERS, 3));
    let first = |bytes: &[u8]| -> [u8; 8] { bytes[..8].try_into().unwrap() };
    let packed = first(&record[GroupKey::BYTES + 1..]);
    let keys = [first(share.pair_keys()), first(share.coin_key()), first(&fresh)];
    for left in [packed, words(share.share()), words(weighted.slots())].into_iter().chain(keys) {
        assert!(secrets.found(&dead(&left, |left| black_box(&mut [*left; 64]).len()).1) > 0);
    }
    // A hash with no wipe but that of its permutation (8 KiB at most), and a wipe that is shorter than the frames
    // below it. Neither passes for the wipe of a call on a record.
    let draw = |_| hash::draw(share.coin_key(), 3, &fresh, b"y", 0, &[0; 64], None, 64);
    assert!(zeros_at_the_bottom(&dead((), draw).1) + 1024 < RECORD);
    let deep = || black_box(&mut [1u8; 2 * RECORD])[0];
    assert!(zeros_at_the_bottom(&dead((), |_| ct::wiping::<RECORD, _>(deep)).1) < 128);
    assert!(zeros_at_the_bottom(&dead((), |_| ct::wiping::<{ 3 * RECORD }, _>(deep)).1) > 2 * RECORD);
}

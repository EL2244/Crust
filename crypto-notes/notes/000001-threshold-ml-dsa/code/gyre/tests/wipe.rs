//! No key of a batch stays in memory that a member has freed, and none that disclosure would show stays after the lock.
//! An allocator notes the blocks that party 1 frees or takes under watch, and the test looks for the keys in them.
#![allow(unsafe_code)]
#[path = "../examples/support/net.rs"]
mod net;
use gyre::Held;
use gyre::hash::{
    batch_seed, dealt_key, digest, hedge, hedge_seed, link_kem_seed, nonce, pad_half, session_seed,
    spare_seed, tag_key,
};
use gyre::member::{Member, shape_of};
use gyre::message::{DEAL, HEADER, MASK, OBJECT, OF_HEADER, OF_PARCEL, OF_STORED, PARTS, START};
use gyre::task::{ID_SIG_BYTES, Kind, Task};
use gyre::transport::{SEAL_BYTES, link_to};
use harness::Meter;
use harness::seed::Seeds;
use net::{Net, Party};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use std::sync::Mutex;

thread_local! {
    static WATCHED: Cell<bool> = const { Cell::new(false) };
    static BUSY: Cell<bool> = const { Cell::new(false) };
}
/// Copies of the blocks that party 1 freed, and the blocks that it holds, by address.
static FREED: Mutex<Vec<Vec<u8>>> = Mutex::new(Vec::new());
static HELD: Mutex<BTreeMap<usize, usize>> = Mutex::new(BTreeMap::new());
/// The body of each message that started a batch of party 1.
static STARTS: Mutex<Vec<Vec<u8>>> = Mutex::new(Vec::new());
/// The tests share these records, so they run one at a time.
static TURN: Mutex<()> = Mutex::new(());

/// Runs a call with the watch off, so that the allocator's own records are not watched.
fn unwatched<T>(call: impl FnOnce() -> T) -> T {
    let was = WATCHED.try_with(|w| w.replace(false)).unwrap_or(false);
    let out = call();
    let _ = WATCHED.try_with(|w| w.set(was));
    out
}

fn watching<T>(call: impl FnOnce() -> T) -> T {
    WATCHED.set(true);
    let out = call();
    WATCHED.set(false);
    out
}

fn watched() -> bool {
    WATCHED.try_with(|w| w.get()).unwrap_or(false)
}

/// Runs the allocator's bookkeeping once on a thread: a block that the bookkeeping itself takes or frees is not noted.
fn book(call: impl FnOnce()) {
    if BUSY.try_with(|b| b.replace(true)) == Ok(false) {
        unwatched(call);
        let _ = BUSY.try_with(|b| b.set(false));
    }
}

struct Scan;

unsafe impl GlobalAlloc for Scan {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let p = unsafe { System.alloc_zeroed(layout) };
        if watched() {
            book(|| {
                HELD.lock().unwrap().insert(p as usize, layout.size());
            });
        }
        p
    }

    unsafe fn dealloc(&self, p: *mut u8, layout: Layout) {
        let on = watched();
        book(|| {
            let held = HELD.lock().unwrap().remove(&(p as usize)).is_some();
            // SAFETY: the block is freed only below. Unset bytes are read too, outside Rust's rules.
            let bytes = unsafe { std::slice::from_raw_parts(p, layout.size()) };
            if (on || held) && bytes.iter().any(|&b| b != 0) {
                FREED.lock().unwrap().push(bytes.to_vec());
            }
        });
        unsafe { System.dealloc(p, layout) }
    }

    unsafe fn realloc(&self, p: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        // SAFETY: the new layout keeps the alignment, and both blocks are live while the bytes move.
        let q = unsafe { self.alloc(Layout::from_size_align_unchecked(size, layout.align())) };
        if !q.is_null() {
            unsafe { std::ptr::copy_nonoverlapping(p, q, layout.size().min(size)) };
            unsafe { self.dealloc(p, layout) };
        }
        q
    }
}

#[global_allocator]
static SCAN: Scan = Scan;

/// The bytes of a member and of all blocks that party 1 holds.
fn live(member: &Member) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    book(|| {
        // SAFETY: the borrow and the lock keep the bytes live. Unset ones are read too, outside Rust's rules.
        let own =
            unsafe { std::slice::from_raw_parts(member as *const Member as *const u8, size_of::<Member>()) };
        let held = HELD.lock().unwrap();
        out.push(own.to_vec());
        for (&p, &n) in held.iter() {
            // SAFETY: as above.
            out.push(unsafe { std::slice::from_raw_parts(p as *const u8, n) }.to_vec());
        }
    });
    out
}

/// A key of 32 bytes or more, with its name.
type Key = (&'static str, Vec<u8>);

fn holds(blocks: &[Vec<u8>], key: &Key) -> bool {
    !found(blocks, std::slice::from_ref(key)).is_empty()
}

/// The names of the keys whose first 32 bytes the blocks hold.
fn found(blocks: &[Vec<u8>], keys: &[Key]) -> BTreeSet<&'static str> {
    let (mut starts, head) =
        (vec![false; 1 << 16], |bytes: &[u8]| bytes[0] as usize + 256 * bytes[1] as usize);
    keys.iter().for_each(|key| starts[head(&key.1)] = true);
    let near = blocks.iter().flat_map(|block| block.windows(32)).filter(|w| starts[head(w)]);
    near.flat_map(|w| keys.iter().filter(move |key| key.1[..32] == *w)).map(|key| key.0).collect()
}

fn words(name: &'static str, values: &[u32]) -> Key {
    (name, values[..8].iter().flat_map(|v| v.to_le_bytes()).collect())
}

const ON: net::Plot = |_, delivery| {
    if delivery.get(8) == Some(&START) {
        book(|| STARTS.lock().unwrap().push(delivery[9..].to_vec()));
    }
    WATCHED.with(|w| w.set(true));
    None
};
const OFF: net::Cheat = |p, _, answer| {
    WATCHED.with(|w| w.set(false));
    if answer[0] == MASK {
        p.notes.push(answer.clone());
    }
    Some(answer)
};

/// The keys of party 1 in the last batch: the seeds and pad keys that it holds until the lock, the dealt keys and the
/// batch seed, which go before that, and the tag keys and the hedge seed, which stay. Last come the hedges of its calls.
fn keys(net: &Net, group: &net::Group, task: &Task) -> [Vec<Key>; 4] {
    let start = STARTS.lock().unwrap().last().unwrap().clone();
    let shape = shape_of(task, &start).unwrap();
    let (session, name) = (shape.session, task.name());
    let fresh = |i: u32| net.seeds.get("join", i as usize - 1, net.batches);
    assert_eq!(start[8..72], nonce(&group.links[0], &fresh(1), &name));
    let seed = |i: u32| batch_seed(&group.links[i as usize - 1], &fresh(i), &name);
    let sigma = |i: u32| session_seed(&seed(i), &session, i);
    let (spare, hedged) =
        (spare_seed(&group.links[0], &fresh(1), &name), hedge_seed(&group.links[0], &fresh(1), &name));
    let mut held = vec![("session seed", sigma(1).to_vec()), ("spare seed", spare.to_vec())];
    let (mut gone, mut kept) =
        (vec![("batch seed", seed(1).to_vec())], vec![("hedge seed", hedged.to_vec())]);
    for l in 2..=shape.listed.len() as u32 {
        let (made, got) = (dealt_key(&sigma(1), &session, 1, l), dealt_key(&sigma(l), &session, l, 1));
        let (a, b) = (pad_half(&made, &session, 1, l), pad_half(&got, &session, l, 1));
        gone.extend([("dealt key", made.to_vec()), ("received key", got.to_vec())]);
        held.push(("pad key", (0..32).map(|j| a[j] ^ b[j]).collect()));
        kept.push(("key for own tags", tag_key(&got, &session, l, 1).to_vec()));
        kept.push(("key for tags of others", tag_key(&made, &session, 1, l).to_vec()));
    }
    [held, gone, kept, (0..64).map(|call| ("hedge", hedge(&hedged, call).to_vec())).collect()]
}

/// The test of a batch of 7, in which party 2 signs a header for a parcel to party 1 whose sealed key is false.
fn false_test(net: &Net, task: &Task, start: &[u8], test: &[u8]) -> Vec<u8> {
    let (shape, mut test) = (shape_of(task, &start[9..]).unwrap(), test.to_vec());
    let size = shape.header_len();
    let (header, parcel) = (17 + size + ID_SIG_BYTES, 17 + 7 * (size + ID_SIG_BYTES));
    test[parcel + SEAL_BYTES - 1] ^= 1;
    let named = digest(OF_PARCEL, &test[parcel..parcel + shape.parcel_len(2, 1)]);
    test[header..header + 64].copy_from_slice(&named);
    let what = shape.named(OF_HEADER, 2, &test[header..header + size]);
    let sig = net.parties[1].identity.sign_any(HEADER, &what, &[0; 64]);
    test[header + size..header + size + ID_SIG_BYTES].copy_from_slice(&sig);
    test
}

fn party(net: &mut Net) -> &mut Party {
    &mut net.parties[0]
}

#[test]
fn keys_leave_no_copy_and_go_at_the_lock() {
    let _turn = TURN.lock();
    let (mut meter, mut net) = (Meter::new(7), Net::new(7, Seeds::Fixed("wipe")));
    let mut group = net.group(&[0, 1, 2, 3, 4, 5, 6], 5, 2);
    group.form = gyre::Form::Wide;
    (party(&mut net).plot, party(&mut net).cheat) = (Some(ON), Some(OFF));
    let sharing = net.keygen(&mut meter, &mut group).unwrap();
    let mut all = keys(&net, &group, &Net::task(&group, Kind::Keygen, None, 0, 0)).concat();
    let task = Net::task(&group, Kind::Sign, Some(&sharing), 3, 1);
    let mut batch = net.open(&mut meter, &group, &task).unwrap();
    // The same member again, with its blocks under watch from the start.
    let (link, fresh) = (group.links[0], net.seeds.get("join", 0, net.batches));
    let again = |first: &Party| {
        watching(|| {
            Member::join(
                &first.identity,
                task.clone(),
                1,
                &link,
                Held::Whole(first.share.as_ref().unwrap()),
                &fresh,
            )
        })
        .unwrap()
        .0
    };
    party(&mut net).member = Some(again(party(&mut net)));
    let start = batch.outgoing().swap_remove(0).1;
    net.round(&mut meter, &group, &mut batch);
    let test = batch.outgoing().swap_remove(0).1;
    net.round(&mut meter, &group, &mut batch);
    // Copies of the member end after the hello, the dealing, an objection and the test.
    let objected = false_test(&net, &task, &start, &test);
    for steps in [vec![], vec![&start], vec![&start, &objected], vec![&start, &test]] {
        let (first, mut copy) = (&net.parties[0], again(&net.parties[0]));
        let kinds = steps.iter().map(|step| watching(|| copy.step(Some(&first.identity), step)).unwrap()[0]);
        let expected = [DEAL, if steps.contains(&&objected) { OBJECT } else { PARTS }];
        assert_eq!(kinds.collect::<Vec<_>>(), expected[..steps.len()]);
    }
    // The scan works: after the test the seeds, pad keys and tag keys are held, and the dealt keys are gone.
    let [held, gone, kept, hedges] = keys(&net, &group, &task);
    let before = live(party(&mut net).member.as_ref().unwrap());
    assert!(held.iter().chain(&kept).chain(&hedges[2..3]).all(|key| holds(&before, key)));
    assert_eq!(found(&before, &gone), BTreeSet::new());
    while !matches!(net.round(&mut meter, &group, &mut batch), gyre::coordinator::Event::Ready) {}
    let (parties, messages): (Vec<_>, Vec<_>) = batch.outgoing().into_iter().unzip();
    let ids: Vec<_> = parties.iter().map(|&s| group.places[s as usize - 1]).collect();
    meter.deliver(&ids, &mut net.parties, harness::To::Each(&messages), |_, p, m| p.step(m));
    // After the lock the tag keys and the hedge seed stay, and nothing that disclosure shows.
    let after = live(party(&mut net).member.as_ref().unwrap());
    assert!(kept.iter().all(|key| holds(&after, key)));
    assert_eq!(found(&after, &[&held[..], &gone].concat()), BTreeSet::new());
    // The share, its transforms and the link seed stay too.
    let s1 = &net.parties[0].share.as_ref().unwrap().s1.0;
    let hat = gyre::finish::transformed(&sharing.key, s1);
    let lasting = [
        words("share", s1),
        words("transform of s1", &hat.0),
        words("transform of s2", &hat.0[1280..]),
        ("link seed", link.to_vec()),
    ];
    assert!(lasting.iter().all(|key| holds(&after, key)));
    all.extend([held, gone, kept, hedges, lasting.to_vec()].concat());
    // An attempt that has met its message is erased. Its mask m, which the wide form shows whole, was held before.
    let mut ready = after;
    while net.sign(&mut meter, &mut group, &mut batch, b"m").is_none() {
        batch = net.prepare(&mut meter, &mut group, &task).unwrap();
        ready = live(party(&mut net).member.as_ref().unwrap());
        all.extend(keys(&net, &group, &task).concat());
    }
    let mask = words("mask", &gyre::wire::unpack(party(&mut net).notes.last().unwrap(), 1, 1280).unwrap());
    assert!(holds(&ready, &mask) && !holds(&live(party(&mut net).member.as_ref().unwrap()), &mask));
    all.push(mask);
    // A resharing, which erases the share. Party 1 then takes its gifts once more, under watch.
    let (mut next, sent) = (net.group(&[0, 1, 2, 3, 4, 5, 6], 5, 2), Rc::new(RefCell::new(Vec::new())));
    let noted = sent.clone();
    meter.tamper(move |hop, message| {
        noted.borrow_mut().extend((hop.party == 0 && !hop.from_party).then(|| message.clone()));
        Some(message)
    });
    assert!(net.reshare(&mut meter, &mut group, &mut next, &sharing).unwrap().1);
    let mut task = Net::task(&group, Kind::Reshare, Some(&sharing), 0, 0);
    task.target = Some(next.committee.clone());
    all.extend(keys(&net, &group, &task).concat());
    let take = |gift: &Vec<u8>| {
        watching(|| {
            gyre::receive(&net.parties[0].identity, &task, 1, &next.links[0], Held::Nothing, gift, &[0; 64])
        })
        .ok()
    };
    assert_eq!(sent.borrow().iter().filter_map(take).count(), 1);
    all.push(words("next share", &net.parties[0].share.as_ref().unwrap().s1.0));
    all.push(("next link seed", next.links[0].to_vec()));
    for seed in [&link, &next.links[0]] {
        all.push(("KEM seed", link_kem_seed(seed).to_vec()));
    }
    for (l, to) in (0..7).flat_map(|l| [(l, &group.committee), (l, &next.committee)]) {
        all.push(("link secret", link_to(&link, to.link_key(l as u32 + 1)).unwrap().1.to_vec()));
        all.push(("link secret", link_to(&group.links[l], to.link_key(1)).unwrap().1.to_vec()));
    }
    // No block under watch was freed with one of these keys in it.
    drop(batch);
    let mut freed = Vec::new();
    book(|| freed = std::mem::take(&mut *FREED.lock().unwrap()));
    assert!(net.parties[0].member.is_none() && !freed.is_empty());
    assert_eq!(found(&freed, &all), BTreeSet::new());
}

#[test]
fn a_stored_share_leaves_no_copy_also_if_it_fails_to_decode() {
    let _turn = TURN.lock();
    let values = |n: u32, step: u32| (1..=n).map(|i| i * step % 8_000_000).collect::<Vec<u32>>();
    let (t, mut s1) = (values(1536, 7_919), values(1280, 104_729));
    for (last, reads) in [(0, true), ((1 << 23) - 1, false)] {
        s1[1279] = last;
        let mut stored = [vec![0; 226], gyre::wire::packed(&t), gyre::wire::packed(&s1)].concat();
        stored.extend(digest(OF_STORED, &stored));
        let again = |share: gyre::Share| *share.to_bytes() == stored;
        assert_eq!(watching(|| gyre::Share::from_bytes(&stored).is_some_and(again)), reads);
        let mut freed = Vec::new();
        book(|| freed = std::mem::take(&mut *FREED.lock().unwrap()));
        // The scan works: it finds the public vector t, which nobody wipes.
        let keys = [words("t", &t), words("s1", &s1), ("packed s1", gyre::wire::packed(&s1))];
        assert_eq!(found(&freed, &keys), BTreeSet::from(["t"]));
    }
}

//! No freed block keeps a public key that a call forms again from a seed, since a fault can strike it, a copy of a
//! party's own message, since the message may never leave, or a share or key that the module parts gave.
#![allow(unsafe_code)]
use rime_wider::{
    Abort, HEAD, Heard, KeyGen, LONG_HEAD, Next, Relay, Row, Session, Signer, bound, deal, describe, enrol,
    parts,
};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

thread_local! {
    /// The blocks that this thread freed unwiped, of the size of an identity key and of an enrolment.
    static KEYS: Cell<[usize; 2]> = const { Cell::new([0; 2]) };
    /// Up to 32 bytes that this thread seeks, their number, and the count of its freed blocks that held them.
    static MARK: Cell<([u8; 32], usize, usize)> = const { Cell::new(([0; 32], 0, 0)) };
}

/// An allocator that counts these blocks. Fewer than 32 sought bytes must fill a block.
struct Counts;
// SAFETY: calls pass their layout to System, and a block is read only before it is freed.
unsafe impl GlobalAlloc for Counts {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }
    unsafe fn dealloc(&self, at: *mut u8, layout: Layout) {
        let block = unsafe { std::slice::from_raw_parts(at, layout.size()) };
        if let Some(kind) = [2592, 2592 + 1568].iter().position(|&len| len == block.len()) {
            let mut keys = KEYS.get();
            keys[kind] += usize::from(block.iter().any(|&b| b != 0));
            KEYS.set(keys);
        }
        let (mark, len, count) = MARK.get();
        if (len > 0 && *block == mark[..len]) || (len == 32 && block.windows(32).any(|w| *w == mark)) {
            MARK.set((mark, len, count + 1));
        }
        unsafe { System.dealloc(at, layout) }
    }
}
#[global_allocator]
static COUNTS: Counts = Counts;

fn freed(call: impl FnOnce()) -> [usize; 2] {
    KEYS.set([0; 2]);
    call();
    KEYS.get()
}

/// The blocks with these bytes that a call frees. What the call gives is freed after the count.
fn holding<T>(bytes: &[u8], call: impl FnOnce() -> T) -> usize {
    let (mut mark, len) = ([0; 32], bytes.len().min(32));
    mark[..len].copy_from_slice(&bytes[..len]);
    assert!(mark != [0; 32]);
    MARK.set((mark, len, 0));
    let kept = call();
    let count = MARK.replace(([0; 32], 0, 0)).2;
    drop(kept);
    count
}

fn done<S, T>(heard: Result<Heard<S, T>, Abort>) -> T {
    match heard {
        Ok(Heard::Done(out)) => out,
        _ => panic!("the step must run"),
    }
}

/// One byte for each of the 11 accept bits in two bytes.
fn spread(bits: &[u8]) -> Vec<u8> {
    (0..11).map(|k| bits[k / 8] >> (k % 8) & 1).collect()
}

fn three_of_ten() -> (Row, Vec<Vec<u8>>) {
    (Row::find_form(2, 3, 10, 0, false).unwrap(), (0..10).map(|i| enrol(&[i; 64])).collect())
}

#[test]
fn a_key_that_is_formed_again_is_wiped() {
    let row = Row::find(7, 10, 0).unwrap();
    let keys: Vec<Vec<u8>> = (0..10).map(|i| enrol(&[i; 64])).collect();
    let description = describe(&row, &keys).unwrap();
    // The run forms its enrolment to find it in the description, and its identity key to sign.
    let start = |seed: u8| KeyGen::start(&[seed; 64], 1, &description, &[1; 32]).err();
    assert_eq!(freed(|| assert_eq!(start(0), None)), [0, 0]);
    assert_eq!(freed(|| assert_eq!(start(99), Some(Abort::Refused))), [0, 0]);
    // The allocator sees such blocks, and enrol frees none but the one that it gives.
    assert_eq!(freed(|| drop(keys[0][..2592].to_vec())), [1, 0]);
    assert_eq!(freed(|| drop(enrol(&[0; 64]))), [0, 1]);
}

#[test]
fn a_run_frees_no_copy_of_its_entries() {
    let (row, keys) = three_of_ten();
    let description = describe(&row, &keys).unwrap();
    let start = |i: u8| KeyGen::start(&[i; 64], u16::from(i) + 1, &description, &[1; 32]).unwrap();
    let step = |k: KeyGen, reply: &[u8]| match done(k.on_reply(reply)) {
        Next::Send(k, entry) => (*k, entry),
        Next::Done(..) => panic!("the run goes on"),
    };
    let (mut runs, mut entries): (Vec<_>, Vec<_>) = (0..10).map(start).unzip();
    let (mut relay, mut replies) = (Relay::new(&description).unwrap(), Vec::<Vec<u8>>::new());
    for round in 1..9 {
        // Party 1 plays again up to this entry, and its run is dropped. The places are the start of the body, its
        // second part or the signature, its end, and a place in the signature.
        let again = || replies.iter().fold(start(0), |(k, _), reply| step(k, reply)).1;
        let len = entries[0].len();
        for at in [0, 64, (len - 4627).max(32) - 32, len - 1000] {
            assert_eq!(holding(&entries[0][at..], again), 0, "round {round}, place {at}");
        }
        assert_eq!(holding(&entries[0], || drop(again())), 1, "the control, round {round}");
        if round < 8 {
            replies.push(relay.round(&entries).unwrap());
            (runs, entries) = runs.into_iter().map(|k| step(k, &replies[round - 1])).unzip();
        }
    }
}

#[test]
fn a_deal_frees_no_copy_of_the_padded_seeds() {
    let (row, keys) = three_of_ten();
    let parcel = deal(&row, &keys, &[1; 64]).unwrap().1.swap_remove(0);
    assert_eq!(holding(&parcel[1568..], || deal(&row, &keys, &[1; 64])), 0);
}

#[test]
fn a_session_frees_no_copy_of_a_reply() {
    let (row, keys) = three_of_ten();
    let (record, parcels) = deal(&row, &keys, &[2; 64]).unwrap();
    let load =
        |i: u8| Signer::load(&row, &[i; 64], u16::from(i) + 1, &record, &keys, &parcels[usize::from(i)]);
    let parties: Vec<Signer> = (0..3).map(|i| load(i).unwrap()).collect();
    let g = parties[0].group();
    let played = (0..40).find_map(|number| {
        let ask = Session::ask(g, &[number; 16]);
        let commit = |j: usize| parties[j].on_commit(&ask, &[number; 48]).unwrap();
        let values: Vec<_> = (0..3).map(|j| commit(j).1).collect();
        let mut s = Session::committed(g, 0b111, &[number; 16], &values).unwrap();
        let to_reveal = s.reveal(g, b"", b"m").unwrap();
        let reveal = |j: usize| done(parties[j].on_reveal(commit(j).0, &to_reveal, b"", b"m"));
        let to_flag = s.revealed(g, &[reveal(0).1, reveal(1).1, reveal(2).1]).unwrap();
        let flag = |j: usize| done(parties[j].on_flag(reveal(j).0, &to_flag));
        let to_respond = s.flagged(g, &[flag(0).1, flag(1).1, flag(2).1]).unwrap()?;
        let respond = || done(parties[0].on_respond(flag(0).0, &to_respond));
        let bits = flag(0).1.split_off(LONG_HEAD);
        // Each call drops the state that it makes.
        Some([
            holding(&values[0][HEAD + 64..], || commit(0).1),
            holding(&reveal(0).1[LONG_HEAD..], || reveal(0).1),
            holding(&bits, || flag(0).1),
            holding(&spread(&bits), || flag(0).1),
            holding(&respond()[LONG_HEAD..], respond),
            holding(&bits, || drop(bits.clone())) - 1,
            holding(&values[0][HEAD + 64..], || drop(commit(0))) - 1,
        ])
    });
    assert_eq!(played, Some([0; 7]));
    // What parts gives is wiped when the caller drops it.
    let share = parts::share(&parties[0], 0b111).unwrap();
    for secret in [&share.0, &share.1] {
        let bytes: Vec<u8> = secret[0][..4].iter().flat_map(|x| x.to_ne_bytes()).collect();
        assert_eq!(holding(&bytes, || drop(parts::share(&parties[0], 0b111))), 0);
        assert_eq!(holding(&bytes, || drop(secret.to_vec())), 1);
    }
    let key = parts::pair_key(&parties[0], 2).unwrap().to_vec();
    assert_eq!(holding(&key, || drop(Box::new(parts::pair_key(&parties[0], 2)))), 0);
}

#[test]
fn a_bound_session_frees_no_copy_of_a_reply() {
    let (row, keys) = three_of_ten();
    let (record, parcels) = bound::deal(&row, &keys, &[2; 64]).unwrap();
    let load = |i: u8| {
        let parcel = &parcels[usize::from(i)];
        bound::Signer::load_checking(&row, &[i; 64], u16::from(i) + 1, &record, &keys, parcel, 0b111).unwrap()
    };
    let (parties, g) = ([load(0), load(1), load(2)], bound::Group::read(&record).unwrap());
    let ask = bound::Session::ask(&g, &[1; 16]);
    let offer = |j: usize| parties[j].on_offer(&ask, &[1; 48]).unwrap();
    let offers = [offer(0).1, offer(1).1, offer(2).1];
    let (mut s, to_commit) = bound::Session::offered(&g, 0b111, &[1; 16], &offers).unwrap();
    let commit = |j: usize| done(parties[j].on_commit(offer(j).0, &to_commit, &[2; 48]));
    s.committed(&g, &[commit(0).1, commit(1).1, commit(2).1]).unwrap();
    let to_reveal = s.reveal(&g, b"", b"m").unwrap();
    let reveal = |j: usize| done(parties[j].on_reveal(commit(j).0, &to_reveal, b"", b"m"));
    let to_flag = s.revealed(&g, &[reveal(0).1, reveal(1).1, reveal(2).1]).unwrap();
    let flag = || done(parties[0].on_flag(reveal(0).0, &to_flag[0])).1;
    let bits = flag().split_off(LONG_HEAD);
    assert_eq!(holding(&commit(0).1[HEAD + 64..], || commit(0).1), 0);
    assert_eq!(holding(&reveal(0).1[LONG_HEAD..], || reveal(0).1), 0);
    assert_eq!([holding(&bits, flag), holding(&spread(&bits), flag)], [0; 2]);
}

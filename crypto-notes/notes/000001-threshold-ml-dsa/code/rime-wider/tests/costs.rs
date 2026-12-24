//! Bytes from outside cost no work on lists of holder sets before the tests that read the bytes alone.
#![allow(unsafe_code)]
use rime_wider::{
    Abort, Heard, KeyGen, Next, Relay, Row, Signer, bound, check_record, describe, enrol, parts,
};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

thread_local! {
    /// The bytes that this thread has asked for.
    static ASKED: Cell<usize> = const { Cell::new(0) };
}

struct Counts;
// SAFETY: calls pass their layout to System.
unsafe impl GlobalAlloc for Counts {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ASKED.set(ASKED.get() + layout.size());
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, at: *mut u8, layout: Layout) {
        unsafe { System.dealloc(at, layout) }
    }
}
#[global_allocator]
static COUNTS: Counts = Counts;

/// What a call gives, and the bytes that it asks for.
fn asked<T>(call: impl FnOnce() -> T) -> (T, usize) {
    let before = ASKED.get();
    let out = call();
    (out, ASKED.get() - before)
}

fn enrolments(n: u8) -> Vec<Vec<u8>> {
    (0..n).map(|i| enrol(&[i; 64])).collect()
}

/// The list of all holder sets at 17 of 25 has 2,042,975 entries of eight bytes.
#[test]
fn a_false_record_costs_no_list_at_17_of_25() {
    let (row, keys) = (Row::find(17, 25, 0).unwrap(), enrolments(25));
    let cheap = |(refusal, bytes): (Option<Abort>, usize), want| {
        assert!(refusal == Some(want) && bytes < 1 << 20, "{refusal:?} after {bytes} bytes");
    };
    let (plain, bytes) = asked(|| describe(&row, &keys).unwrap());
    assert!(bytes < 1 << 20, "{bytes}");
    let marked = bound::describe(&row, &keys).unwrap();
    // The name and digest of the row, then zeros up to the length of a record, or the digest of the description as
    // its origin.
    let record = |description: &[u8], origin: bool| {
        let mut out = [&description[..69], &[0; 1952 + 2496 + 3520 + 128 + 64 * 25]].concat();
        let at = out.len() - 64 * 26;
        if origin {
            let did = mldsa::Xof::labelled(b"rime-wider/description-for-pads").with(description).digest64();
            out[at..at + 64].copy_from_slice(&did);
        }
        out
    };
    let certificate = vec![0; 64 + 4627 * 25];
    for origin in [false, true] {
        let (one, two) = (record(&plain, origin), record(&marked, origin));
        cheap(asked(|| check_record(&plain, &one, &certificate).err()), Abort::Refused);
        cheap(asked(|| bound::check_record(&marked, &two, &certificate).err()), Abort::Refused);
        cheap(asked(|| check_record(&plain, &one[1..], &certificate).err()), Abort::Malformed);
        cheap(asked(|| check_record(&plain, &one[..one.len() - 1], &certificate).err()), Abort::Malformed);
    }
    // The same bytes at each load: on this row they name another list, and on another row the record is not read.
    let (one, two, set) = (record(&plain, false), record(&marked, false), (1 << 17) - 1);
    let other = Row::find_form(2, 3, 25, 0, false).unwrap();
    for (row, want) in [(&row, Abort::Refused), (&other, Abort::Malformed)] {
        cheap(asked(|| Signer::load(row, &[0; 64], 1, &one, &keys, &[]).err()), want);
        cheap(asked(|| parts::load(row, &[0; 64], 1, &one, &keys, &[]).err()), want);
        cheap(asked(|| parts::load_checking(row, &[0; 64], 1, &one, &keys, &[], &[set]).err()), want);
        cheap(asked(|| bound::Signer::load(row, &[0; 64], 1, &two, &keys, &[]).err()), want);
        cheap(asked(|| bound::Signer::load_checking(row, &[0; 64], 1, &two, &keys, &[], set).err()), want);
    }
    // Control: a reader of the record builds the list.
    assert!(asked(|| rime_wider::Group::read(&one).is_ok()).1 > 8 * 2_042_975);
}

#[test]
fn a_junk_reply_costs_no_count_and_the_relay_forms_one_reply() {
    let (row, keys) = (Row::find(13, 19, 0).unwrap(), enrolments(19));
    let description = describe(&row, &keys).unwrap();
    let start = |i: u8| KeyGen::start(&[i; 64], u16::from(i) + 1, &description, &[1; 32]).unwrap();
    let (mut runs, entries): (Vec<_>, Vec<_>) = (0..19).map(start).unzip();
    // The lists of 50,388 holder sets and their places have 4.3 MB, and the counts ask for none.
    let (mut relay, bytes) = asked(|| Relay::new(&description).unwrap());
    assert!(bytes < 10 << 20, "{bytes}");
    let (reply, bytes) = asked(|| relay.round(&entries).unwrap());
    assert!(bytes < 4 * entries.concat().len(), "{bytes}");
    let Ok(Heard::Done(Next::Send(run, _))) = runs.remove(0).on_reply(&reply) else { panic!("round 2") };
    // Party 1 deals 18,564 pieces to six parties each, and the length of its entry counts them.
    let (back, bytes) = asked(|| run.on_reply(&[]));
    assert!(matches!(back, Ok(Heard::Back(_, Abort::Malformed))) && bytes < 1 << 13, "{bytes}");
    assert!(asked(|| relay.takes(1, &[])) == (false, 0));
}

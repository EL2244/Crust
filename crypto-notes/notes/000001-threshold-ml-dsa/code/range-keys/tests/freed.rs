//! A call that replies with shares or seeds leaves them in no freed block of the heap, so its caller can wipe a reply that
//! does not leave.
#![allow(unsafe_code)]
mod common;
use common::{committee, evil, terms};
use harness::seed::Seeds;
use range_keys::coordinator::{Opened, relay};
use range_keys::keygen::COMPLAINT;
use range_keys::shape::{CT_LEN, DEGREE_TESTS, SEAL_LEN, SEED, SPOT_TESTS};
use range_keys::share::add_values;
use range_keys::wire::get_values;
use range_keys::{Abort, Shape, deal, label};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::sync::Mutex;

static FREED: Mutex<Vec<u8>> = Mutex::new(Vec::new());
/// The tests share the record of freed bytes, so they run in turn.
static TURN: Mutex<()> = Mutex::new(());
thread_local! {
    static WATCHED: Cell<bool> = const { Cell::new(false) };
}

/// An allocator that keeps the bytes of each block that a watched call frees. A block that grows always moves.
struct Keep;

unsafe impl GlobalAlloc for Keep {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if WATCHED.replace(false) {
            FREED
                .lock()
                .unwrap()
                .extend_from_slice(unsafe { std::slice::from_raw_parts(block, layout.size()) });
            WATCHED.set(true);
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static KEEP: Keep = Keep;

/// The result of a call, and the bytes of the blocks that it freed.
fn watch<T>(call: impl FnOnce() -> T) -> (T, Vec<u8>) {
    WATCHED.set(true);
    let out = call();
    WATCHED.set(false);
    (out, std::mem::take(&mut *FREED.lock().unwrap()))
}

fn holds(freed: &[u8], sought: &[u8]) -> bool {
    freed.windows(sought.len()).any(|w| w == sought)
}

/// Whether the first or the last four of the count values in a reply lie in the freed bytes as words, or its first bytes do.
fn holds_values(freed: &[u8], reply: &[u8], count: usize) -> bool {
    let words: Vec<u8> = get_values(reply, count).unwrap().iter().flat_map(|x| x.to_le_bytes()).collect();
    holds(freed, &reply[..8]) || holds(freed, &words[..16]) || holds(freed, &words[words.len() - 16..])
}

/// One round on all parties, with the bytes that the call of party 5 freed.
fn step<P, Q>(
    states: Vec<P>,
    call: impl Fn(usize, P) -> Result<(Q, Vec<u8>), Abort>,
) -> (Vec<Q>, Vec<Vec<u8>>, Vec<u8>) {
    let (mut next, mut replies, mut freed) = (Vec::new(), Vec::new(), Vec::new());
    for (i, p) in states.into_iter().enumerate() {
        let (moved, bytes) = watch(|| call(i, p));
        let (state, reply) = moved.unwrap();
        next.push(state);
        replies.push(reply);
        if i == 4 {
            freed = bytes;
        }
    }
    (next, replies, freed)
}

/// Dealers 1 and 2 send false items to party 5, which complains of both.
#[test]
fn replies_leave_no_copy() {
    let _turn = TURN.lock();
    let c = committee(7, Seeds::Fixed("freed"));
    let (g, shape) = (&c.group, Shape { nonces: 2, spare_nonces: 1, spare_keys: 1 });
    let (p, joins): (Vec<_>, Vec<_>) = (0..7).map(|i| evil::join(&c, shape, i)).unzip();
    let (opened, asks) = Opened::new(g, shape, &terms(), &evil::lives(&c), &joins).unwrap();
    let (p, mut dealings, _) = step(p, |i, p| p.deal(g, &asks[i], &[3; 64], &[4; 32], &[5; 32]));
    for i in [1, 2] {
        dealings[i - 1] = evil::deal(&c, shape, i, &asks[i - 1], i as u8, |_| (), 5);
    }
    let (checking, asks) = opened.check(g, dealings).unwrap();
    let (p, verdicts, freed) = step(p, |i, p| p.check(g, &asks[i]));
    assert_eq!((&verdicts[4][..2], verdicts[4].len()), (&[COMPLAINT; 2][..], 7 + 128));
    assert!(!holds(&freed, &verdicts[4][7..23]) && !holds(&freed, &verdicts[4][71..87]), "round 4");

    let (counted, ask) = checking.count(g, &verdicts, &[], &[0; 32]).unwrap();
    let (p, echoes, _) = step(p, |_, p| p.echo(g, &ask));
    let tags = relay(g, &echoes);
    let (p, spares, freed) = step(p, |i, p| p.spares(g, &tags[i]));
    assert!(!holds_values(&freed, &spares[4], 5 * (SEED * shape.spares() + SPOT_TESTS)), "round 6");
    let (planned, ask) = counted.plan(g, &spares, &[1; 64]).unwrap();
    let (p, echoes, _) = step(p, |_, p| p.echo(g, &ask));
    let tags = relay(g, &echoes);
    let (p, shares, freed) = step(p, |i, p| p.open(g, &tags[i]));
    assert!(!holds_values(&freed, &shares[4], 3 * SEED), "round 8");
    let (key, ask) = planned.open(g, &shares, &[2; 64]).unwrap();
    let (p, _, _) = step(p, |i, p| p.vouch(g, &c.identities[i], &ask, &[6; 32]));

    let (mut attempt, ask) = key.request(g, 0, b"", b"m").unwrap();
    let (p, echoes, _) = step(p, |_, mut p| p.echo(g, &ask, 0, b"", b"m").map(|reply| (p, reply)));
    let asks: Vec<_> = relay(g, &echoes).iter().map(|tags| [&[0; 4], &tags[..]].concat()).collect();
    let (p, shares, freed) = step(p, |i, mut p| p.open(g, &asks[i]).map(|reply| (p, reply)));
    assert!(!holds_values(&freed, &shares[4], 3 * SEED), "round 2 of signing");
    let ask = [&[0, 0, 0, 0, 1], &key.open(g, &mut attempt, &shares, &[7; 64]).unwrap()[..]].concat();
    let (_, responses, freed) = step(p, |_, mut p| p.answer(g, &ask).map(|reply| (p, reply)));
    assert!(!holds_values(&freed, &responses[4], 1280), "round 3 of signing");

    // The control: a reply that grows byte by byte, and one that is dropped, are found.
    let grown = watch(|| responses[4].iter().fold(Vec::new(), |mut v, x| (v.push(*x), v).1));
    assert!(holds_values(&grown.1, &responses[4], 1280));
    assert!(holds_values(&watch(|| drop(grown.0)).1, &responses[4], 1280));
}

#[test]
fn a_dealer_leaves_no_seed_of_a_lot_and_no_mask() {
    let _turn = TURN.lock();
    let c = committee(4, Seeds::Fixed("dealer"));
    let (g, shape) = (&c.group, Shape { nonces: 2, spare_nonces: 1, spare_keys: 1 });
    let (p, ask) = (evil::join(&c, shape, 0).0, &evil::invites(&c, shape, None)[0]);
    let (dealt, freed) = watch(|| p.deal(g, ask, &[3; 64], &[4; 32], &[5; 32]));
    assert!(dealt.is_ok());
    let (sid, count) = (evil::sid(&c, shape, &evil::lives(&c)), SEED * shape.lots(g) + DEGREE_TESTS);
    let fresh = label::dealer(&[3; 64], &[4; 32], &sid, 1, ask, 4, count).1;
    let words: Vec<u8> = fresh.iter().flat_map(|x| x.to_le_bytes()).collect();
    assert!(!holds(&freed, &words[..16]) && !holds(&freed, &words[words.len() - 16..]));
    assert!(holds(&watch(|| drop(fresh)).1, &words[..16]), "the control");
}

/// Dealer 1 sends party 5 an item with a fill bit set, and dealer 2 one whose scores fail.
#[test]
fn a_complaint_leaves_no_point_and_no_score() {
    let _turn = TURN.lock();
    let c = committee(7, Seeds::Fixed("complaint"));
    let (g, shape) = (&c.group, Shape { nonces: 2, spare_nonces: 2, spare_keys: 1 });
    let (p, joins): (Vec<_>, Vec<_>) = (0..7).map(|i| evil::join(&c, shape, i)).unzip();
    let (opened, asks) = Opened::new(g, shape, &terms(), &evil::lives(&c), &joins).unwrap();
    let (p, mut dealings, _) = step(p, |i, p| p.deal(g, &asks[i], &[3; 64], &[4; 32], &[5; 32]));
    let sid = evil::sid(&c, shape, &evil::lives(&c));
    let deal = |i, change: fn(&mut [u8])| {
        evil::deal_with(&c, shape, sid, &evil::once(&c, i), i, &asks[i - 1], 1, |_| (), 5, change)
    };
    (dealings[0], dealings[1]) = (deal(1, evil::fill_bit), deal(2, evil::first_value));
    let (_, asks) = opened.check(g, dealings).unwrap();
    let (_, verdicts, freed) = step(p, |i, p| p.check(g, &asks[i]));
    assert_eq!(verdicts[4][..3], [COMPLAINT, COMPLAINT, 0]);

    let (head, count, len) = (g.header_len(), shape.values(g), deal::parcel_len(g, &shape, 1, 5));
    let front = head + SEAL_LEN + 64 * shape.lots(g);
    let shown = |i: usize| &asks[4][7 + (front + len) * (i - 1)..7 + (front + len) * i];
    let stream = |i: usize| {
        let seed = verdicts[4][7 + 64 * (i - 1)..7 + 64 * i].try_into().unwrap();
        label::stream(&sid, i as u8, 5, &deal::secret_of(seed, &shown(i)[front..]), count)
    };
    let words = |values: &[u32]| values[..4].iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>();
    assert!(get_values(&shown(1)[front + CT_LEN..], count).is_err());
    assert!(!holds(&freed, &words(&stream(1))), "the stream");
    let mut points = stream(2);
    add_values(&mut points, &get_values(&shown(2)[front + CT_LEN..], count).unwrap());
    assert!(!holds(&freed, &words(&points)), "the points");
    let weights = deal::test_weights(g, &shape, &sid, 2, &shown(2)[..128 + 64 * 7]);
    let scores = deal::scores(&points, shape.lots(g), &weights);
    assert!(!holds(&freed, &words(&scores)) && !holds(&freed, &words(&scores[4..])), "the scores");
}

/// The coordinator holds fronts and bodies alone, and takes all parcels of dealer 1, the last first.
#[test]
fn a_supplied_parcel_moves_no_other_byte() {
    let _turn = TURN.lock();
    let c = committee(7, Seeds::Fixed("supply"));
    let (g, shape) = (&c.group, Shape { nonces: 2, spare_nonces: 1, spare_keys: 1 });
    let joins: Vec<_> = (0..7).map(|i| evil::join(&c, shape, i).1).collect();
    let (opened, asks) = Opened::new(g, shape, &terms(), &evil::lives(&c), &joins).unwrap();
    let dealings: Vec<_> = (1..8).map(|i| evil::deal(&c, shape, i, &asks[i - 1], 1, |_| (), 0)).collect();
    let end = g.header_len() + SEAL_LEN + 64 * shape.lots(g) + shape.body_at(g, shape.lots(g));
    let mut checking =
        opened.check_fronts(g, dealings.iter().map(|d| d[..end].to_vec()).collect()).unwrap().0;
    let mut to = dealings[0].len();
    for l in (2..8).rev() {
        let parcel = &dealings[0][to - deal::parcel_len(g, &shape, 1, l)..to];
        let (taken, freed) = watch(|| checking.supply(g, 1, l, parcel));
        // The input and the output of the leaf's hash.
        assert!(taken && freed.len() <= parcel.len() + 128, "party {l}");
        to -= parcel.len();
    }
}

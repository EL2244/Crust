//! A refusal of a large block ends a call with Refused, and the store serves again. A plain vector would abort.
//! The same allocator checks wipes and the benchmark's count of a pool.
#[allow(dead_code)]
mod common;

use glaze::key::Tested;
#[cfg(feature = "joined")]
use glaze_joined::keys::Entry;
use glaze_keygen::run::{KeyGen, Next, Relay};
use glaze_keygen::{Abort, Alone, lab};
use harness::Meter;
use harness::seed::Seeds;
use pingo::ext::{IDENTITY, KEM};
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};

const BOTH: usize = IDENTITY + KEM;

static CAP: AtomicUsize = AtomicUsize::new(usize::MAX);
/// A size that is refused too.
static EXACT: AtomicUsize = AtomicUsize::new(usize::MAX);
/// How many blocks over the cap or of this size still pass.
static SPARED: AtomicUsize = AtomicUsize::new(0);
/// Bytes that were freed.
static FREED: AtomicUsize = AtomicUsize::new(0);
/// A size, the blocks of this size that were freed, and the bytes in them that were not zero. A fourth value n that is
/// not zero counts the last five of each n bytes alone.
static WATCHED: [AtomicUsize; 4] = [const { AtomicUsize::new(0) }; 4];

/// The keys of one party, and the freed blocks that held one of them or both.
static KEY: OnceLock<Vec<u8>> = OnceLock::new();
static KEYS: AtomicUsize = AtomicUsize::new(0);

/// Refuses each block over the cap or of the exact size, but for the spared ones.
struct Capped;

#[allow(unsafe_code)]
// SAFETY: a call goes to the system's allocator with the same arguments, or gives null, which means a refusal.
unsafe impl GlobalAlloc for Capped {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if (layout.size() > CAP.load(Ordering::Relaxed) || layout.size() == EXACT.load(Ordering::Relaxed))
            && SPARED.try_update(Ordering::Relaxed, Ordering::Relaxed, |x| x.checked_sub(1)).is_err()
        {
            return std::ptr::null_mut();
        }
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, old: *mut u8, layout: Layout) {
        FREED.fetch_add(layout.size(), Ordering::Relaxed);
        if layout.size() == WATCHED[0].load(Ordering::Relaxed) {
            // SAFETY: the block is live, and it started as zeros. A read of padding lies outside the language's rules.
            let (bytes, n) = (
                unsafe { std::slice::from_raw_parts(old, layout.size()) },
                WATCHED[3].load(Ordering::Relaxed),
            );
            let left = (0..bytes.len()).filter(|&x| bytes[x] != 0 && (n == 0 || x % n + 5 >= n)).count();
            WATCHED[1].fetch_add(1, Ordering::Relaxed);
            WATCHED[2].fetch_add(left, Ordering::Relaxed);
        }
        if let (IDENTITY | KEM | BOTH, Some(key)) = (layout.size(), KEY.get()) {
            // SAFETY: the block is live, and it started as zeros.
            let bytes = unsafe { std::slice::from_raw_parts(old, layout.size()) };
            KEYS.fetch_add(usize::from(key.starts_with(bytes) || key.ends_with(bytes)), Ordering::Relaxed);
        }
        unsafe { System.dealloc(old, layout) }
    }
}

#[global_allocator]
static CAPPED: Capped = Capped;

#[test]
fn refused_memory_changes_nothing_and_wipes_hold() {
    let made = common::passing(&mut Meter::new(7), &common::list(&[1], &[]), Seeds::Fixed("memory"), &Alone);
    let many = [(1, &[0, 1, 2, 3, 4][..]); 20];
    CAP.store(500_000, Ordering::Relaxed);
    assert_eq!(made.stores[0].keys(&many, &Alone).err(), Some(Abort::Refused));
    assert!(made.stores[0].keys(&many[..1], &Alone).is_ok());
    CAP.store(usize::MAX, Ordering::Relaxed);
    assert!(made.stores[0].keys(&many, &Alone).is_ok());
    // The cap is one for the process, so the runs follow in this test.
    // Seven listed sets hold party 0, so that their entries pass the floor.
    let listed = [63, 95, 111, 119, 123, 125, 126].map(|rest: u32| 1 | rest << 1);
    for (sets, large) in [(&[][..], false), (&listed, false), (&[], true)] {
        let refused = (0..).take_while(|&spared| !commits(sets, large, [FLOOR, usize::MAX], spared)).count();
        assert!(refused >= 4, "{refused}");
    }
    // The dealt pieces with f, and the rest that the second program checks.
    assert!([2, 1].iter().all(|x| !commits(&[], true, [usize::MAX, x * 11 * 2048], 0)));
    lists_of_a_request(&made);
    both_formings_are_wiped(&made);
    an_empty_key_has_clean_padding();
    keys_that_are_formed_again_are_wiped();
    tables_of_large_keys();
    #[cfg(feature = "joined")]
    the_list_of_version_four();
    // A tree of 64 leaves, and one of 42, whose vector grows to 84 places.
    the_count_of_a_pool(31, 0);
    the_count_of_a_pool(20, 20);
}

/// The benchmark's count of a ready pool meets the bytes that a signer frees. Beside it lie three heads of vectors for
/// each attempt, those of the tree's levels, the spare room of its lowest level, the set, the pool's own block of 864
/// bytes with its head of 24, and the state of each block, which takes 300 to 330 bytes. A committed block adds three
/// heads for each attempt, and holds its seed and commitment in this state.
fn the_count_of_a_pool(per_block: usize, spare: usize) {
    let (seeds, set, blocks) = (Seeds::Fixed("memory"), [0, 1, 2, 3, 4], 2);
    let made = common::passing(&mut Meter::new(7), &common::list(&[1, 101], &[]), seeds, &Alone);
    let mut group = std::sync::Arc::into_inner(made.record.group(101, None).unwrap()).unwrap();
    *group.parts().per_block = per_block;
    let group = std::sync::Arc::new(group);
    let freed = |pool: bool, stock: u8| {
        let mut signers = common::signers(&group, made.keys(101, &set, &Alone).unwrap());
        if pool {
            let pre = common::pool(&mut Meter::new(7), &group, &mut signers, &set, blocks, seeds, 0).unwrap();
            for b in 0..stock {
                signers[0].commit(&[&pre.id[..], &[b, 0]].concat(), &[1; 32]).unwrap();
            }
        }
        let (first, before) = (signers.swap_remove(0), FREED.load(Ordering::Relaxed));
        drop(first);
        FREED.load(Ordering::Relaxed) - before
    };
    let (counted, ready) = (|stock| common::glaze_run::pool_bytes(&group, blocks, stock), freed(true, 0));
    let beside = ready
        - freed(false, 0)
        - counted(0)
        - 24 * (3 * blocks * per_block + 8)
        - 64 * spare
        - 8 * 5
        - 864
        - 24;
    assert!(beside > 300 * blocks && beside < 330 * blocks, "{beside}");
    assert_eq!(freed(true, 1) - ready, counted(1) - counted(0) + per_block * 3 * 24 - 32 - 64);
}

/// The refusal of a call, if a block of this size is refused after the spared ones.
fn without<T>(size: usize, spared: usize, call: impl Fn() -> Result<T, Abort>) -> Option<Abort> {
    SPARED.store(spared, Ordering::Relaxed);
    EXACT.store(size, Ordering::Relaxed);
    let end = call().err();
    EXACT.store(usize::MAX, Ordering::Relaxed);
    end
}

/// Each block whose size follows the count of requests for keys.
fn lists_of_a_request(all: &common::Made) {
    let listed =
        common::passing(&mut Meter::new(7), &common::list(&[1], &[31]), Seeds::Fixed("memory"), &Alone);
    let many = [(1, &[0, 1, 2, 3, 4][..]); 37];
    let (ask, row) = (size_of::<(u8, Vec<usize>)>(), size_of::<glaze::params::Row>());
    for made in [all, &listed] {
        let call = || made.stores[0].keys(&many, &Alone);
        for each in [ask, row, 4, size_of::<glaze::session::Key>()] {
            assert_eq!(without(37 * each, 0, call), Some(Abort::Refused), "{each}");
        }
        assert!(call().is_ok());
    }
    // The sets twice, their idle parties and the places of their sizes.
    for (each, spared) in [(4, 0), (4, 1), (8, 0)] {
        let end = without(74 * each, spared, || all.stores[0].keys(&many, &Alone));
        assert_eq!(end, Some(Abort::Refused), "{each} {spared}");
    }
    #[cfg(feature = "joined")]
    for kind in [2, 3] {
        let seeds = Seeds::Fixed("memory");
        let made = common::passing_formed(&mut Meter::new(10), (kind, 192), &[211], &[127], seeds, &Alone);
        let many = [(211, &[0, 1, 2, 3, 4, 5, 6][..]); 37];
        let call = || made.stores[0].joined_keys(&many, &Alone);
        for each in [ask, size_of::<Option<Entry>>()] {
            assert_eq!(without(37 * each, 0, call), Some(Abort::Refused), "{kind} {each}");
        }
        // The padding of the entries takes no byte from earlier frames.
        let size = size_of::<Entry>();
        assert_eq!(std::mem::offset_of!(Entry, row).max(std::mem::offset_of!(Entry, form) + 1) + 6, size);
        WATCHED[3].store(size, Ordering::Relaxed);
        WATCHED[0].store(37 * size, Ordering::Relaxed);
        soil();
        assert!(call().is_ok());
        let seen = [0, 3, 1, 2].map(|x| WATCHED[x].swap(0, Ordering::Relaxed));
        assert_eq!(seen[2..], [1, 0], "{kind}");
    }
}

/// The block that holds both formings of three shares and rests is zero when it is freed.
fn both_formings_are_wiped(all: &common::Made) {
    let three = [(1, &[0, 1, 2, 3, 4][..]), (1, &[0, 1, 2, 3, 5]), (1, &[0, 1, 2, 3, 6])];
    WATCHED[0].store(2 * 3 * 2 * 11 * 2048, Ordering::Relaxed);
    let keys = all.stores[0].keys(&three, &Alone);
    WATCHED[0].store(0, Ordering::Relaxed);
    assert!(keys.is_ok() && WATCHED[1].load(Ordering::Relaxed) > 0);
    assert_eq!(WATCHED[2].load(Ordering::Relaxed), 0);
}

/// Leaves set bytes in the frames below the caller.
#[inline(never)]
fn soil() {
    std::hint::black_box(&mut [0xffu8; 1 << 16]);
}

/// The box of an empty key takes no byte from the frames that earlier work has left.
#[allow(unsafe_code)]
fn an_empty_key_has_clean_padding() {
    soil();
    let key = glaze_keygen::store::empty(0);
    let (from, size) = (std::mem::offset_of!(Tested, row) + 1, size_of::<Tested>());
    // SAFETY: the block is live. Its last bytes are padding, so the read lies outside the language's rules.
    let all =
        unsafe { std::slice::from_raw_parts(std::ptr::from_ref::<Tested>(&key.tested).cast::<u8>(), size) };
    assert_eq!(all[from..], [0; 7]);
}

/// Round 1 forms the own keys again, and a fault there would leave other keys beside the listed ones. The search reads
/// encoded keys.
fn keys_that_are_formed_again_are_wiped() {
    let (own, description) = common::enrolled(&common::list(&[1], &[]), Seeds::Fixed("memory"));
    let key = KEY.get_or_init(|| glaze_keygen::store::enrol(&own[3]));
    drop((key[..IDENTITY].to_vec(), key[IDENTITY..].to_vec(), key.clone()));
    assert_eq!(KEYS.swap(0, Ordering::Relaxed), 3, "the control: keys that are dropped as they stand");
    assert!(KeyGen::start(&own[3], 3, &description, 1, &[1; 64]).is_ok());
    assert_eq!(KEYS.load(Ordering::Relaxed), 0);
    #[cfg(feature = "groups")]
    version_three_wipes();
}

/// The same holds in version 3, a start bears a refusal of its seeds, round 3 frees both formings of its points as
/// zeros, and a refused line of its check gives Refused.
#[cfg(feature = "groups")]
fn version_three_wipes() {
    use glaze_keygen::run::groups::{KeyGen, Next, Relay, describe};
    let list = glaze_joined::keys::List::formed(glaze_joined::form::Form::PLAIN, &[148], &[]).unwrap();
    let seed = |i: usize| Seeds::Fixed("memory").get("party", i, 0);
    let keys: Vec<_> = (0..10).map(|i| glaze_keygen::store::enrol(&seed(i))).collect();
    let description = describe(&list, &keys).unwrap();
    let start = |i: usize| KeyGen::start(&seed(i), i, &description, 1, &[1; 64]).unwrap();
    let (runs, sent): (Vec<_>, Vec<_>) = (0..10).map(start).unzip();
    assert_eq!(KEYS.load(Ordering::Relaxed), 0);
    // The list of the 36 seeds that a party holds.
    let begin = || KeyGen::start(&seed(0), 0, &description, 1, &[1; 64]);
    assert_eq!([0, 1].map(|spared| without(36 * 32, spared, begin)), [Some(Abort::Refused), None]);
    let mut relay = Relay::new(&description).unwrap();
    let step = |(run, reply): (KeyGen, Vec<u8>)| match run.reply(&reply, &Alone) {
        Ok(Next::Send(run, out)) => (*run, out),
        _ => panic!("a round that passes"),
    };
    let (mut runs, sent): (Vec<_>, Vec<_>) =
        runs.into_iter().zip(relay.round(&sent).unwrap()).map(step).unzip();
    let mut replies = relay.round(&sent).unwrap();
    WATCHED[1].store(0, Ordering::Relaxed);
    WATCHED[0].store(7 * 640, Ordering::Relaxed);
    step((runs.swap_remove(0), replies.swap_remove(0)));
    WATCHED[0].store(0, Ordering::Relaxed);
    assert!(WATCHED[1].load(Ordering::Relaxed) >= 6);
    assert_eq!(WATCHED[2].load(Ordering::Relaxed), 0);
    // The first job has a line of seven sums.
    SPARED.store(0, Ordering::Relaxed);
    EXACT.store(7 * 4 * 256 * 15, Ordering::Relaxed);
    let end = runs.swap_remove(1).reply(&replies[1], &Alone).err();
    EXACT.store(usize::MAX, Ordering::Relaxed);
    assert_eq!(end, Some(Abort::Refused));
}

/// The blocks of the second program, which are the largest at 17 of 25, and the places of a worker in them. At 7 of 10 a
/// party has 130 draws and 84 sets, in 176 groups of coefficients.
fn tables_of_large_keys() {
    let list = common::list(&[3], &[]);
    for (size, spared) in [(130 * 32, 0), (130 * 128, 0), (130 * 128, 1), (84 * 64, 0), (176 * 16, 0)] {
        assert_eq!(
            without(size, spared, || lab::rests(&list, &[7; 64])),
            Some(Abort::Refused),
            "{size} {spared}"
        );
    }
    assert!(lab::rests(&list, &[7; 64]).is_ok());
    #[cfg(feature = "joined")]
    {
        let form = glaze_joined::form::Form { kind: 3, level: 192 };
        let list = glaze_joined::keys::List::formed(form, &[211], &[]).unwrap();
        for size in [130 * 64, 176 * 16] {
            assert_eq!(
                without(size, 0, || lab::formed::rests(&list, &[7; 64])),
                Some(Abort::Refused),
                "{size}"
            );
        }
        assert!(lab::formed::rests(&list, &[7; 64]).is_ok());
    }
}

/// Round 4 of version 4 keeps all commitments with their padded contributions, beside roots, sd and seeds.
#[cfg(feature = "joined")]
fn the_list_of_version_four() {
    use glaze_keygen::run::formed::{KeyGen, Next, Relay};
    let (own, description) = common::enrolled_formed((3, 192), &[211], &[127], Seeds::Fixed("memory"));
    let start = |i: usize| KeyGen::start(&own[i], i, &description, &common::BUILD, 1, &[1; 64]).unwrap();
    let (mut runs, mut sent): (Vec<_>, Vec<_>) = (0..10).map(start).unzip();
    let mut relay = Relay::new(&description).unwrap();
    let step = |(run, reply): (KeyGen, Vec<u8>)| match run.reply(&reply, &Alone) {
        Ok(Next::Send(run, out)) => (*run, out),
        _ => panic!("a round that passes"),
    };
    for _ in 0..2 {
        (runs, sent) = runs.into_iter().zip(relay.round(&sent).unwrap()).map(step).unzip();
    }
    let replies = relay.round(&sent).unwrap();
    let (size, mut ends) = (replies[0].len() - 32 * 9, Vec::new());
    for (i, run) in runs.into_iter().enumerate().take(2) {
        SPARED.store(i, Ordering::Relaxed);
        EXACT.store(size, Ordering::Relaxed);
        let end = run.reply(&replies[i], &Alone).err();
        EXACT.store(usize::MAX, Ordering::Relaxed);
        ends.push(end);
    }
    assert_eq!(ends, [Some(Abort::Refused), None]);
}

/// Whether party 0 passes the round of the key check if all but the first blocks over a cap or of a size are refused.
fn commits(sets: &[u32], large: bool, [cap, size]: [usize; 2], spared: usize) -> bool {
    let (own, description) = common::enrolled(&common::list(&[3, 103], sets), Seeds::Fixed("memory"));
    let start =
        |i: usize| (if large { lab::start } else { KeyGen::start })(&own[i], i, &description, 1, &[1; 64]);
    let (runs, sent): (Vec<_>, Vec<_>) = (0..own.len()).map(|i| start(i).unwrap()).unzip();
    let mut relay = (if large { lab::relay } else { Relay::new })(&description).unwrap();
    let step = |(k, m): (KeyGen, Vec<u8>)| match k.reply(&m, &Alone).unwrap() {
        Next::Send(k, out) => (*k, out),
        Next::Certify { .. } => panic!("early"),
    };
    let (mut runs, sent): (Vec<_>, Vec<_>) =
        runs.into_iter().zip(relay.round(&sent).unwrap()).map(step).unzip();
    let reply = relay.round(&sent).unwrap().swap_remove(0);
    SPARED.store(spared, Ordering::Relaxed);
    CAP.store(cap, Ordering::Relaxed);
    EXACT.store(size, Ordering::Relaxed);
    let end = runs.swap_remove(0).reply(&reply, &Alone).err();
    CAP.store(usize::MAX, Ordering::Relaxed);
    EXACT.store(usize::MAX, Ordering::Relaxed);
    assert!(end.is_none() || end == Some(Abort::Refused), "{end:?}");
    end.is_none()
}

/// Some smaller blocks, such as those of a sampler, have no fallback.
const FLOOR: usize = 110_000;

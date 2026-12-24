//! A caller that keeps its states of key generation, shares and parties in vectors, and moves them, frees no copy of a
//! party's own seed, a pair key, a signer's digest of the dealing, a salt or a seal, and neither do the drops of these
//! values. The search takes the first 16 bytes of each. The final values of the proofs are not sought by value: the
//! test asks that the last delivery frees three blocks of the size of their box, which hold zeros alone.
#![allow(unsafe_code)]

#[path = "common/links.rs"]
mod links;

use harness::seed::Seeds;
use links::{Caller, Links};
use nunatak::Roles;
use nunatak::hash::{self, Key, Sid};
use nunatak::keygen::{DEALT, DIGITS, Job, Listed, Share};
use nunatak::party::Party;
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};

/// The count of values sought, and the place after them that stands for the final values.
const COUNT: usize = 14;
/// Bytes of the box of final values: three values of 11 words for each of three proofs.
const FINALS: usize = 9 * 44;

static SOUGHT: OnceLock<Vec<(String, [u8; 16])>> = OnceLock::new();
static FOUND: [AtomicBool; COUNT + 1] = [const { AtomicBool::new(false) }; COUNT + 1];
static LATE: AtomicBool = AtomicBool::new(false);
static BOXES: AtomicUsize = AtomicUsize::new(0);

/// An allocator that searches each block before it frees it. A block that grows always moves.
struct Search;

unsafe impl GlobalAlloc for Search {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if let Some(sought) = SOUGHT.get() {
            let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
            for (i, value) in sought.iter().enumerate() {
                if bytes.windows(16).any(|w| w == value.1) {
                    FOUND[i].store(true, Relaxed);
                }
            }
            if LATE.load(Relaxed) && bytes.len() == FINALS {
                BOXES.fetch_add(1, Relaxed);
                FOUND[COUNT].fetch_or(bytes.iter().any(|&b| b != 0), Relaxed);
            }
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static SEARCH: Search = Search;

/// The names of the values found since the last call.
fn found() -> Vec<&'static str> {
    let name = |i: usize| SOUGHT.get().unwrap().get(i).map_or("the final values", |v| v.0.as_str());
    (0..=COUNT).filter(|&i| FOUND[i].swap(false, Relaxed)).map(name).collect()
}

/// The fresh seed and the secret of the identity of a party.
fn seeds(i: usize) -> ([u8; 32], [u8; 32]) {
    ([i as u8 + 1; 32], [i as u8 + 4; 32])
}

/// The rounds of a generation in roles (1, 2, 0), with the states in vectors that grow: the states before the last
/// delivery, and its inputs.
fn rounds() -> (Vec<Caller>, Vec<Vec<u8>>) {
    let roles = Roles::new(1, 2, 0).unwrap();
    let job = Job::Generate(roles);
    let (links, mut first) = (Links::unsigned(Seeds::Fixed("wipe-moves")), Vec::with_capacity(1));
    for i in 0..3 {
        first.push(Listed::new(i, roles, &links.keys, &seeds(i).0, &seeds(i).1, 0).unwrap());
    }
    let mut states = Caller::all(&links, job, first);
    let mut inputs = vec![Vec::new(); 3];
    for step in 0..9 {
        let (mut next, mut replies) = (Vec::with_capacity(1), Vec::new());
        for (i, state) in states.into_iter().enumerate() {
            let (state, reply) = state.round(&inputs[i]).unwrap();
            next.push(state);
            replies.push(reply);
        }
        inputs = links::relay(job, step, &replies).unwrap();
        states = next;
    }
    (states, inputs)
}

/// The last delivery, into a vector that grows.
fn finish(states: Vec<Caller>, inputs: &[Vec<u8>]) -> Vec<Share> {
    let mut shares = Vec::with_capacity(1);
    for (i, state) in states.into_iter().enumerate() {
        shares.push(state.finish(&inputs[i]).unwrap());
    }
    shares
}

/// The digests of the dealing that E1 and E2 hold, made again from the pair keys as section 7 gives them.
fn held(keys: &[Key; 3], sid: &Sid) -> [[u8; 64]; 2] {
    let roles = Roles::new(1, 2, 0).unwrap();
    let (a, b) = (&keys[roles.a()], &keys[roles.b()]);
    let digits = |key: &Key| -> Vec<u32> {
        let mut stream = hash::stream(key, sid, b"nunatak/keygen-digit", 0);
        (0..DIGITS).map(|_| hash::below(&mut stream, 3, 3)).collect()
    };
    let (xa, xb) = (digits(a), digits(b));
    let mut o1 = vec![0; DEALT];
    hash::uniform(&mut hash::stream(a, sid, b"nunatak/keygen-dealt", 0), &mut o1);
    let bit = |k: usize| ((xa[k / 2] + xb[k / 2]) % 3 == k as u32 % 2 + 1) as u32;
    let o2: Vec<u32> = (0..DEALT).map(|k| mldsa::ring::sub(bit(k), o1[k])).collect();
    [(a, o1), (b, o2)].map(|(key, o)| {
        let (label, mut once) = (b"nunatak/keygen-held", [0; 32]);
        hash::stream(key, sid, label, 0).squeeze(&mut once);
        let mut data = [&label[..], &vec![0; DEALT / 256 * 736]].concat();
        for p in 0..DEALT / 256 {
            let values = o[256 * p..256 * p + 256].try_into().unwrap();
            mldsa::encode::pack(&values, 23, &mut data, label.len() + 736 * p);
        }
        hash::digest(&once, &data)
    })
}

/// The values sought, from a run on the same seeds.
fn values() -> Vec<(String, [u8; 16])> {
    let (states, inputs) = rounds();
    let (sid, states_list) = (states[0].sid().unwrap(), states[0].links.keys.clone());
    let shares = finish(states, &inputs);
    let mut out = Vec::new();
    let mut add = |name: String, bytes: &[u8]| out.push((name, bytes[..16].try_into().unwrap()));
    let keys = [0, 1, 2].map(|j| shares[(j + 1) % 3].keys()[j]);
    for j in 0..3 {
        let mut job = [&b"nunatak/keygen-identity"[..], &seeds(j).0, &[5, j as u8]].concat();
        for key in &states_list {
            job.extend([&(key.len() as u64).to_le_bytes()[..], key].concat());
        }
        add(format!("own seed {j}"), &hash::digest(&seeds(j).1, &job));
        add(format!("pair key {j}"), &keys[j]);
        add(format!("salt {j}"), &shares[(j + 1) % 3].salts()[j]);
        add(format!("seal {j}"), shares[j].seal());
    }
    for (i, digest) in held(&keys, &sid).iter().enumerate() {
        add(format!("digest {i} of the dealing"), digest);
    }
    out
}

fn run() {
    let mut seen = Vec::new();
    let (states, inputs) = rounds();
    seen.push(("the rounds", found()));
    LATE.store(true, Relaxed);
    let shares = finish(states, &inputs);
    seen.push(("the last delivery", found()));
    assert_eq!(BOXES.load(Relaxed), 3, "boxes of final values");
    let mut parties = Vec::with_capacity(1);
    for share in &shares {
        parties.push(Party::from_share(share).unwrap());
    }
    seen.push(("moved parties", found()));
    drop(parties);
    seen.push(("dropped parties", found()));
    let stored = shares[0].encode().unwrap();
    drop(Box::new(Share::decode(&stored).unwrap()));
    seen.push(("a loaded share", found()));
    drop(shares);
    seen.push(("dropped shares", found()));
    seen.retain(|step| !step.1.is_empty());
    assert_eq!(seen, Vec::new());

    // The controls: a plain copy of a stored share, of each value and of a block of the box's size is found.
    drop(std::hint::black_box(stored.to_vec()));
    assert_eq!(found(), ["seal 0", "pair key 1", "salt 1", "pair key 2", "salt 2"]);
    for value in SOUGHT.get().unwrap() {
        drop(std::hint::black_box(value.1.to_vec()));
        assert_eq!(found(), [value.0.as_str()]);
    }
    drop(std::hint::black_box(vec![1u8; FINALS]));
    assert_eq!(found(), ["the final values"]);
}

#[test]
fn moves_and_drops_free_no_seed_key_salt_or_seal() {
    let values = values();
    assert_eq!(values.len(), COUNT);
    assert!(SOUGHT.set(values).is_ok());
    // The run has a new stack, so that the test's copies of the values lie under none of its frames.
    std::thread::Builder::new().stack_size(16 << 20).spawn(run).unwrap().join().unwrap();
}

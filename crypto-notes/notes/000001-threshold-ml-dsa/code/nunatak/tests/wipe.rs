//! Whether key generation, the split and the import leave a piece of the key in freed heap memory. The test
//! keeps each nonzero block of 256 bytes or more that a party's call frees, and moves each block that grows.
//! Beside controls, it seeks the start of each piece and of each vector of generation that it lists, as words
//! and packed at any place, and one pair key after a store and a load. It does not read the stack, and
//! leaves other keys, seeds and the working values of proofs to wipe_moves.rs and wipe_compare.rs. One test
//! runs all cases.
#![allow(unsafe_code)]

#[path = "common/links.rs"]
mod links;

use harness::seed::Seeds;
use links::{Caller, Links};
use mldsa::Set;
use mldsa::ring::{add, mul, sub};
use nunatak::Roles;
use nunatak::hash::{self, Key, Sid};
use nunatak::keygen::{self, COEFFS, DEALT, DIGITS, Job, Listed, S1_LEN, S2_LEN, Share};
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicUsize, Ordering::SeqCst};

/// Bytes kept of freed blocks, in all.
const CAP: usize = 1 << 27;
/// Blocks below this size hold no vector of the key and are not kept.
const LEAST: usize = 256;
/// No party is in a call: blocks freed then are not kept.
const NOBODY: usize = usize::MAX;

static WHO: AtomicUsize = AtomicUsize::new(NOBODY);
static AT: AtomicUsize = AtomicUsize::new(0);
static LOG: AtomicPtr<u8> = AtomicPtr::new(std::ptr::null_mut());
static BUSY: AtomicBool = AtomicBool::new(false);

/// Keeps a copy of the block of n bytes at p, which a party's call frees, if it holds a nonzero byte.
///
/// # Safety
/// p must point to n readable bytes.
unsafe fn keep(p: *const u8, n: usize) {
    let who = WHO.load(SeqCst);
    if who == NOBODY || n < LEAST {
        return;
    }
    let block = unsafe { std::slice::from_raw_parts(p, n) };
    if block.iter().all(|&b| b == 0) {
        return;
    }
    while BUSY.compare_exchange(false, true, SeqCst, SeqCst).is_err() {
        std::hint::spin_loop();
    }
    let mut log = LOG.load(SeqCst);
    if log.is_null() {
        log = unsafe { System.alloc_zeroed(Layout::from_size_align(CAP, 8).unwrap()) };
        LOG.store(log, SeqCst);
    }
    let at = AT.load(SeqCst);
    if !log.is_null() && at + 16 + n <= CAP {
        unsafe {
            std::ptr::copy_nonoverlapping((who as u64).to_le_bytes().as_ptr(), log.add(at), 8);
            std::ptr::copy_nonoverlapping((n as u64).to_le_bytes().as_ptr(), log.add(at + 8), 8);
            std::ptr::copy_nonoverlapping(p, log.add(at + 16), n);
        }
        AT.store(at + 16 + n, SeqCst);
    }
    BUSY.store(false, SeqCst);
}

/// The system's allocator, with fresh blocks zeroed, every growth a move, and a copy kept of each freed block.
struct Keep;

unsafe impl GlobalAlloc for Keep {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, p: *mut u8, layout: Layout) {
        unsafe {
            keep(p, layout.size());
            System.dealloc(p, layout)
        }
    }

    unsafe fn realloc(&self, p: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        unsafe {
            let q = System.alloc_zeroed(Layout::from_size_align_unchecked(size, layout.align()));
            if !q.is_null() {
                std::ptr::copy_nonoverlapping(p, q, layout.size().min(size));
                keep(p, layout.size());
                System.dealloc(p, layout);
            }
            q
        }
    }
}

#[global_allocator]
static KEEP: Keep = Keep;

/// The blocks kept since the last call, each with the party whose call freed it.
fn freed() -> Vec<(usize, Vec<u8>)> {
    while BUSY.compare_exchange(false, true, SeqCst, SeqCst).is_err() {
        std::hint::spin_loop();
    }
    let (log, end) = (LOG.load(SeqCst), AT.load(SeqCst));
    let mut out = Vec::new();
    let mut at = 0;
    while at < end {
        let mut head = [0u8; 16];
        unsafe { std::ptr::copy_nonoverlapping(log.add(at), head.as_mut_ptr(), 16) };
        let who = u64::from_le_bytes(head[..8].try_into().unwrap()) as usize;
        let n = u64::from_le_bytes(head[8..].try_into().unwrap()) as usize;
        let mut block = vec![0u8; n];
        unsafe { std::ptr::copy_nonoverlapping(log.add(at + 16), block.as_mut_ptr(), n) };
        out.push((who, block));
        at += 16 + n;
    }
    AT.store(0, SeqCst);
    BUSY.store(false, SeqCst);
    out
}

/// Runs f as party i, so that the blocks that it frees are kept under i.
fn as_party<T>(i: usize, f: impl FnOnce() -> T) -> T {
    WHO.store(i, SeqCst);
    let out = f();
    WHO.store(NOBODY, SeqCst);
    out
}

/// The 32-bit words of a block, least byte first.
fn words(bytes: &[u8]) -> Vec<u32> {
    bytes.as_chunks::<4>().0.iter().map(|c| u32::from_le_bytes(*c)).collect()
}

/// count values at 23 bits each from the start of bytes.
fn unpacked(bytes: &[u8], count: usize) -> Vec<u32> {
    (0..count / 256).flat_map(|p| mldsa::encode::unpack(bytes, 736 * p, 23)).collect()
}

/// -x mod q for each value.
fn negated(x: &[u32]) -> Vec<u32> {
    x.iter().map(|&v| sub(0, v)).collect()
}

/// True if some block holds the 64 words of target from its start, or from its place s2, as words.
fn holds(blocks: &[(usize, Vec<u8>)], target: &[u32]) -> bool {
    let marks = [&target[..64], &target[S1_LEN..S1_LEN + 64]];
    blocks.iter().any(|(_, b)| {
        let w = words(b);
        w.len() >= 64 && w.windows(64).any(|x| marks.contains(&x))
    })
}

/// True if some block holds the first 64 values of target as words, or its first 64 bytes at 23 bits a value, at any
/// place.
fn starts(blocks: &[(usize, Vec<u8>)], target: &[u32]) -> bool {
    let mut packed = [0u8; 736];
    mldsa::encode::pack(&target[..256].try_into().unwrap(), 23, &mut packed, 0);
    let plain: Vec<u8> = target[..64].iter().flat_map(|v| v.to_le_bytes()).collect();
    blocks
        .iter()
        .any(|(_, b)| b.windows(64).any(|x| x == &packed[..64]) || b.windows(256).any(|x| x == plain))
}

/// A piece of a share, s1 then s2.
fn piece(share: &Share, j: usize) -> Vec<u32> {
    let mut v = share.s1()[j].clone();
    v.extend_from_slice(&share.s2()[j]);
    v
}

/// All rounds and the last delivery of a run, each party's calls as that party, with the run's sid.
fn drive(job: Job, states: Vec<Listed>, steps: usize) -> (Vec<Share>, Sid) {
    let mut states = Caller::all(&Links::unsigned(Seeds::Fixed("wipe")), job, states);
    let mut inputs = vec![Vec::new(); 3];
    for step in 0..steps {
        let (mut next, mut replies) = (Vec::new(), Vec::new());
        for (i, state) in states.into_iter().enumerate() {
            let (state, reply) = as_party(i, || state.round(&inputs[i])).unwrap();
            next.push(state);
            replies.push(reply);
        }
        inputs = links::relay(job, step, &replies).unwrap();
        states = next;
    }
    let sid = states[0].sid().unwrap();
    let finish = |(i, s): (usize, Caller)| as_party(i, || s.finish(&inputs[i])).unwrap();
    (states.into_iter().enumerate().map(finish).collect(), sid)
}

/// The vectors of a generation, made again from the pair keys as section 7 of the specification gives them: the
/// digits, the two parts of the dealt bits, the factors of the proofs, d_1, d_2 and the halves of the pieces. The
/// third piece that they give must be the one that the parties hold.
fn of_generation(
    keys: &[Key; 3],
    sid: &Sid,
    roles: Roles,
    pieces: &[Vec<u32>; 3],
) -> Vec<(&'static str, Vec<u32>)> {
    let (a, b, c) = (roles.a(), roles.b(), roles.c());
    let digits = |j: usize| -> Vec<u32> {
        let mut stream = hash::stream(&keys[j], sid, b"nunatak/keygen-digit", 0);
        (0..DIGITS).map(|_| hash::below(&mut stream, 3, 3)).collect()
    };
    let (xa, xb, xc) = (digits(a), digits(b), digits(c));
    let mut o1 = vec![0; DEALT];
    hash::uniform(&mut hash::stream(&keys[a], sid, b"nunatak/keygen-dealt", 0), &mut o1);
    let bit = |k: usize| ((xa[k / 2] + xb[k / 2]) % 3 == k as u32 % 2 + 1) as u32;
    let o2: Vec<u32> = (0..DEALT).map(|k| sub(bit(k), o1[k])).collect();
    let weighed = |o: &[u32]| -> Vec<u32> { (0..DEALT).map(|k| mul([3, 3, 1, 1][k % 4], o[k])).collect() };
    let (u1, u2) = (weighed(&o1), weighed(&o2));
    let q = mldsa::Q;
    let v: Vec<u32> = xc.iter().flat_map(|&x| [[1, 2], [1, q - 1], [q - 2, q - 1]][x as usize]).collect();
    let message = |u: &[u32], piece: &[u32]| -> Vec<u32> {
        let sum = |k: usize| (4 * k..4 * k + 4).fold(0, |s, t| add(s, mul(u[t], v[t])));
        (0..COEFFS).map(|k| sub(sum(k), piece[k])).collect()
    };
    let (d1, d2) = (message(&u1, &pieces[a]), message(&u2, &pieces[b]));
    let third = |k: usize| add(add(d1[k], d2[k]), sub(3 * xc[2 * k] + xc[2 * k + 1], 4));
    assert!((0..COEFFS).all(|k| third(k) == pieces[c][k]), "the vectors made again give s_C");
    let first: Vec<u32> = (0..3 * DEALT).map(|k| (xa[k / 6] == k as u32 % 3) as u32).collect();
    let second: Vec<u32> =
        (0..3 * DEALT).map(|k| ((xb[k / 6] + k as u32 % 3) % 3 == (k / 3 % 2) as u32 + 1) as u32).collect();
    let mut out = vec![("x_A", xa), ("x_B", xb), ("x_C", xc), ("the factors of x_C", v)];
    out.extend([("the bits of x_A", first[..256].to_vec()), ("the bits of x_B", second[..256].to_vec())]);
    for (name, x) in [("o^(1)", o1), ("o^(2)", o2), ("d_1", d1), ("d_2", d2)] {
        out.push((name, negated(&x)));
        out.push((name, x));
    }
    out.extend([("the factors of o^(1)", u1), ("the factors of o^(2)", u2)]);
    for piece in pieces {
        for half in [&piece[..S1_LEN], &piece[S1_LEN..]] {
            out.extend([("a piece", half.to_vec()), ("a negated piece", negated(half))]);
        }
    }
    out
}

/// A generation in roles (0, 1, 2), then the drop of the shares, each as its party: no freed block holds a vector that
/// of_generation lists. The control drops each of them unwiped, as words and packed after an odd number of bytes.
fn generation_leaves_no_piece() {
    let (roles, list) = (Roles::new(0, 1, 2).unwrap(), Links::unsigned(Seeds::Fixed("wipe")).keys);
    let _ = freed();
    let states = (0..3)
        .map(|i| Listed::new(i, roles, &list, &[i as u8 + 1; 32], &[i as u8 + 4; 32], 0).unwrap())
        .collect();
    let (shares, sid) = drive(Job::Generate(roles), states, 9);
    let pieces = [piece(&shares[1], 0), piece(&shares[0], 1), piece(&shares[0], 2)];
    let keys = [shares[1].keys()[0], shares[0].keys()[1], shares[0].keys()[2]];
    for (i, share) in shares.into_iter().enumerate() {
        as_party(i, || drop(share));
    }
    let blocks = freed();
    for (name, x) in of_generation(&keys, &sid, roles, &pieces) {
        assert!(!starts(&blocks, &x), "a party frees {name}");
        let mut packed = vec![0u8; 19 + 736];
        mldsa::encode::pack(&x[..256].try_into().unwrap(), 23, &mut packed, 19);
        as_party(0, || drop(packed));
        assert!(starts(&freed(), &x), "the control finds {name} packed");
        as_party(0, || drop(x.clone()));
        assert!(starts(&freed(), &x), "the control finds {name} as words");
    }
}

/// A split, a refused split and the drop of the split's outputs free no copy of s1, s2 or a dealt piece; a copy of a
/// party's bytes dropped unwiped is found (the control). Then an import frees no piece.
fn split_and_import_leave_no_piece() {
    let (mut pk, mut sk) = (vec![0; 1952], vec![0; 4032]);
    assert!(mldsa::keygen(Set::MlDsa65, &[5; 32], &mut pk, &mut sk));
    let parts = mldsa::encode::sk_decode(Set::MlDsa65, &sk);
    let mut s: Vec<u32> = (0..S1_LEN).map(|i| parts.s1[i / 256][i % 256]).collect();
    s.extend((0..S2_LEN).map(|i| parts.s2[i / 256][i % 256]));
    let _ = freed();
    let dealt = as_party(0, || keygen::split(&sk, &[1; 32], &[vec![1], vec![2], vec![3]]).unwrap());
    let blocks = freed();
    assert!(!holds(&blocks, &s), "the split frees s");
    // After pk and t0, party 0's bytes hold pieces 1 and 2, and party 1's begin with piece 0.
    let (start, length) = (1952 + 4416, COEFFS / 256 * 736);
    let places = [&dealt[1][start..], &dealt[0][start..], &dealt[0][start + length..]];
    let (pieces, marks) = (places.map(|b| unpacked(b, COEFFS)), places.map(|b| b[..64].to_vec()));
    assert!((0..COEFFS).all(|c| add(add(pieces[0][c], pieces[1][c]), pieces[2][c]) == s[c]));
    let found = |blocks: &[(usize, Vec<u8>)]| {
        let packed = |mark: &[u8]| blocks.iter().any(|(_, b)| b.windows(64).any(|x| x == mark));
        [0, 1, 2].map(|j| holds(blocks, &pieces[j]) || packed(&marks[j]))
    };
    assert_eq!(found(&blocks), [false; 3], "the split frees a piece");
    let mut bad = sk.clone();
    bad[70] ^= 1;
    assert!(as_party(0, || keygen::split(&bad, &[1; 32], &[vec![1], vec![2], vec![3]])).is_err());
    assert!(!holds(&freed(), &s), "the refused split frees s");
    // Under a damaged rho the image of the key is as secret as s1, so the refusal frees no block with a value.
    let mut bad = sk.clone();
    bad[3] ^= 1;
    assert!(as_party(0, || keygen::split(&bad, &[1; 32], &[vec![1], vec![2], vec![3]])).is_err());
    assert!(freed().is_empty(), "the split that refuses a damaged rho frees a part of t");
    as_party(0, || drop(dealt[0].to_vec()));
    assert_eq!(found(&freed()), [false, true, true], "the control finds a copy of a party's bytes");
    as_party(0, || drop(pieces[0].clone()));
    assert_eq!(found(&freed()), [true, false, false], "the control finds a piece as words");
    let list = Links::unsigned(Seeds::Fixed("wipe")).keys;
    let states: Vec<Listed> = (0..3)
        .map(|i| {
            as_party(i, || Listed::import(i, &dealt[i], &list, &[i as u8 + 7; 32], &[9; 32], 0).unwrap())
        })
        .collect();
    as_party(0, || drop(dealt));
    assert_eq!(
        found(&freed()),
        [false; 3],
        "the start of the import or the drop of the split's outputs frees a piece"
    );
    let (shares, _) = drive(Job::Import, states, 4);
    assert!(pieces == [piece(&shares[1], 0), piece(&shares[0], 1), piece(&shares[0], 2)]);
    // The stored form holds values in three bytes each. A store, a load and two refused loads free none of them.
    let three = |v: &[u32]| v[..32].iter().flat_map(|x| x.to_le_bytes()[..3].to_vec()).collect::<Vec<u8>>();
    let sought = [three(&pieces[1]), three(&pieces[2]), shares[0].keys()[2].to_vec()];
    let seen = |blocks: &[(usize, Vec<u8>)]| {
        let any = |s: &Vec<u8>| blocks.iter().any(|b| b.1.windows(s.len()).any(|w| w == &s[..]));
        (found(blocks), sought.iter().any(any))
    };
    assert_eq!(found(&freed()), [false; 3], "the rounds of the import free a piece");
    let stored = as_party(0, || shares[0].encode().unwrap());
    as_party(0, || drop(Share::decode(&stored).unwrap()));
    let mut late = stored.clone();
    let end = late.len() - 32;
    late[end - 1] = 255;
    assert!(as_party(0, || Share::decode(&late)).is_none());
    let digest = mldsa::Xof::labelled(b"nunatak/stored-share").with(&late[..end]).digest32();
    late[end..].copy_from_slice(&digest);
    assert!(as_party(0, || Share::decode(&late)).is_none());
    let copy = stored.to_vec();
    as_party(0, || drop((stored, late)));
    assert_eq!(seen(&freed()), ([false; 3], false), "a store or a load frees a secret");
    as_party(0, || drop(copy));
    assert!(seen(&freed()).1, "the control finds a copy of the string");
    for (i, share) in shares.into_iter().enumerate() {
        as_party(i, || drop(share));
    }
    assert_eq!(found(&freed()), [false; 3], "the import frees a piece");
}

#[test]
fn key_generation_split_and_import_leave_no_piece_in_freed_memory() {
    generation_leaves_no_piece();
    split_and_import_leave_no_piece();
}

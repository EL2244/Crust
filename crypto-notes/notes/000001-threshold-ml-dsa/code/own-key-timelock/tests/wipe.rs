//! Neither a freed block of the heap nor the stack below a finished call holds a secret. The test forms the secrets
//! from the specification, and reads the stack of its own thread through /proc/self/mem.
#![cfg(target_os = "linux")]
#![allow(unsafe_code)]
use harness::seed::fixed;
use harness::stock::{self, Signer};
use kem::Set::MlKem1024;
use mldsa::{Stream, Xof};
use own_key_timelock::*;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::hint::black_box;
use std::os::unix::fs::FileExt;

/// Eight secret bytes with all bits flipped, so that the search leaves no copy itself, and the name of the secret.
type Sought = &'static [(u64, &'static str)];
type Named = Vec<(&'static str, Vec<u8>)>;

/// Bytes of stack that the test reads, more than any call uses.
const DEPTH: usize = 1 << 19;
const PAINT: u8 = 0xa5;
const VIEWS: [u64; 2] = [5, 9];
const CUT: Cutoffs = Cutoffs { plan: 0, digests: 1, salt: 1, keys: 2 };
const M: [u8; 32] = *b"a message of exactly 32 bytes...";

thread_local! {
    static SOUGHT: Cell<Option<Sought>> = const { Cell::new(None) };
    static FOUND: Cell<Option<&'static str>> = const { Cell::new(None) };
}

fn found(bytes: &[u8], sought: Sought) -> Option<&'static str> {
    let mut flipped = bytes.array_windows().map(|w| !u64::from_ne_bytes(*w));
    flipped.find_map(|w| sought.binary_search_by_key(&w, |s| s.0).ok().map(|at| sought[at].1))
}

/// An allocator that searches each block before it frees it. A block that grows always moves.
struct Search;

unsafe impl GlobalAlloc for Search {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if let Ok(Some(sought)) = SOUGHT.try_with(Cell::get) {
            let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
            FOUND.set(FOUND.get().or(found(bytes, sought)));
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static SEARCH: Search = Search;

fn seek(secrets: &Named) -> Sought {
    let words = |(name, x): &(&'static str, Vec<u8>)| {
        Vec::from_iter(x.as_chunks().0.iter().map(|c| (!u64::from_ne_bytes(*c), *name)))
    };
    let mut out = Vec::from_iter(secrets.iter().flat_map(words));
    out.sort();
    out.leak()
}

#[inline(never)]
fn paint() {
    black_box(&mut [PAINT; DEPTH + 4096]);
}

/// An address just below the frame of the caller.
#[inline(never)]
fn here() -> usize {
    let x = 0u8;
    black_box(&raw const x) as usize
}

/// Calls f below some room, which the read of the stack then takes for its own frames.
#[inline(never)]
fn call(f: &mut dyn FnMut()) {
    let room = [0u8; 1024];
    black_box(&room);
    black_box(f)();
    black_box(&room);
}

/// The name of a secret that f leaves in a freed block or a dead frame, and the stack from the deepest byte written.
#[inline(never)]
fn left(secrets: &Named, f: &mut dyn FnMut()) -> (Option<&'static str>, Vec<u8>) {
    let (memory, mut stack) = (std::fs::File::open("/proc/self/mem").unwrap(), vec![0; DEPTH]);
    let sought = seek(secrets);
    paint();
    SOUGHT.set(Some(sought));
    call(f);
    SOUGHT.set(None);
    memory.read_exact_at(&mut stack, (here() - DEPTH) as u64).unwrap();
    let stack = stack.split_off(stack.iter().take_while(|&&b| b == PAINT).count());
    (FOUND.take().or(found(&stack, sought)), stack)
}

/// The call leaves no secret. Below its first frames lie zeros for 128 KiB or more, but for the wipes' own bytes.
#[track_caller]
fn clean(secrets: &Named, f: &mut dyn FnMut()) {
    let (name, stack) = left(secrets, f);
    assert_eq!(name, None);
    let deep = stack[..stack.len().saturating_sub(4096)].iter().filter(|&&b| b != 0).count();
    assert!(stack.len() >= 128 << 10 && deep <= 256, "{} bytes deep, {deep} left", stack.len());
}

fn stream(name: &str, fields: &[&[u8]]) -> Stream {
    let mut x = Xof::labelled(format!("own-key-timelock/{name}").as_bytes());
    fields.iter().for_each(|f| x.absorb_string(f));
    x.finish()
}

fn read<const N: usize>(s: &mut Stream) -> [u8; N] {
    let mut out = [0; N];
    s.squeeze(&mut out);
    out
}

/// The numbers of 12 bits in a string.
fn twelves(bytes: &[u8]) -> impl Iterator<Item = u32> {
    let word = |c: &[u8; 3]| u32::from_le_bytes([c[0], c[1], c[2], 0]);
    bytes.as_chunks().0.iter().map(word).flat_map(|x| [x & 0xfff, x >> 12])
}

fn value(s: &mut Stream) -> Vec<u32> {
    let mut v = Vec::new();
    while v.len() < 21 {
        v.extend(twelves(&read::<3>(s)).filter(|&x| x < 3329));
    }
    v.truncate(21);
    v
}

fn encode(v: &[u32]) -> Vec<u8> {
    let pair = |p: &[u32]| (p[0] | p.get(1).unwrap_or(&0) << 12).to_le_bytes();
    v.chunks(2).flat_map(|p| pair(p).into_iter().take(3)).take(32).collect()
}

/// Numbers as they lie in memory, in 16 bits each.
fn words(v: impl IntoIterator<Item = u32>) -> Vec<u8> {
    v.into_iter().flat_map(|x| (x as u16).to_ne_bytes()).collect()
}

/// A value in words of 16 and of 32 bits, each cut to whole groups of eight bytes.
fn forms(v: &[u32]) -> Vec<u8> {
    words(v[..20].iter().copied()).into_iter().chain(v[..20].iter().flat_map(|x| x.to_ne_bytes())).collect()
}

struct World {
    epoch: Epoch,
    signers: Vec<Signer>,
    keys: Vec<Vec<u8>>,
    roots: Vec<[u8; 32]>,
}

impl World {
    fn new() -> World {
        let signers =
            Vec::from_iter((0..7).map(|j| Signer::from_seed(stock::Set::MlDsa65, &fixed("vote", j))));
        let keys = Vec::from_iter(signers.iter().map(Signer::public_key));
        let numbers = [1952u64, 0, 1, 1, 2].map(u64::to_le_bytes);
        let named = numbers.iter().map(|n| &n[..]).chain([&[][..]]).chain(keys.iter().map(|k| &k[..]));
        let committee = read(&mut stream("committee", &Vec::from_iter(named)));
        let epoch = Epoch { chain: [1; 32], number: 2, committee, n: 7, rule: Rule::Late };
        World { epoch, signers, keys, roots: (0..8).map(|j| fixed("root", j)).collect() }
    }

    fn first(&self) -> Digests {
        Digests::new(&[1; 32], 2, Rule::Late, mldsa::Set::MlDsa65, &self.keys, &VIEWS, CUT, &[]).unwrap()
    }

    fn second(&self) -> Keys {
        let mut first = self.first();
        for j in 0..7 {
            let b = first.batch(j, &self.roots[j]).unwrap();
            let sig = self.signers[j].sign(BATCH_CONTEXT, &b.message);
            assert!(first.take(j, Place { height: 1, index: j as u64 }, &b.items, &sig));
        }
        first.close(&[])
    }

    /// The board, on which party 2 has posted the keys of party 1, and the keys that count.
    fn board(&self) -> (Board, Vec<Vec<u8>>) {
        let mut second = self.second();
        let posted =
            Vec::from_iter([0, 1, 1, 3, 4, 5, 6].map(|j| second.batch(j, &self.roots[j]).unwrap().items));
        for (j, items) in posted.iter().enumerate() {
            let message = self.epoch.batch(j, &VIEWS, Some([0; 32]), items).unwrap();
            let sig = self.signers[j].sign(BATCH_CONTEXT, &message);
            assert!(second.take(j, Place { height: 2, index: j as u64 }, items, &sig));
        }
        (second.close(), posted)
    }

    /// A root, and what follows from it at place j. The digests are among these if they never leave.
    fn of_root(&self, j: usize, root: &[u8; 32], digests: bool) -> Named {
        let (mut out, place) = (vec![("root", root.to_vec())], (j as u64).to_le_bytes());
        for view in VIEWS {
            let cx = self.epoch.context(view);
            let r: [u8; 32] = read(&mut stream("release", &[root, &cx, &place]));
            let seed = read(&mut stream("seed", &[&cx, &[0; 32], &place, &r]));
            let dk = kem::expanded_key(MlKem1024, &seed);
            let sigma = Xof::sha3_512().with(&seed[..32]).with(&[4]).digest64()[32..].to_vec();
            out.extend([("release", r.to_vec()), ("seed", seed.to_vec()), ("noise seed", sigma)]);
            out.extend([("secret vector", words(twelves(&dk[..1536]))), ("packed key", dk[..1536].to_vec())]);
            if digests {
                out.push(("digest", read::<32>(&mut stream("announce", &[&cx, &place, &r])).to_vec()));
            }
        }
        out
    }

    /// What a sender draws and derives for view 5, with a test that these values give its bytes.
    fn of_sender(&self, table: &Planned, posted: &[Vec<u8>], fresh: &[u8; 64], bytes: &[u8]) -> Named {
        let (d, cx) = (table.digest(), self.epoch.context(5));
        let sigma = value(&mut stream("secret", &[&d, b"l", &M, fresh]));
        let mut s = stream("expand", &[&cx, &encode(&sigma)]);
        let a = Vec::from_iter((0..7).map(|_| value(&mut s)));
        let coins = Vec::from_iter((0..7).map(|_| read::<32>(&mut s)));
        let pad: [u8; 32] = read(&mut stream("mask", &[&d, b"l", &encode(&sigma)]));
        let mut out = vec![("message", M.to_vec()), ("fresh bytes", fresh.to_vec()), ("mask", pad.to_vec())];
        out.extend([("packed secret", encode(&sigma)), ("secret", forms(&sigma))]);
        out.extend(a.iter().map(|x| ("coefficient", forms(x))));
        out.extend(coins.iter().map(|x| ("coins", x.to_vec())));
        let (w, v) = bytes[5 * SLOT_BYTES..].split_at(32);
        for j in 0..5 {
            let ek = &posted[j][..KEM_BYTES];
            let (c, key) = kem::encapsulate(MlKem1024, ek, &coins[j]).unwrap();
            let r = Xof::sha3_512().with(&coins[j]).with(&Xof::sha3_256().with(ek).digest32()).digest64();
            let mut s = stream("wrap", &[&d, b"l", w, v, &(j as u64).to_le_bytes(), &c, &key[..]]);
            let (tag, pad) = (read::<32>(&mut s), value(&mut s));
            let x = j as u32 + 1;
            let share = Vec::from_iter((0..21).map(|i| (sigma[i] + a[0][i] * x + a[1][i] * x * x) % 3329));
            let padded = Vec::from_iter((0..21).map(|i| (share[i] + pad[i]) % 3329));
            assert!([&c[..], &encode(&padded), &tag].concat() == bytes[j * SLOT_BYTES..][..SLOT_BYTES]);
            out.extend([("shared key", r.to_vec()), ("share", forms(&share)), ("pad", forms(&pad))]);
        }
        out
    }
}

fn parties(w: &World) {
    let (first, second, (board, _)) = (w.first(), w.second(), w.board());
    let (own, other) = (w.of_root(0, &w.roots[0], false), w.of_root(0, &w.roots[7], true));
    clean(&own, &mut || assert!(first.batch(0, &w.roots[0]).is_some()));
    clean(&own, &mut || assert!(first.batch(7, &w.roots[0]).is_none()));
    clean(&own, &mut || assert!(second.batch(0, &w.roots[0]).is_ok()));
    clean(&own, &mut || assert!(second.batch(7, &w.roots[0]).is_err()));
    clean(&other, &mut || assert!(second.batch(0, &w.roots[7]).is_err()));
    let field = |j, root, epoch| board.field(j, root, Vote::Finalize, epoch, 5);
    clean(&other, &mut || assert!(field(0, &w.roots[7], 2).is_none()));
    clean(&own, &mut || assert!(field(0, &w.roots[0], 3).is_none()));
    // Party 2 meets its digest and fails on its key, and party 6 has no slot, so their releases stay.
    clean(&w.of_root(2, &w.roots[2], false), &mut || assert!(field(2, &w.roots[2], 2).is_none()));
    clean(&w.of_root(6, &w.roots[6], false), &mut || assert!(field(6, &w.roots[6], 2) == Some([0; 32])));
    let shown = field(0, &w.roots[0], 2).unwrap();
    let kept = Vec::from_iter(own.iter().filter(|x| x.1 != shown).cloned());
    assert_eq!(kept.len() + 1, own.len());
    clean(&kept, &mut || assert!(field(0, &w.roots[0], 2).is_some()));

    // The inner calls, whose results are the caller's.
    let cx = w.epoch.context(5);
    clean(&kept, &mut || _ = black_box(release(&w.roots[0], &cx, 0)));
    clean(&own, &mut || _ = black_box(key_of(&cx, &[0; 32], 0, &shown)));
    let entry = |j| {
        let r = release(&w.roots[j], &cx, j);
        Some(Entry { key: key_of(&cx, &[0; 32], j, &r), digest: digest_of(&cx, j, &r) })
    };
    let table = Table::for_rule(&w.epoch, 5, &[0; 32], &[0, 1, 2, 3, 4, 5, 6].map(entry)).unwrap();
    clean(&kept, &mut || assert!(table.field(0, &shown).is_some()));

    // The controls: copies are found on the heap and on the stack, and the check of a public field clears nothing.
    assert_eq!(left(&own, &mut || drop(black_box(shown.to_vec()))).0, Some("release"));
    assert_eq!(left(&own, &mut || _ = black_box(&mut { w.roots[0] })).0, Some("root"));
    assert!(left(&kept, &mut || assert!(board.check(0, Vote::Finalize, 2, 5, &shown))).0.is_some());
}

fn senders(w: &World) {
    let ((board, posted), fresh) = (w.board(), Box::new(fixed("seal", 0)));
    let table = board.table(2, 5).unwrap();
    let secrets = w.of_sender(table, &posted, &fresh, &table.seal(b"l", &M, &fresh, 2).unwrap());
    clean(&secrets, &mut || assert!(table.seal(b"l", &M, &fresh, 2).is_some()));

    let (lasting, drawn) = (Box::new(fixed("lasting", 0)), Box::new(fixed("drawn", 0)));
    let (mut root, mut mixed) = (Box::new([0; 32]), Box::new([0; 64]));
    assert!(hashed_root(&lasting, &w.keys[0], &mut drawn.clone(), &mut root));
    assert!(hedged(b"n", &lasting, &mut fresh.clone(), &mut mixed));
    let all = [&lasting[..], &drawn[..], &fresh[..], &root[..], &mixed[..]];
    let secrets = Vec::from_iter(all.map(|x| ("an input or a result", x.to_vec())));
    let (mut one, mut two) = (drawn.clone(), fresh.clone());
    clean(&secrets, &mut || assert!(!hashed_root(&[0; 32], &w.keys[0], &mut one, &mut root)));
    clean(&secrets, &mut || assert!(!hedged(b"n", &[0; 32], &mut two, &mut mixed)));
    // Each call erases its fresh bytes, so the second one refuses.
    let (mut drawn, mut fresh) = (drawn, fresh);
    for sound in [true, false] {
        clean(&secrets, &mut || assert!(sound == hashed_root(&lasting, &w.keys[0], &mut drawn, &mut root)));
        clean(&secrets, &mut || assert!(sound == hedged(b"n", &lasting, &mut fresh, &mut mixed)));
    }
}

#[test]
fn the_calls_on_secrets_leave_no_copy() {
    let run = || {
        let w = World::new();
        parties(&w);
        senders(&w);
    };
    std::thread::Builder::new().stack_size(8 << 20).spawn(run).unwrap().join().unwrap();
}

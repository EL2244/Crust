//! What the steps leave on the stack. After each step the test reads the stack of its own thread through
//! /proc/self/mem, and looks there for the secrets of the dealer and of one party, in the forms that the code uses.
use super::*;
use std::collections::{BTreeSet, HashMap};
use std::hint::black_box;
use std::os::unix::fs::FileExt;

/// Bytes of stack that the test reads, more than any step uses.
const DEPTH: usize = 1 << 21;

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

/// Fills the stack below the caller with one byte.
#[inline(never)]
fn fill(byte: u8) {
    black_box(&mut [byte; DEPTH + 4096]);
}

/// What f leaves on a stack that was filled with one byte, from the deepest other byte up to this frame.
#[inline(never)]
fn left_on<T>(byte: u8, f: impl FnOnce() -> T) -> Vec<u8> {
    let (memory, mut stack) = (std::fs::File::open("/proc/self/mem").unwrap(), vec![0; DEPTH]);
    let (mut f, mut out) = (Some(f), None);
    fill(byte);
    call(&mut || out = f.take().map(|f| f()));
    memory.read_exact_at(&mut stack, (here() - DEPTH) as u64).unwrap();
    let unused = stack.iter().take_while(|&&b| b == byte).count();
    assert!(out.is_some() && unused > DEPTH / 4);
    stack.split_off(unused)
}

/// What f leaves on a cleared stack.
fn left<T>(f: impl FnOnce() -> T) -> Vec<u8> {
    left_on(0, f)
}

/// The KiB of the longest run of zeros that f leaves on a stack that held none.
fn zeros<T>(f: impl FnOnce() -> T) -> usize {
    left_on(0xa5, f).split(|&b| b != 0).map(<[u8]>::len).max().unwrap() >> 10
}

/// Named parts of secrets: 16 bytes of a string, or 128 bytes of a polynomial, since short coefficients repeat by chance.
#[derive(Default)]
struct Secrets(HashMap<Vec<u8>, &'static str>);

impl Secrets {
    fn parts(&mut self, name: &'static str, bytes: &[u8], len: usize) {
        self.0.extend(bytes.chunks_exact(len).map(|p| (p.to_vec(), name)));
    }
    fn string(&mut self, name: &'static str, bytes: &[u8]) {
        self.parts(name, bytes, 16);
    }
    fn polys(&mut self, name: &'static str, v: &[Poly]) {
        self.parts(name, &v.iter().flatten().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>(), 128);
    }
    /// Polynomials over the integers, mod q, and as transforms.
    fn signed(&mut self, name: &'static str, v: &[SignedPoly]) {
        self.polys(name, &v.iter().map(|p| p.map(|a| a as u32)).collect::<Vec<_>>());
        let mut v: Vec<Poly> = v.iter().map(ring::lifted).collect();
        self.polys(name, &v);
        v.iter_mut().for_each(ring::ntt);
        self.polys(name, &v);
    }
    fn pair(&mut self, name: &'static str, x: &Pair) {
        self.signed(name, &x.one);
        self.signed(name, &x.two);
    }
    /// The seed of ML-KEM, the value sigma, and the transform of the secret vector at 16 bits a coefficient.
    fn kem(&mut self, seed: &[u8; 64]) {
        self.string("KEM seed", seed);
        self.string("KEM sigma", &mldsa::Xof::sha3_512().with(&seed[..32]).with(&[4]).digest64()[32..]);
        let packed = kem::expanded_key(kem::Set::MlKem1024, seed);
        let two = |b: &[u8]| [b[0], b[1] & 15, (b[1] >> 4) | (b[2] << 4), b[2] >> 4];
        self.parts("KEM vector", &packed[..1536].chunks(3).flat_map(two).collect::<Vec<_>>(), 128);
    }
    /// What the dealer draws and what the parties load.
    fn key(&mut self, dealer: &[u8; 64], d: &Dealt, parties: &[Signer]) {
        self.string("dealer's seed", dealer);
        let keys: Vec<Vec<u8>> = d.seeds.iter().map(crate::enrol).collect();
        let dealer = &hash::dealing(dealer, &parties[0].g.row.name(), &keys).0;
        self.string("secret of the deal", &dealer[..]);
        let mut sum = piece::zero();
        for (j, p) in parties.iter().enumerate() {
            let shared = ext::decaps(&d.seeds[j], &d.parcels[j][..KEM]);
            self.kem(&d.seeds[j]);
            self.string("coins of a parcel", &hash::deal(dealer, 3, p.i, 0, 32).0);
            self.string("key of a parcel", &shared.0[..]);
            self.string("pad of a parcel", &hash::parcel_pad(&shared.0, p.g.row.share_len()).0);
            self.string("lasting key or key of a pair", &p.keys.0);
            self.pair("piece", &p.piece.0);
            for (x, total) in [(&p.piece.0.one, &mut sum.0.one), (&p.piece.0.two, &mut sum.0.two)] {
                total.iter_mut().flatten().zip(x.iter().flatten()).for_each(|(s, a)| *s += a);
            }
        }
        self.pair("sum of the pieces", &sum.0);
    }
    /// What a party draws and computes in one session.
    fn session(&mut self, s: &Signer, fresh: &[u8; 48], token: &Digest, f: &Flagged) {
        let g = &s.g;
        self.string("fresh bytes", fresh);
        self.string("token", token);
        self.string("coins", &hash::coins(token, &f.label, 8 * g.row.attempts).0);
        self.string("bytes of pads", hash::pad(token, &f.label, 0, g.pad.blocks()).0.as_flattened());
        self.signed("pads", &s.pads(token, &f.label).0.0);
        for k in 0..g.row.attempts {
            self.string("bytes of a nonce", hash::nonce(token, k as u16, g.nonce.blocks()).0.as_flattened());
            self.pair("nonce", &f.nonces[k].0);
            self.polys("image of a nonce", &piece::image(&g.key.a, &f.nonces[k].0).0);
            if let Some(p) = &f.picks[k] {
                self.pair("shift", &piece::shift(&p.c, &s.piece.0).0);
            }
            for j in (1..g.row.n + 1).filter(|&j| j != s.i) {
                self.string("mask", &hash::mask(s.key(j), &f.label, k as u16, 2560 * L).0);
            }
        }
    }
    fn found(&self, stack: &[u8]) -> BTreeSet<&'static str> {
        stack.windows(16).chain(stack.windows(128)).filter_map(|w| self.0.get(w).copied()).collect()
    }
}

/// The faults that the scans find in the steps of the dealer and of party 3.
fn faults(kind: Pieces, t: u16, n: u16) -> Vec<String> {
    let (d, dealer, fresh) = (dealt(kind, t, n, 0), fixed("dealer", 0), fixed("fresh", 3));
    let parties = signers(&d);
    let (s, row, seed) = (&parties[2], &parties[2].g.row, &d.seeds[2]);
    let keys: Vec<Vec<u8>> = d.seeds.iter().map(crate::enrol).collect();
    let ((mut states, request), seeds) = (committed(&parties, 0), revealed(&parties, 0, false).1);
    let to_flag = || revealed(&parties, 0, false).0.swap_remove(2);
    let to_respond = || s.flag(to_flag(), &seeds).unwrap().0;
    let (c, f) = (states.swap_remove(2), to_respond());
    let list = [f.bits.0.iter().position(|&b| b == 1).unwrap() as u8, 0];
    let mut secrets = Secrets::default();
    secrets.key(&dealer, &d, &parties);
    secrets.session(s, &fresh, &c.token.0, &f);

    // The first control: the scan finds a planted value, and nothing else.
    let planted = left(|| {
        black_box(fresh);
    });
    assert_eq!(secrets.found(&planted), ["fresh bytes"].into());
    // Reveal computes on no secret and has no wipe.
    assert_eq!(secrets.found(&left(|| s.reveal(c, &request, b"", b"m").unwrap())), [].into());

    let (r, bare_r, bare_f) = (to_flag(), to_flag(), to_respond());
    let tagged = crate::deal(row, &keys, &dealer).unwrap().1.swap_remove(2);
    let steps = [
        ("enrol", left(|| crate::enrol(seed)), left(|| ext::kem_public(seed))),
        (
            "deal",
            left(|| crate::dealer::deal(row, &keys, &dealer).unwrap()),
            left(|| crate::dealer::deal_unwiped(row, &keys, &dealer).unwrap()),
        ),
        (
            "load",
            left(|| Signer::load(seed, 3, &d.record, &d.parcels[2]).unwrap()),
            left(|| Signer::load_body(seed, 3, &d.record, &d.parcels[2]).unwrap()),
        ),
        (
            "deal with tags",
            left(|| crate::deal(row, &keys, &dealer).unwrap()),
            left(|| crate::link::deal_body(row, &keys, &dealer).unwrap()),
        ),
        (
            "load",
            left(|| crate::Signer::load(seed, 3, &d.record, &tagged).unwrap()),
            left(|| crate::Signer::load_body(seed, 3, &d.record, &tagged).unwrap()),
        ),
        ("commit", left(|| s.commit(&fresh).unwrap()), left(|| s.commit_body(&fresh).unwrap())),
        ("flag", left(|| s.flag(r, &seeds).unwrap()), left(|| s.flag_body(bare_r, &seeds).unwrap())),
        ("respond", left(|| s.respond(f, &list).unwrap()), left(|| s.respond_body(bare_f, &list).unwrap())),
    ];
    let mut faults = Vec::new();
    for (step, wiped, bare) in steps {
        // The second control: the step leaves secrets that the scan finds if it runs without its wipe. The steps
        // before these leave none even so, since kem, mldsa and gauss wipe their own calls.
        assert!(!["flag", "respond"].contains(&step) || !secrets.found(&bare).is_empty(), "{step}");
        faults.extend(secrets.found(&wiped).iter().map(|name| format!("{step} leaves {name}")));
        // Below the first frames lie zeros, and the few bytes of the wipe's own call. Load goes deeper than its wipe
        // while it reads the public record.
        let deep = wiped[..wiped.len().saturating_sub(4096)].iter().filter(|&&b| b != 0).count();
        if step != "load" && deep > 64 {
            faults.push(format!("{step} leaves {deep} bytes"));
        }
    }
    faults
}

#[test]
fn the_steps_leave_no_secret_on_the_stack() {
    let both = || [faults(Pieces::Narrow, 5, 9), faults(Pieces::Stock, 3, 5)].concat();
    let faults = std::thread::Builder::new().stack_size(4 * DEPTH).spawn(both).unwrap().join().unwrap();
    assert!(faults.is_empty(), "{faults:?}");
}

#[test]
fn enrol_and_load_overwrite_the_stack_below_them() {
    let runs = || {
        let d = dealt(Pieces::Stock, 3, 5, 0);
        let (seed, record, parcel) = (&d.seeds[2], &d.record, &d.parcels[2]);
        [
            (zeros(|| crate::enrol(seed)), zeros(|| ext::kem_public(seed))),
            (
                zeros(|| Signer::load(seed, 3, record, parcel).unwrap()),
                zeros(|| Signer::load_body(seed, 3, record, parcel).unwrap()),
            ),
        ]
    };
    let runs = std::thread::Builder::new().stack_size(4 * DEPTH).spawn(runs).unwrap().join().unwrap();
    // The wipe writes 256 KiB of zeros. The control: without it, the wipe of kem leaves a shorter run.
    assert!(runs.iter().all(|&(wiped, bare)| wiped >= 250 && bare < 250), "{runs:?}");
}

#[test]
fn the_outer_deal_and_load_overwrite_their_own_frames() {
    let runs = || {
        let row = Row::find(Pieces::Stock, 3, 5).unwrap();
        let seeds: Vec<[u8; 64]> = (0..5).map(|i| fixed("party", i)).collect();
        let keys: Vec<Vec<u8>> = seeds.iter().map(crate::enrol).collect();
        let (record, mut parcels) = crate::deal(&row, &keys, &fixed("dealer", 0)).unwrap();
        // A load that fails at the seal writes no signer into the caller's frame.
        *parcels[2].last_mut().unwrap() ^= 1;
        // The bytes other than zero in the first 192 KiB below the frames of the caller and of the call itself.
        let near = |left: Vec<u8>| left.iter().rev().skip(1024).take(3 << 16).filter(|&&b| b != 0).count();
        [
            (
                near(left(|| crate::deal(&row, &keys, &fixed("dealer", 0)).unwrap())),
                near(left(|| crate::link::deal_body(&row, &keys, &fixed("dealer", 0)).unwrap())),
            ),
            (
                near(left(|| crate::Signer::load(&seeds[2], 3, &record, &parcels[2]).err())),
                near(left(|| crate::Signer::load_body(&seeds[2], 3, &record, &parcels[2]).err())),
            ),
        ]
    };
    let runs = std::thread::Builder::new().stack_size(4 * DEPTH).spawn(runs).unwrap().join().unwrap();
    // The control: with no wipe the frames of the hash stay.
    assert!(runs.iter().all(|&(wiped, bare)| wiped + 64 < bare), "{runs:?}");
}

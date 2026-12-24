//! A tools/ct adapter for the code on secrets that can run on 512-bit instructions, which Valgrind does not execute
//! (the lists of clmul, the streams and batches of seed-engine, the shared parts, and the calls of graupel-fhe on
//! keys).
extern crate self as harness;

#[path = "../../../../code/seed-engine/tests/common/mod.rs"]
mod common;
#[path = "../../../../../../tools/ct/ct.rs"]
mod kit;
mod meter;
mod seed;

use common::programs::{Adder, Exact, Products};
use common::rings::Primes;
use common::short::Short;
use common::signer::{Attempt, SETTINGS, metered};
use common::{Play, dealt, generated, honest, parties, terms};
use graupel_fhe::dealer::{lock_row, lock_row_linear, opening_key_fits};
use graupel_fhe::nonce::NonceReader;
use graupel_fhe::opening::{self, DEGREE, LIMBS, LOCK_KEY_LEN};
use kit::{Lib, Op};
use meter::Meter;
use seed::Seeds;
use seed_engine::keys::{Long, Terms};
use seed_engine::pieces::Pieces;
use seed_engine::program::{Family, Parties, Program, Ring, Use};
use std::sync::OnceLock;

/// Fourteen groups of four elements, with three more.
const LEN: usize = 59;

#[derive(Clone, Copy)]
#[repr(transparent)]
struct Element(clmul::Words);

impl AsRef<clmul::Words> for Element {
    fn as_ref(&self) -> &clmul::Words {
        &self.0
    }
}

impl AsMut<clmul::Words> for Element {
    fn as_mut(&mut self) -> &mut clmul::Words {
        &mut self.0
    }
}

unsafe extern "C" fn lists(op: &Op, out: *mut u8, work: *const u8) -> i32 {
    let (out, [a, b]) = unsafe { (&mut *out.cast::<[Element; LEN]>(), &*work.cast::<[[Element; LEN]; 2]>()) };
    *out = *a;
    match op.len {
        0 => clmul::times_into(out, a, b),
        1 => clmul::times_each(out, b),
        2 => clmul::square_into(out, a),
        3 => clmul::scale_add(out, a, &b[0].0),
        4 => clmul::mix(out, &b[..3], 19, 19),
        5 => out[0].0 = clmul::reduce(&clmul::dot(a, b)),
        6 => out[0].0 = clmul::inner(a, b),
        // A control: a branch on a product.
        _ => return (clmul::inner(a, b)[0] == 1 && std::hint::black_box(true)) as i32,
    }
    0
}

const FORMS: [Long; 3] = [Long::Aes, Long::Keccak, Long::Whitened];

unsafe fn seeds(out: *mut u8, work: *const u8) -> Seeds {
    unsafe { *out = *work };
    Seeds(unsafe { *work.cast() })
}

unsafe extern "C" fn stream_keys(_: &Op, out: *mut u8, work: *const u8) -> i32 {
    let seeds = unsafe { &*work.cast::<[[u8; 32]; 11]>() };
    let keys = seed_engine::long::keys(seeds, &[3; 11], Use::Source, &[1; 64], &[2; 64]);
    unsafe { out.copy_from(keys.as_ptr().cast(), 64 * 11) };
    0
}

/// Sources in each ring, long enough for the widest form of AES, and pieces.
unsafe extern "C" fn sources(op: &Op, out: *mut u8, work: *const u8) -> i32 {
    let terms = Terms { long: FORMS[op.len], ..terms(3, 1) };
    let keys = dealt(&terms, unsafe { seeds(out, work) });
    let mut p = Program::new(&terms, parties(1, 3, 3));
    for ring in [Ring::Z(13), Ring::Z(17), Ring::Z(41), Ring::P, Ring::K, Ring::F, Ring::Large] {
        p.source(Family::All, ring, if ring == Ring::K || ring == Ring::F { 40 } else { 1100 });
    }
    p.source(Family::Known(0, 0), Ring::P, 1100);
    p.source_up(1100);
    p.source_down(1100);
    p.source_small(1100);
    seed_engine::draw::outside(&keys[0], &p.outside().expect("a program"), &[1; 64]);
    let (mut pieces, mut words, runs) = (Pieces::new(&keys[0], &[2; 64]), vec![0; 90], [(7, 5), (99, 40)]);
    pieces.read(0, &runs, &mut words);
    pieces.fix(&runs);
    pieces.fill(1);
    std::hint::black_box((words, pieces.spare(0, 3), pieces.spare_under(0, 4, 1 << 63)));
    0
}

/// An entire batch of three holders and the coordinator.
unsafe extern "C" fn batch(op: &Op, out: *mut u8, work: *const u8) -> i32 {
    let (seeds, among) = (unsafe { seeds(out, work) }, parties(1, 3, 3));
    let terms = Terms { long: FORMS[op.len / 8], ..terms(3, 1) };
    let play: Box<dyn Play> = match op.len % 8 {
        0 => Box::new(Products::new(&terms, among, 5000, 2).expect("a program")),
        1 => Box::new(Adder::new(&terms, among, 70).expect("a program")),
        2 => Box::new(Exact::new(&terms, among, 40).expect("a program")),
        3 => Box::new(Primes::new(&terms, among)),
        _ => Box::new(Short::new(&terms, Parties { outsiders: 0, ..among }, 40).expect("a program")),
    };
    honest(&mut Meter, &dealt(&terms, seeds), &*play, seeds, 0).is_err() as i32
}

unsafe extern "C" fn set_up(_: &Op, out: *mut u8, work: *const u8) -> i32 {
    generated(&mut Meter, &terms(3, 1), unsafe { seeds(out, work) }).is_empty() as i32
}

unsafe extern "C" fn attempt(_: &Op, out: *mut u8, work: *const u8) -> i32 {
    let ((n, f, slots, online, flat), seeds) = (SETTINGS[2], unsafe { seeds(out, work) });
    let t = common::signer::terms(n, f, slots);
    metered(&mut Meter, &dealt(&t, seeds), &Attempt::new(&t, 1), online, flat).is_err() as i32
}

static RINGS: OnceLock<(opening::Ring, NonceReader, Vec<u32>)> = OnceLock::new();

/// Values from -1 to 2, four to a byte.
fn short(bytes: &[u8]) -> Vec<i64> {
    (0..4 * bytes.len()).map(|i| (bytes[i / 4] >> (2 * (i % 4)) & 3) as i64 - 1).collect()
}

unsafe extern "C" fn graupel(op: &Op, out: *mut u8, work: *const u8) -> i32 {
    let (ring, reader, public) = RINGS.get().unwrap();
    let bytes = unsafe { std::slice::from_raw_parts(work, 2 * DEGREE / 4 + LOCK_KEY_LEN / 4) };
    let (key, error, lock_key) =
        (short(&bytes[..DEGREE / 4]), short(&bytes[DEGREE / 4..DEGREE / 2]), short(&bytes[DEGREE / 2..]));
    let (rows, share) = (graupel_fhe::table::lock_rows(), || ring.from_integers(&key));
    let uniform = |at: usize| &public[..rows[at].primes.len() * rows[at].count];
    let words = match op.len {
        0 => lock_row(&rows[0], &key, &lock_key, uniform(0), &error),
        1 => lock_row(&rows[3], &key, &lock_key, uniform(3), &error),
        2 => lock_row_linear(&rows[3], &key, &lock_key, &error, uniform(3)).to_vec(),
        3 => vec![opening_key_fits(&key) as u32],
        4 => vec![ring.residue_fractions(&reader.shares(public, &share(), true))[0] as u32],
        _ => {
            let (mut share, public) = (share(), &public[..LIMBS * DEGREE]);
            ring.scale(&mut share, &[3; LIMBS]);
            let mut phase = ring.mul(public, &ring.from_plain(&ring.plain(&share)));
            ring.add(&mut phase, public);
            ring.subtract(&mut phase, &share);
            let sum = ring.combine(&[share, phase], &[[2; LIMBS], [5; LIMBS]]);
            vec![
                ring.fractions(&sum, 1_280)[0] as u32
                    ^ ring.residues(&sum, DEGREE)[0]
                    ^ ring.lock_coefficients(&sum)[0],
            ]
        }
    };
    unsafe { *out.cast::<u32>() = words[0] };
    0
}

/// The shared parts, which a build for x86-64-v4 compiles to 512-bit instructions.
unsafe extern "C" fn shared(op: &Op, out: *mut u8, work: *const u8) -> i32 {
    let (seeds, set, mut polys) = (unsafe { seeds(out, work) }, mldsa::Set::MlDsa65, [[0; 256]; 11]);
    let done = match op.len {
        0 => {
            let (mut pk, mut sk, mut signature) = ([0; 1952], [0; 4032], [0; 3309]);
            mldsa::keygen(set, &seeds.0, &mut pk, &mut sk)
                && mldsa::sign(set, &sk, b"", b"m", &seeds.get("rnd", 0, 0), &mut signature)
        }
        1 => {
            let (shape, (one, two)) =
                (gauss::Shape::new((9_000, 7), (496 << 20, 1), 5, 6), polys.split_at_mut(5));
            ct::open(shape.sample(
                &Vec::from_iter((0..shape.blocks()).map(|i| seeds.get("block", i, 0))),
                one,
                two,
            ))
        }
        2 => {
            let planes = gauss::Planes::new((2_000, 3), 2);
            let words =
                Vec::from_iter((0..planes.words()).map(|i| u64::from_le_bytes(seeds.get("word", i, 0))));
            ct::open(planes.sample(&words, &mut polys[..2]))
        }
        _ => {
            let (set, seed) = (kem::Set::MlKem1024, seeds.get("key", 0, 0));
            let key = kem::public_key(set, &seed);
            ct::open_slice(&key);
            let (ciphertext, _) = kem::encapsulate(set, &key, &seeds.get("coins", 0, 0)).expect("a key");
            ct::open_slice(&ciphertext);
            kem::decapsulate(set, &seed, &ciphertext).is_some()
        }
    };
    std::hint::black_box(polys);
    !done as i32
}

macro_rules! ops {
    ($($set:literal $inputs:literal $out:expr, $run:ident: $($name:literal $len:literal)*;)*) => {
        &[$($(Op::new($set, $name, $inputs, $out, $run).len($len).varies()),*),*]
    };
}

static LIB: Lib = Lib::new(
    c"wide",
    ops! {
        c"clmul" c"A:1888,B:1888" 1888, lists: c"times_into" 0 c"times_each" 1 c"square_into" 2 c"scale_add" 3 c"mix" 4 c"dot" 5
            c"inner" 6 c"planted" 7;
        c"engine" c"Seeds:352" 704, stream_keys: c"keys" 0;
        c"engine" c"Seed:32" 1, sources: c"sources_aes" 0 c"sources_keccak" 1 c"sources_whitened" 2;
        c"engine" c"Seed:32" 1, batch: c"products_aes" 0 c"products_keccak" 8 c"products_whitened" 16 c"adder" 1 c"exact" 2
            c"primes" 3 c"short" 4;
        c"engine" c"Seed:32" 1, set_up: c"set_up" 0;
        c"engine" c"Seed:32" 1, attempt: c"attempt" 0;
        c"shared" c"Seed:32" 1, shared: c"mldsa" 0 c"gauss" 1 c"gauss_planes" 2 c"kem" 3;
        c"graupel" c"Key:3840,Error:3840,Lock:240" 4, graupel: c"lock_row" 0 c"lock_row_times_key" 1 c"lock_row_linear" 2
            c"key_fits" 3 c"nonce_shares" 4 c"ring" 5;
    },
);

#[unsafe(no_mangle)]
pub extern "C" fn ct_open(_: *const u8) -> &'static Lib {
    let public =
        (0..2 * 2 * LIMBS * 4 * DEGREE).map(|k| (k as u32).wrapping_mul(2_654_435_761) >> 9).collect();
    RINGS.get_or_init(|| (opening::Ring::new(), NonceReader::new(), public));
    graupel_fhe::kernel_name();
    &LIB
}

//! The FrodoKEM cases of the harness: `frodo` or `efrodo`, then `640`, `976` or `1344`, then `aes-`
//! or `shake-`, then the operation.
//!
//! Under valgrind every input is marked secret: the random bytes, the private key or its seed form,
//! the public key and the ciphertext.

use std::fmt::Debug;
use std::hint::black_box;
use std::io::Write;

use fastfrodo::frodo::{self, ephemeral};

use super::{declassify, mark_public, mark_secret, pseudorandom, recorded, secrets};

const SEED_A_LEN: usize = 16;
const SEED_FORM_MAX: usize = 144;
const PRIVATE_MAX: usize = 43_088;
const PUBLIC_MAX: usize = 21_520;
const CIPHERTEXT_MAX: usize = 21_696;
const SHARED_MAX: usize = 32;
/// How many kinds of ciphertext `spoil` makes.
const KINDS: usize = 12;

unsafe extern "C" {
    safe fn mallopt(parameter: i32, value: i32) -> i32;
}
const M_TRIM_THRESHOLD: i32 = -1;
const M_TOP_PAD: i32 = -2;
const M_MMAP_MAX: i32 = -4;

struct Run {
    /// The index into the lists of algorithms.
    set: usize,
    /// Bytes of the shared secret, of `seedSE`, of `c1` and of `c2`.
    sec: usize,
    se: usize,
    c1: usize,
    c2: usize,
    /// The number of the run, and whether it is the only one, as under valgrind.
    i: usize,
    once: bool,
}

impl Run {
    /// The key schedule of `seedA` reads a table, so at these sets the runs of a trace share
    /// `seedA` wherever that schedule is computed.
    fn aes(&self) -> bool {
        self.set % 2 == 0
    }

    /// Loads the random bytes of the next key generation: `s || seedSE || z`.
    fn draw_key(&self, same_seed_a: bool) {
        let s = secrets();
        s.drawn = 0;
        pseudorandom(1000 + self.i as u64, &mut s.entropy);
        if same_seed_a && self.aes() {
            pseudorandom(0, &mut s.entropy[self.sec + self.se..][..SEED_A_LEN]);
        }
    }

    /// Loads the random bytes of the next encapsulation.
    fn draw_coins(&self) {
        let s = secrets();
        s.drawn = 0;
        pseudorandom(2000 + self.i as u64, &mut s.entropy);
    }

    /// Any bytes of the right length are a public key.
    fn public_key<'a>(&self, buffer: &'a mut [u8; PUBLIC_MAX]) -> &'a [u8] {
        let key = &mut buffer[..SEED_A_LEN + self.c1];
        match self.i {
            2 => key.fill(0),
            3 => key.fill(0xff),
            i => pseudorandom(i as u64, key),
        }
        if self.aes() {
            pseudorandom(0, &mut key[..SEED_A_LEN]);
        }
        mark_secret(key);
        key
    }

    /// A copy of the private key `key`, damaged as `operation` says.
    fn private_key<'a>(&self, key: &[u8], operation: &str, buffer: &'a mut [u8; PRIVATE_MAX]) -> &'a [u8] {
        let copy = &mut buffer[..key.len()];
        copy.copy_from_slice(key);
        let (from, to) = (self.sec + SEED_A_LEN + self.c1, key.len() - self.sec);
        if operation == "import-refuse-hash" {
            // A byte of `seedA`, the last of `b`, or the first or the last byte of `pkh`.
            copy[[self.sec, from - 1, to, key.len() - 1][self.i % 4]] ^= 1 << (self.i % 8);
        }
        if operation == "import-refuse-range" {
            let at = [from, to - 2, from + 2 * (997 * self.i % ((to - from) / 2))][self.i % 3];
            let d = [12, 10, 6][self.set / 2];
            let entry: i16 = [d + 1, -d - 1, i16::MAX, i16::MIN, 256][self.i % 5];
            copy[at..at + 2].copy_from_slice(&entry.to_le_bytes());
        }
        mark_secret(copy);
        copy
    }

    /// The kinds of ciphertext of this run. A trace compares each run with run 1, which has the
    /// valid ciphertext.
    fn kinds(&self) -> std::ops::Range<usize> {
        let kind = (self.i + KINDS - 1) % KINDS;
        if self.once { 0..2 } else { kind..kind + 1 }
    }

    /// A valid ciphertext, changed. The last byte is the salt's where there is one.
    fn spoil<'a>(&self, valid: &[u8], kind: usize, buffer: &'a mut [u8; CIPHERTEXT_MAX]) -> &'a [u8] {
        let c = &mut buffer[..valid.len()];
        c.copy_from_slice(valid);
        let (c2, salt, last) = (self.c1, self.c1 + self.c2, c.len() - 1);
        match kind {
            0 => {}
            1 => c[salt - 1] ^= 1, // too small to change the message
            2 => c[0] ^= 0x80,
            3 => c.fill(0),
            4 => c[last] ^= 1,
            5 => c.fill(0xff),
            6 => c[c2] ^= 0x80, // changes one symbol of the message
            7 => pseudorandom(7, c),
            8 => c[c2 - 1] ^= 1,
            9 => c[salt.min(last)] ^= 0x80,
            10 => c[c2 / 2] ^= 0x10,
            _ => c[c2..salt].fill(0),
        }
        mark_secret(c);
        c
    }
}

/// The stubs that valgrind, which lacks the SHA-3 instructions, runs for `frodo_squeeze2` and
/// `frodo_squeeze3`.
#[cfg(target_arch = "aarch64")]
unsafe extern "C" fn squeeze<const ROWS: usize>(out: *mut u8, stride: usize, states: *const u64, blocks: usize, rc: *const u64) {
    unsafe extern "C" {
        fn fastfrodo_sha3_keccak_f1600_x1_scalar(state: *mut u64, rc: *const u64);
    }
    for row in 0..ROWS {
        // SAFETY: the library passes as many states, and rows that hold the blocks, and the
        // round constants.
        unsafe {
            let mut state = states.add(25 * row).cast::<[u64; 25]>().read();
            for block in 0..blocks {
                fastfrodo_sha3_keccak_f1600_x1_scalar(state.as_mut_ptr(), rc);
                out.add(row * stride + 168 * block).copy_from(state.as_ptr().cast(), 168);
            }
        }
    }
}

// The names that expected.toml gives, each with a first instruction that a planted leak can move.
#[cfg(target_arch = "aarch64")]
std::arch::global_asm!(
    ".globl fastfrodo_squeeze2_stub",
    ".type fastfrodo_squeeze2_stub, %function",
    "fastfrodo_squeeze2_stub:",
    "nop",
    "b {}",
    ".size fastfrodo_squeeze2_stub, 8",
    ".globl fastfrodo_squeeze3_stub",
    ".type fastfrodo_squeeze3_stub, %function",
    "fastfrodo_squeeze3_stub:",
    "nop",
    "b {}",
    ".size fastfrodo_squeeze3_stub, 8",
    sym squeeze::<2>,
    sym squeeze::<3>,
);

#[cfg(target_arch = "aarch64")]
unsafe extern "C" {
    fn fastfrodo_squeeze2_stub();
    fn fastfrodo_squeeze3_stub();
}

/// Stubs for the AVX-512 routines that have no AVX2 variant with the same arguments.
#[cfg(target_arch = "x86_64")]
mod stubs {
    unsafe extern "C" {
        fn fastfrodo_sha3_keccak_f1600_x1_scalar(state: *mut u64, rc: *const u64);
        fn fastfrodo_frodo_rows_sa_avx2(out: *mut u8, s: *const u8, rows: *const u8, n: usize, stride: usize);
        fn fastfrodo_frodo_shake_rows4_avx2(
            out: *mut u8,
            seed: *const u8,
            rc: *const u64,
            first: usize,
            blocks: usize,
            stride: usize,
        );
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn fastfrodo_rows_sa_stub(out: *mut u8, s: *const u8, rows: *const u8, n: usize, stride: usize) {
        // SAFETY: the library passes eight rows and eight columns.
        unsafe {
            fastfrodo_frodo_rows_sa_avx2(out, s, rows, n, stride);
            fastfrodo_frodo_rows_sa_avx2(out, s.add(8), rows.add(4 * stride), n, stride);
        }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn fastfrodo_shake_rows8_stub(
        out: *mut u8,
        seed: *const u8,
        rc: *const u64,
        first: usize,
        blocks: usize,
        stride: usize,
    ) {
        // SAFETY: the library passes eight rows.
        unsafe {
            fastfrodo_frodo_shake_rows4_avx2(out, seed, rc, first, blocks, stride);
            fastfrodo_frodo_shake_rows4_avx2(out.add(4 * stride), seed, rc, first + 4, blocks, stride);
        }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn fastfrodo_sponge2_stub(
        states: *mut u64,
        table: *const u64,
        input: *const u64,
        out: *mut u64,
        blocks: usize,
        rates: usize,
    ) {
        let (lanes_in, lanes_out) = (rates % 256 / 8, (rates >> 16) / 8);
        let mut rc = [0; 24];
        // SAFETY: the library passes two states, the table, whose round constants begin at word
        // 40, and the blocks.
        unsafe {
            for (round, word) in rc.iter_mut().enumerate() {
                *word = *table.add(40 + 4 * round);
            }
            for block in 0..blocks {
                for lane in 0..lanes_in {
                    *states.add(lane) ^= input.add(block * lanes_in + lane).read_unaligned();
                }
                fastfrodo_sha3_keccak_f1600_x1_scalar(states, rc.as_ptr());
                fastfrodo_sha3_keccak_f1600_x1_scalar(states.add(25), rc.as_ptr());
                for lane in 0..lanes_out {
                    out.add(block * lanes_out + lane).write_unaligned(*states.add(25 + lane));
                }
            }
        }
    }
}

fn debug(value: &impl Debug) {
    write!(black_box(&mut [0; 64][..]), "{value:?}").unwrap();
}

fn all_secret(bytes: &[u8]) {
    declassify(bytes, bytes.len());
}

fn salted(run: &Run, operation: &str) {
    use frodo::{DecapsulationKey, EncapsulationKey};
    let alg = [
        &frodo::FRODO_640_AES,
        &frodo::FRODO_640_SHAKE,
        &frodo::FRODO_976_AES,
        &frodo::FRODO_976_SHAKE,
        &frodo::FRODO_1344_AES,
        &frodo::FRODO_1344_SHAKE,
    ][run.set];
    let generate = || DecapsulationKey::generate(alg).unwrap();
    let mut shared = [0; SHARED_MAX];
    let shared = &mut shared[..run.sec];
    match operation {
        "generate" => {
            run.draw_key(true);
            let k = recorded(generate);
            all_secret(k.expose_bytes());
            all_secret(k.expose_seed().unwrap());
            all_secret(k.encapsulation_key().bytes());
        }
        "import" | "import-refuse-range" | "import-refuse-hash" => {
            run.draw_key(operation == "import");
            let mut buffer = [0; PRIVATE_MAX];
            let bytes = run.private_key(generate().expose_bytes(), operation, &mut buffer);
            let k = recorded(|| DecapsulationKey::from_bytes(alg, bytes).inspect(|k| assert!(k.expose_seed().is_none())));
            mark_public(bytes);
            assert_eq!(k.is_ok(), operation == "import");
            if let Ok(k) = k {
                all_secret(k.expose_bytes());
                assert_eq!(k.expose_bytes(), bytes);
            }
        }
        "seed" | "seed-refuse" => {
            run.draw_key(true);
            let mut stored = [0; SEED_FORM_MAX];
            let stored = &mut stored[..alg.seed_form_len()];
            stored.copy_from_slice(generate().expose_seed().unwrap());
            if operation == "seed-refuse" {
                // A byte of `seedSE`, or the first or the last byte of `pkh`.
                stored[[run.sec, stored.len() - run.sec, stored.len() - 1][run.i % 3]] ^= 1 << (run.i % 8);
            }
            mark_secret(stored);
            let k = recorded(|| DecapsulationKey::from_seed(alg, stored));
            mark_public(stored);
            assert_eq!(k.is_ok(), operation == "seed");
            if let Ok(k) = k {
                all_secret(k.expose_seed().unwrap());
                assert_eq!(k.expose_seed().unwrap(), stored);
            }
        }
        "import-public" => {
            let mut buffer = [0; PUBLIC_MAX];
            let bytes = run.public_key(&mut buffer);
            let k = recorded(|| EncapsulationKey::from_bytes(alg, bytes).unwrap());
            all_secret(k.bytes());
        }
        "export-drop" => {
            run.draw_key(false);
            let k = generate();
            let (mut bytes, mut stored) = ([0; PRIVATE_MAX], [0; SEED_FORM_MAX]);
            let bytes = &mut bytes[..alg.decapsulation_key_len()];
            let stored = &mut stored[..alg.seed_form_len()];
            let p = recorded(|| {
                bytes.copy_from_slice(k.expose_bytes());
                stored.copy_from_slice(k.expose_seed().unwrap());
                debug(&k);
                let p = k.encapsulation_key();
                drop(k);
                debug(&p);
                p.clone()
            });
            all_secret(bytes);
            all_secret(stored);
            all_secret(p.bytes());
        }
        "refuse-length" => {
            run.draw_key(false);
            let k = generate();
            let refused = recorded(|| {
                let stored = k.expose_seed().unwrap();
                k.decapsulate(&[0; 100]).is_err()
                    && k.decapsulate_with(&[], |_| ()).is_err()
                    && DecapsulationKey::from_bytes(alg, &k.expose_bytes()[1..]).is_err()
                    && DecapsulationKey::from_seed(alg, &stored[1..]).is_err()
                    && EncapsulationKey::from_bytes(alg, stored).is_err()
            });
            assert!(refused);
        }
        "encapsulate" | "encapsulate-with" => {
            run.draw_key(false);
            let k = generate();
            let public = k.encapsulation_key();
            run.draw_coins();
            let c = if operation == "encapsulate" {
                recorded(|| {
                    let (c, z) = public.encapsulate().unwrap();
                    shared.copy_from_slice(z.expose());
                    debug(&z);
                    debug(&c);
                    c
                })
            } else {
                recorded(|| told(public.encapsulate_with(|z| shared.copy_from_slice(z)))).0
            };
            all_secret(shared);
            all_secret(c.as_ref());
            if run.once {
                let again = k.decapsulate(c.as_ref()).unwrap();
                mark_public(again.expose());
                assert_eq!(again.expose(), shared);
            }
        }
        "decapsulate" | "decapsulate-with" => {
            run.draw_key(false);
            let mut k = generate();
            // The second case has a key that was read from its bytes.
            if operation == "decapsulate-with" {
                k = DecapsulationKey::from_bytes(alg, k.expose_bytes()).unwrap();
            }
            run.draw_coins();
            let (valid, sent) = k.encapsulation_key().encapsulate().unwrap();
            mark_public(sent.expose());
            let mut buffer = [0; CIPHERTEXT_MAX];
            for kind in run.kinds() {
                let c = run.spoil(valid.as_ref(), kind, &mut buffer);
                if operation == "decapsulate" {
                    recorded(|| shared.copy_from_slice(k.decapsulate(c).unwrap().expose()));
                } else {
                    recorded(|| k.decapsulate_with(c, |z| shared.copy_from_slice(z)).unwrap());
                }
                all_secret(shared);
                assert_eq!(shared == sent.expose(), kind == 0);
            }
        }
        _ => super::usage(),
    }
}

fn ephemeral(run: &Run, operation: &str) {
    use ephemeral::{DecapsulationKey, EncapsulationKey};
    let alg = [
        &ephemeral::EFRODO_640_AES,
        &ephemeral::EFRODO_640_SHAKE,
        &ephemeral::EFRODO_976_AES,
        &ephemeral::EFRODO_976_SHAKE,
        &ephemeral::EFRODO_1344_AES,
        &ephemeral::EFRODO_1344_SHAKE,
    ][run.set];
    let generate = |same_seed_a| {
        run.draw_key(same_seed_a);
        DecapsulationKey::generate(alg).unwrap()
    };
    let public = |k: &DecapsulationKey| EncapsulationKey::from_bytes(alg, k.encapsulation_key_bytes()).unwrap();
    let mut shared = [0; SHARED_MAX];
    let shared = &mut shared[..run.sec];
    match operation {
        "generate" => {
            run.draw_key(true);
            let k = recorded(|| DecapsulationKey::generate(alg).unwrap());
            all_secret(k.encapsulation_key_bytes());
            all_secret(k.expose_bytes());
        }
        "import" | "import-refuse-range" | "import-refuse-hash" => {
            let (k, mut buffer) = (generate(operation == "import"), [0; PRIVATE_MAX]);
            let bytes = run.private_key(k.expose_bytes(), operation, &mut buffer);
            let k = recorded(|| DecapsulationKey::from_bytes(alg, bytes));
            mark_public(bytes);
            assert_eq!(k.is_ok(), operation == "import");
            if let Ok(k) = k {
                all_secret(k.expose_bytes());
                assert_eq!(k.expose_bytes(), bytes);
            }
        }
        "import-public" => {
            let mut buffer = [0; PUBLIC_MAX];
            let bytes = run.public_key(&mut buffer);
            recorded(|| debug(&EncapsulationKey::from_bytes(alg, bytes).unwrap()));
        }
        "refuse-length" => {
            let (a, b, c) = (generate(false), generate(false), generate(false));
            let refused = recorded(|| {
                debug(&c);
                let short = DecapsulationKey::from_bytes(alg, &c.expose_bytes()[1..]).is_err();
                drop(c);
                short
                    && a.decapsulate(&[0; 100]).is_err()
                    && b.decapsulate_with(&[], |_| ()).is_err()
                    && EncapsulationKey::from_bytes(alg, &[0; 100]).is_err()
            });
            assert!(refused);
        }
        "encapsulate" | "encapsulate-with" => {
            let k = generate(false);
            let public = public(&k);
            run.draw_coins();
            let c = if operation == "encapsulate" {
                recorded(|| {
                    let (c, z) = public.encapsulate().unwrap();
                    shared.copy_from_slice(z.expose());
                    c
                })
            } else {
                recorded(|| told(public.encapsulate_with(|z| shared.copy_from_slice(z)))).0
            };
            all_secret(shared);
            all_secret(c.as_ref());
            if run.once {
                let again = k.decapsulate(c.as_ref()).unwrap();
                mark_public(again.expose());
                assert_eq!(again.expose(), shared);
            }
        }
        "decapsulate" | "decapsulate-with" => {
            for kind in run.kinds() {
                let mut k = generate(false);
                if operation == "decapsulate-with" {
                    k = DecapsulationKey::from_bytes(alg, k.expose_bytes()).unwrap();
                }
                run.draw_coins();
                let (valid, sent) = public(&k).encapsulate().unwrap();
                mark_public(sent.expose());
                let mut buffer = [0; CIPHERTEXT_MAX];
                let c = run.spoil(valid.as_ref(), kind, &mut buffer);
                if operation == "decapsulate" {
                    recorded(|| shared.copy_from_slice(k.decapsulate(c).unwrap().expose()));
                } else {
                    recorded(|| k.decapsulate_with(c, |z| shared.copy_from_slice(z)).unwrap());
                }
                all_secret(shared);
                assert_eq!(shared == sent.expose(), kind == 0);
            }
        }
        _ => super::usage(),
    }
}

/// Runs `case` on the secrets of run `i`. Under valgrind there is one run.
pub fn run(case: &str, i: usize, once: bool) {
    let (name, operation) = case.split_once('-').unwrap_or_else(|| super::usage());
    let names = ["640aes", "640shake", "976aes", "976shake", "1344aes", "1344shake"];
    let (kind, rest) = name.split_once("frodo").unwrap_or_else(|| super::usage());
    let set = names.iter().position(|&n| n == rest).unwrap_or_else(|| super::usage());
    let (sec, c1, c2) = [(16, 9600, 120), (24, 15_616, 128), (32, 21_504, 128)][set / 2];
    #[cfg(target_arch = "aarch64")]
    black_box([fastfrodo_squeeze2_stub as *const (), fastfrodo_squeeze3_stub as *const ()]);
    #[cfg(target_arch = "x86_64")]
    black_box([
        stubs::fastfrodo_rows_sa_stub as *const (),
        stubs::fastfrodo_shake_rows8_stub as *const (),
        stubs::fastfrodo_sponge2_stub as *const (),
    ]);
    // The heap keeps its size from the first run on, so that later runs take one path in malloc.
    mallopt(M_TRIM_THRESHOLD, 1 << 30);
    mallopt(M_TOP_PAD, 1 << 24);
    mallopt(M_MMAP_MAX, 0);
    match kind {
        "" => salted(&Run { set, sec, se: 2 * sec, c1, c2, i, once }, operation),
        "e" => ephemeral(&Run { set, sec, se: sec, c1, c2, i, once }, operation),
        _ => super::usage(),
    }
}

/// The value of a result. A build may test here once more whether the draw was accepted, which the
/// caller is told.
fn told<T, E>(result: Result<T, E>) -> T {
    let accepted = [result.is_ok() as u8];
    mark_public(&accepted);
    assert!(core::hint::black_box(&accepted)[0] == 1);
    // SAFETY: the result is `Ok`.
    unsafe { result.unwrap_unchecked() }
}

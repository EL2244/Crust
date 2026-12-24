//! FrodoKEM, the key-encapsulation mechanism over unstructured lattices, as
//! draft-longa-cfrg-frodokem-03 defines it. The six standard parameter sets are here and the six
//! eFrodoKEM sets are in [`ephemeral`].
//!
//! ```
//! use fastfrodo::frodo::{DecapsulationKey, EncapsulationKey, FRODO_976_AES};
//!
//! // Recipient: generate a key and publish the encapsulation key.
//! let dk = DecapsulationKey::generate(&FRODO_976_AES)?;
//! let ek_bytes = dk.encapsulation_key().bytes().to_vec();
//!
//! // Sender: encapsulate, and feed the shared secret to a KDF (a stub here).
//! let kdf = |secret: &[u8]| secret.iter().fold(0u8, |a, b| a ^ b);
//! let ek = EncapsulationKey::from_bytes(&FRODO_976_AES, &ek_bytes)?;
//! let (ciphertext, key_a) = ek.encapsulate_with(kdf)?;
//!
//! // Recipient: decapsulate.
//! let key_b = dk.decapsulate_with(ciphertext.as_ref(), kdf)?;
//! assert_eq!(key_a, key_b);
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```
//!
//! # Using it
//!
//! - The draft recommends the 976 and 1344 sets, allows 640 for short-term security, and recommends
//!   combining FrodoKEM with a classical scheme.
//! - A decapsulation key is read and written in the draft's encoding. Loading checks the length,
//!   the range of the secret matrix and `pkh`, the hash of the public key. It does not check that
//!   the secret matrix belongs to the public key. Whoever can change stored bytes can learn that
//!   matrix from which loads and ciphertexts are then accepted, so store the key with
//!   authentication.
//! - A generated key also has a seed form, its seeds `s || seedSE || z` followed by `pkh`.
//!   Loading it repeats key generation and refuses seeds that give another hash. In neither form
//!   can a changed `s` be detected.
//! - A ciphertext of the right length always gives a secret; one not made for the key gives an
//!   unrelated secret and no error. [`EncapsulationKey::from_bytes`] checks the length only,
//!   and under a degenerate key anyone can compute the secret.
//! - The shared secret names no party. Derive keys from it with a KDF that also takes the
//!   identities, the encapsulation key and the transcript.
//! - An operation needs about 13 KiB of stack (130 KiB with debug assertions) and up to 240 KiB
//!   of heap.
//!
//! # What is proved
//!
//! Verus proves that key generation from a seed, encapsulation and decapsulation compute the
//! functions of a transcription of the draft, at all twelve sets, over contracts that Lean
//! proves of the bytes of the assembly routines. It also proves when a load of a
//! key fails, and that under the key pair of a seed decapsulation returns the encapsulated secret
//! whenever the noise is within the decoding margin. The note's `SOUNDNESS.md` lists what is taken
//! on trust.
//!
//! # Side channels
//!
//! The sampler and every product with a secret matrix are assembly routines whose branches and
//! addresses are proved not to depend on secret data. That the Rust between them is free of secret
//! branches rests on the compiler and is not proved. Three declassified values, derived from
//! secrets, steer branches or addresses: the seed of `A`, the outcome of each check at the load
//! of a decapsulation key, and whether a read of the random source is zero or has 16 aligned zero
//! bytes. That an instruction takes the same time on any operands is assumed of the processor.
//! Key generation, encapsulation and decapsulation hold MXCSR at the value that Intel asks for
//! around vector multiplication, and an operation on secrets sets Arm's `DIT` where it exists.
//! Buffers that held secrets are wiped, and in an optimized build so are the registers and 12 KiB
//! of stack. What a caller's closure returns, and its frames below that depth, are the caller's to
//! wipe. Faults, power, emanation and, but for loads on Zen 3 and 4, speculation are out of scope.

// Bytes and words are cut out of wider values throughout, and the proofs bound each one.
#![allow(clippy::cast_possible_truncation)]

mod buf;
mod codec;
#[cfg(verus_keep_ghost)]
pub mod draws;
pub mod ephemeral;
mod hash;
#[cfg(all(kani, target_arch = "x86_64"))]
mod kani_proofs;
mod kem;
mod kernel;
#[cfg(verus_keep_ghost)]
pub(crate) mod math;
pub(crate) mod params;
#[cfg(any(test, verus_keep_ghost))]
mod portable;
mod product;
#[cfg(test)]
mod residue_tests;
mod rows;
mod schedule;
#[cfg(verus_keep_ghost)]
pub(crate) mod spec;
mod tail;
#[cfg(test)]
mod tests;
mod tiles;

use crate::ct;
use crate::kernels::scrub::PendingScrub;
use crate::error::BadKeyError;
use crate::error::OpaqueError;
use crate::secret::Operation;
use crate::secret::SecretBytes;
use crate::secret::Zeroize;
use alloc::boxed::Box;
use alloc::vec::Vec;
use buf::Heap;
use core::fmt;
#[cfg(verus_keep_ghost)]
use draws::Draws;
use params::Level;
use params::ParamSet;
use params::Prg;
use params::SEED_MAX;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// How far below an entry point's frame the stack is cleared when its work is done. A test holds
/// the reach of `kem`'s functions to it, and to three quarters of it without debug assertions.
/// Builds with debug assertions are as a rule unoptimized, and have far larger frames.
#[cfg_attr(verus_keep_ghost, verus_spec)]
const SECRET_OP_SCRUB_DEPTH: usize = if cfg!(debug_assertions) { 128 * 1024 } else { 12 * 1024 };

/// Bytes of a draw, one read of the random source. An operation uses the first of them.
#[cfg_attr(verus_keep_ghost, verus_spec)]
const DRAW_LEN: usize = SEED_MAX;

/// Fills `out` from the random source, and refuses a draw with 16 aligned zero bytes.
/// `rng::fill` writes zeros first, so this catches a source that stops 16 or more bytes early.
// Trusted by the Verus proofs: `crate::rng` is outside them. A Kani harness checks the body
// under an installed source.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with Tracked(log): Tracked<&mut Draws>
    ensures
        final(log)@ == old(log)@.push(final(log)@.last()),
        final(log)@.last().bytes == final(out)@,
        r is Ok == final(log)@.last().accepted(),
))]
#[inline(never)]
fn draw(out: &mut [u8; DRAW_LEN]) -> Result<(), OpaqueError> {
    crate::rng::fill(out)?;
    let _op = Operation::begin_dit();
    let mut unwritten = ct::Choice::from_bool(false);
    for part in out.as_chunks::<16>().0 {
        unwritten |= ct::bytes_eq(part, &[0; 16]);
    }
    if unwritten.declassify() {
        Err(OpaqueError)
    } else {
        Ok(())
    }
}

/// A FrodoKEM parameter set, such as [`FRODO_976_AES`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct Algorithm {
    level: Level,
    prg: Prg,
    name: &'static str,
}

#[cfg(verus_keep_ghost)]
verus! {

/// A call of `fill` succeeded and left `bytes`.
#[verifier::prophetic]
spec fn filled<F: FnOnce(&mut [u8; DRAW_LEN]) -> Result<(), OpaqueError>>(fill: F, bytes: Seq<u8>) -> bool {
    exists|b: &mut [u8; DRAW_LEN], r: Result<(), OpaqueError>| #[trigger] call_ensures(fill, (b,), r) && r is Ok && final(b)@ == bytes
}

/// A call of `fill` failed.
#[verifier::prophetic]
spec fn failed<F: FnOnce(&mut [u8; DRAW_LEN]) -> Result<(), OpaqueError>>(fill: F) -> bool {
    exists|b: &mut [u8; DRAW_LEN], r: Result<(), OpaqueError>| #[trigger] call_ensures(fill, (b,), r) && r is Err
}

/// The seed form of the key of `seed`: the seed, then the hash of its public key.
pub(crate) open spec fn seed_form(p: spec::Params, seed: Seq<u8>) -> Seq<u8> {
    seed + spec::shake(p, spec::kem::keygen(p, seed).0, p.len_sec)
}

/// `bytes` is the seed form of a key.
pub(crate) open spec fn is_seed_form(p: spec::Params, bytes: Seq<u8>) -> bool {
    bytes.len() == spec::kem::seed_len(p) + p.len_sec / 8 && bytes == seed_form(p, bytes.take(spec::kem::seed_len(p) as int))
}

/// `bytes` has the length of `sk`, the entries of its `S^T` are in the support of the error
/// distribution, and its `pkh` is the hash of its `pk`.
pub(crate) open spec fn is_loadable(p: spec::Params, bytes: Seq<u8>) -> bool {
    let (_, pk, st, pkh) = spec::kem::sk_parts(p, bytes);
    &&& bytes.len() == spec::kem::sk_len(p)
    &&& spec::sample::in_support(p, spec::kem::st_from_bytes(p, st))
    &&& pkh == spec::shake(p, pk, p.len_sec)
}

/// The `u` and `salt` that `coins` begins with, in the order of the authors' reference code.
pub(crate) open spec fn split_coins(set: ParamSet, coins: Seq<u8>) -> (Seq<u8>, Seq<u8>) {
    let p = spec::params(set);
    let (u, rest) = spec::kem::cut(coins, p.len_sec / 8);
    (u, rest.take((p.len_salt / 8) as int))
}

/// Encapsulation with `coins`.
pub(crate) open spec fn encaps_with_coins(set: ParamSet, pk: Seq<u8>, coins: Seq<u8>) -> (Seq<u8>, Seq<u8>) {
    spec::kem::encaps(spec::params(set), pk, split_coins(set, coins).0, split_coins(set, coins).1)
}

/// The hypothesis of `math::correct::lemma_correct_for_seed` for `coins`.
pub(crate) open spec fn noise_in_margin_with_coins(set: ParamSet, seed: Seq<u8>, coins: Seq<u8>) -> bool {
    math::correct::noise_in_margin(spec::params(set), seed, split_coins(set, coins).0, split_coins(set, coins).1)
}

/// `math::correct::lemma_accepts_only_encapsulations`, with `u` and `salt` returned as coins.
pub(crate) proof fn lemma_accepts_with_coins(set: ParamSet, sk: Seq<u8>, c: Seq<u8>) -> (coins: Seq<u8>)
    requires
        is_loadable(spec::params(set), sk),
        c.len() == spec::kem::ct_len(spec::params(set)),
    ensures
        coins.len() == 112,
        ({
            let p = spec::params(set);
            ||| encaps_with_coins(set, spec::kem::sk_parts(p, sk).1, coins) == (c, spec::kem::decaps(p, c, sk))
            ||| spec::kem::decaps(p, c, sk) == spec::shake(p, c + sk.take((p.len_sec / 8) as int), p.len_sec)
        }),
{
    let p = spec::params(set);
    let pk = spec::kem::sk_parts(p, sk).1;
    let salt = c.skip((spec::kem::packed_len(p) + spec::kem::c2_len(p)) as int);
    math::correct::lemma_accepts_only_encapsulations(set, sk, c);
    let gives = |u: Seq<u8>| u.len() == p.len_sec / 8 && spec::kem::encaps(p, pk, u, salt) == (c, spec::kem::decaps(p, c, sk));
    if exists|u: Seq<u8>| #[trigger] gives(u) {
        let u = choose|u: Seq<u8>| #[trigger] gives(u);
        let coins = u + salt + Seq::new((112 - u.len() - salt.len()) as nat, |_i: int| 0u8);
        assert(split_coins(set, coins).0 =~= u && split_coins(set, coins).1 =~= salt);
        coins
    } else {
        assert forall|u: Seq<u8>| u.len() == p.len_sec / 8 implies #[trigger] spec::kem::encaps(p, pk, u, salt) != (c, spec::kem::decaps(p, c, sk)) by {
            assert(!gives(u));
        }
        Seq::new(112, |_i: int| 0u8)
    }
}

// The draft at this parameter set, under names that a contract in another crate can use.
impl Algorithm {
    /// `n`: 640, 976 or 1344.
    pub closed spec fn spec_n(&self) -> nat {
        spec::params(self.spec_set()).n
    }

    /// Whether AES-128 expands the matrix; otherwise SHAKE128 does.
    pub closed spec fn spec_uses_aes(&self) -> bool {
        self.prg == Prg::Aes
    }

    /// The parameter set.
    closed spec fn spec_set(&self) -> ParamSet {
        ParamSet { level: self.level, prg: self.prg, ephemeral: false }
    }

    /// Bytes of `s || seedSE || z`.
    pub closed spec fn spec_seed_len(&self) -> nat {
        spec::kem::seed_len(spec::params(self.spec_set()))
    }

    /// Bytes of `pk`.
    pub closed spec fn spec_ek_len(&self) -> nat {
        spec::kem::pk_len(spec::params(self.spec_set()))
    }

    /// Bytes of `sk`.
    pub closed spec fn spec_dk_len(&self) -> nat {
        spec::kem::sk_len(spec::params(self.spec_set()))
    }

    /// Bytes of `c`.
    pub closed spec fn spec_ct_len(&self) -> nat {
        spec::kem::ct_len(spec::params(self.spec_set()))
    }

    /// Bytes of `ss`.
    pub closed spec fn spec_ss_len(&self) -> nat {
        spec::params(self.spec_set()).len_sec / 8
    }

    /// `KeyGenInternal` on `s || seedSE || z`: `(pk, sk)`.
    pub closed spec fn spec_keygen(&self, seed: Seq<u8>) -> (Seq<u8>, Seq<u8>) {
        spec::kem::keygen(spec::params(self.spec_set()), seed)
    }

    /// The seed form of the key of `seed`: the seed, then `pkh`.
    pub closed spec fn spec_seed_form(&self, seed: Seq<u8>) -> Seq<u8> {
        seed_form(spec::params(self.spec_set()), seed)
    }

    /// `bytes` has the length of a seed form and is the seed form of the seed it begins with.
    pub open spec fn spec_is_seed_form(&self, bytes: Seq<u8>) -> bool {
        bytes.len() == self.spec_seed_len() + self.spec_ss_len() && bytes == self.spec_seed_form(bytes.take(self.spec_seed_len() as int))
    }

    /// Encapsulation for the `u || salt` that `coins` begins with: `(c, ss)`.
    pub closed spec fn spec_encaps(&self, pk: Seq<u8>, coins: Seq<u8>) -> (Seq<u8>, Seq<u8>) {
        encaps_with_coins(self.spec_set(), pk, coins)
    }

    /// `bytes` has the length of `sk`, every entry of its `S^T` is from `-d` to `d`, and its `pkh` is
    /// the hash of its `pk`.
    pub closed spec fn spec_is_loadable(&self, bytes: Seq<u8>) -> bool {
        is_loadable(spec::params(self.spec_set()), bytes)
    }

    /// The `pk = seedA || b` in `sk`.
    pub closed spec fn spec_public_part(&self, sk: Seq<u8>) -> Seq<u8> {
        spec::kem::sk_parts(spec::params(self.spec_set()), sk).1
    }

    /// Decapsulation of `c` under `sk`.
    pub closed spec fn spec_decaps(&self, c: Seq<u8>, sk: Seq<u8>) -> Seq<u8> {
        spec::kem::decaps(spec::params(self.spec_set()), c, sk)
    }

    /// Every entry of `S'E + E" - E'S` is at least `-q / 2^(B+1)` and less than `q / 2^(B+1)`, for
    /// the key of `seed` and the encapsulation with `coins`.
    pub closed spec fn spec_noise_in_margin(&self, seed: Seq<u8>, coins: Seq<u8>) -> bool {
        noise_in_margin_with_coins(self.spec_set(), seed, coins)
    }

    /// The lengths of Table 6 of the draft, and of the seeds.
    pub proof fn lemma_lengths(&self)
        ensures
            self.spec_n() == 640 || self.spec_n() == 976 || self.spec_n() == 1344,
            self.spec_n() == 640 ==> self.spec_ek_len() == 9616 && self.spec_ss_len() == 16,
            self.spec_n() == 976 ==> self.spec_ek_len() == 15632 && self.spec_ss_len() == 24,
            self.spec_n() == 1344 ==> self.spec_ek_len() == 21520 && self.spec_ss_len() == 32,
            self.spec_n() == 640 ==> self.spec_dk_len() == 19888,
            self.spec_n() == 976 ==> self.spec_dk_len() == 31296,
            self.spec_n() == 1344 ==> self.spec_dk_len() == 43088,
            forall|bytes: Seq<u8>| #[trigger] self.spec_is_loadable(bytes) ==> bytes.len() == self.spec_dk_len(),
            self.spec_n() == 640 ==> self.spec_ct_len() == 9752,
            self.spec_n() == 976 ==> self.spec_ct_len() == 15792,
            self.spec_n() == 1344 ==> self.spec_ct_len() == 21696,
            self.spec_seed_len() == 16 + 3 * self.spec_ss_len(),
    {
        math::params::lemma_params(self.spec_set());
    }

    /// The public key follows `s` in a key that loads, and fixes the hash at its end.
    pub proof fn lemma_layout(&self, a: Seq<u8>, b: Seq<u8>)
        requires
            self.spec_is_loadable(a),
            self.spec_is_loadable(b),
        ensures
            self.spec_public_part(a) == a.subrange(self.spec_ss_len() as int, (self.spec_ss_len() + self.spec_ek_len()) as int),
            self.spec_public_part(a) == self.spec_public_part(b)
                ==> a.skip(a.len() - self.spec_ss_len()) == b.skip(b.len() - self.spec_ss_len()),
    {
        let p = spec::params(self.spec_set());
        math::params::lemma_params(self.spec_set());
        assert(self.spec_public_part(a) =~= a.subrange(self.spec_ss_len() as int, (self.spec_ss_len() + self.spec_ek_len()) as int));
        assert(spec::kem::sk_parts(p, a).3 =~= a.skip(a.len() - self.spec_ss_len()));
        assert(spec::kem::sk_parts(p, b).3 =~= b.skip(b.len() - self.spec_ss_len()));
    }

    /// The private key of a seed loads, begins with the same `s` and holds the public key. The seed
    /// form of the seed loads too.
    pub proof fn lemma_key_loads(&self, seed: Seq<u8>)
        requires
            seed.len() == self.spec_seed_len(),
        ensures
            self.spec_is_loadable(self.spec_keygen(seed).1),
            forall|c: Seq<u8>| #[trigger] self.spec_rejection(self.spec_keygen(seed).1, c) == self.spec_rejection(seed, c),
            self.spec_public_part(self.spec_keygen(seed).1) == self.spec_keygen(seed).0,
            self.spec_is_seed_form(self.spec_seed_form(seed)),
    {
        math::correct::lemma_key_of_seed(self.spec_set(), seed);
        math::sponge::lemma_shake(self.spec_set(), self.spec_keygen(seed).0, spec::params(self.spec_set()).len_sec);
        assert(self.spec_seed_form(seed).take(seed.len() as int) =~= seed);
    }

    /// The secret of a rejected ciphertext: the hash of `c || s`, for the `s` that `key`, a seed
    /// or a private key, begins with.
    pub closed spec fn spec_rejection(&self, key: Seq<u8>, c: Seq<u8>) -> Seq<u8> {
        let p = spec::params(self.spec_set());
        spec::shake(p, c + key.take((p.len_sec / 8) as int), p.len_sec)
    }

    /// Decapsulation returns the secret of an encapsulation that gives `c`, or rejects `c`.
    pub proof fn lemma_accepts_only_encapsulations(&self, seed: Seq<u8>, c: Seq<u8>)
        requires
            seed.len() == self.spec_seed_len(),
            c.len() == self.spec_ct_len(),
        ensures
            ({
                let (pk, sk) = self.spec_keygen(seed);
                ||| exists|coins: Seq<u8>| coins.len() == 112 && #[trigger] self.spec_encaps(pk, coins) == (c, self.spec_decaps(c, sk))
                ||| self.spec_decaps(c, sk) == self.spec_rejection(seed, c)
            }),
    {
        math::correct::lemma_key_of_seed(self.spec_set(), seed);
        self.lemma_accepts_only_encapsulations_for_key(self.spec_keygen(seed).1, c);
    }

    /// [`Self::lemma_accepts_only_encapsulations`] under any private key that loads.
    pub proof fn lemma_accepts_only_encapsulations_for_key(&self, sk: Seq<u8>, c: Seq<u8>)
        requires
            self.spec_is_loadable(sk),
            c.len() == self.spec_ct_len(),
        ensures
            ({
                let pk = self.spec_public_part(sk);
                ||| exists|coins: Seq<u8>| coins.len() == 112 && #[trigger] self.spec_encaps(pk, coins) == (c, self.spec_decaps(c, sk))
                ||| self.spec_decaps(c, sk) == self.spec_rejection(sk, c)
            }),
    {
        let coins = lemma_accepts_with_coins(self.spec_set(), sk, c);
        assert(self.spec_encaps(self.spec_public_part(sk), coins) == encaps_with_coins(self.spec_set(), self.spec_public_part(sk), coins));
    }

    /// Decapsulation returns the encapsulated secret when the noise is in the margin.
    pub proof fn lemma_correct(&self, seed: Seq<u8>, coins: Seq<u8>)
        requires
            seed.len() == self.spec_seed_len(),
            coins.len() == 112,
            self.spec_noise_in_margin(seed, coins),
        ensures
            ({
                let (pk, sk) = self.spec_keygen(seed);
                let (c, ss) = self.spec_encaps(pk, coins);
                self.spec_decaps(c, sk) == ss
            }),
    {
        let (u, salt) = split_coins(self.spec_set(), coins);
        math::correct::lemma_correct_for_seed(self.spec_set(), seed, u, salt);
    }
}

impl Ciphertext {
    /// The ciphertext's bytes.
    pub closed spec fn spec_bytes(&self) -> Seq<u8> {
        self.0@
    }
}

impl SharedSecret {
    /// The secret's bytes.
    pub closed spec fn spec_bytes(&self) -> Seq<u8> {
        self.0@
    }
}

// The conversion states its contract on the method, so the trait's generic one is declined.
impl crate::std_specs::AsRefSpecImpl<[u8]> for Ciphertext {
    open spec fn obeys_as_ref_spec() -> bool {
        false
    }

    open spec fn as_ref_spec(&self) -> &[u8] {
        arbitrary()
    }
}

impl EncapsulationKey {
    /// The key's algorithm.
    pub closed spec fn spec_algorithm(&self) -> Algorithm {
        *self.alg
    }

    /// The key's bytes.
    pub closed spec fn spec_bytes(&self) -> Seq<u8> {
        self.key.spec_bytes()
    }

    /// What is held beside the bytes is computed from them, at the key's algorithm.
    #[verifier::type_invariant]
    closed spec fn expanded(&self) -> bool {
        self.key.wf() && self.key.spec_set() == self.alg.spec_set()
    }
}

impl DecapsulationKey {
    /// The key's algorithm.
    pub closed spec fn spec_algorithm(&self) -> Algorithm {
        *self.alg
    }

    /// `sk = s || seedA || b || S^T || pkh`.
    pub closed spec fn spec_bytes(&self) -> Seq<u8> {
        self.key.spec_bytes()
    }

    /// `s || seedSE || z`, unless the key was read from `sk`.
    pub closed spec fn spec_seed(&self) -> Option<Seq<u8>> {
        self.key.spec_seed()
    }

    /// The key's bytes load, and they are the private key of its seed if it has one.
    pub proof fn lemma_bytes(tracked &self)
        ensures
            self.spec_algorithm().spec_is_loadable(self.spec_bytes()),
            self.spec_seed() matches Some(seed) ==> {
                &&& seed.len() == self.spec_algorithm().spec_seed_len()
                &&& self.spec_bytes() == self.spec_algorithm().spec_keygen(seed).1
            },
    {
        use_type_invariant(self);
        self.key.lemma_pair();
    }

    /// What is held beside `sk` is taken from it, at the key's algorithm, and `sk` is the key of
    /// the seed if there is one.
    #[verifier::type_invariant]
    closed spec fn expanded(&self) -> bool {
        self.key.wf() && self.key.spec_public().spec_set() == self.alg.spec_set()
    }
}

} // verus!

impl Algorithm {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.spec_set()))]
    const fn param_set(&self) -> ParamSet {
        ParamSet {
            level: self.level,
            prg: self.prg,
            ephemeral: false,
        }
    }

    /// The draft's name, such as `"FrodoKEM-976-AES"`.
    #[must_use]
    pub const fn name(&self) -> &'static str {
        self.name
    }

    /// Bytes of a decapsulation key (19888, 31296, 43088).
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.spec_dk_len()))]
    #[must_use]
    pub const fn decapsulation_key_len(&self) -> usize {
        self.param_set().sk_len()
    }

    /// Bytes of the seed form of a decapsulation key (80, 112, 144).
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.spec_seed_len() + self.spec_ss_len()))]
    #[must_use]
    pub const fn seed_form_len(&self) -> usize {
        self.param_set().seed_len() + self.param_set().sec_len()
    }

    /// Bytes of an encapsulation key (9616, 15632, 21520).
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.spec_ek_len()))]
    #[must_use]
    pub const fn encapsulation_key_len(&self) -> usize {
        self.param_set().pk_len()
    }

    /// Bytes of a ciphertext (9752, 15792, 21696).
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.spec_ct_len()))]
    #[must_use]
    pub const fn ciphertext_len(&self) -> usize {
        self.param_set().ct_len()
    }

    /// Bytes of a shared secret (16, 24, 32).
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.spec_ss_len()))]
    #[must_use]
    pub const fn shared_secret_len(&self) -> usize {
        self.param_set().sec_len()
    }
}

/// FrodoKEM-640-AES.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        FRODO_640_AES.spec_n() == 640,
        FRODO_640_AES.spec_uses_aes(),
))]
pub static FRODO_640_AES: Algorithm = Algorithm {
    level: Level::N640,
    prg: Prg::Aes,
    name: "FrodoKEM-640-AES",
};

/// FrodoKEM-640-SHAKE.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        FRODO_640_SHAKE.spec_n() == 640,
        !FRODO_640_SHAKE.spec_uses_aes(),
))]
pub static FRODO_640_SHAKE: Algorithm = Algorithm {
    level: Level::N640,
    prg: Prg::Shake,
    name: "FrodoKEM-640-SHAKE",
};

/// FrodoKEM-976-AES.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        FRODO_976_AES.spec_n() == 976,
        FRODO_976_AES.spec_uses_aes(),
))]
pub static FRODO_976_AES: Algorithm = Algorithm {
    level: Level::N976,
    prg: Prg::Aes,
    name: "FrodoKEM-976-AES",
};

/// FrodoKEM-976-SHAKE.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        FRODO_976_SHAKE.spec_n() == 976,
        !FRODO_976_SHAKE.spec_uses_aes(),
))]
pub static FRODO_976_SHAKE: Algorithm = Algorithm {
    level: Level::N976,
    prg: Prg::Shake,
    name: "FrodoKEM-976-SHAKE",
};

/// FrodoKEM-1344-AES.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        FRODO_1344_AES.spec_n() == 1344,
        FRODO_1344_AES.spec_uses_aes(),
))]
pub static FRODO_1344_AES: Algorithm = Algorithm {
    level: Level::N1344,
    prg: Prg::Aes,
    name: "FrodoKEM-1344-AES",
};

/// FrodoKEM-1344-SHAKE.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        FRODO_1344_SHAKE.spec_n() == 1344,
        !FRODO_1344_SHAKE.spec_uses_aes(),
))]
pub static FRODO_1344_SHAKE: Algorithm = Algorithm {
    level: Level::N1344,
    prg: Prg::Shake,
    name: "FrodoKEM-1344-SHAKE",
};

/// A FrodoKEM ciphertext (public).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct Ciphertext(Vec<u8>);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Clone for Ciphertext {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.spec_bytes() == self.spec_bytes()))]
    fn clone(&self) -> Self {
        let r = Self(self.0.clone());
        proof! {
            assert(r.0@ =~= self.0@);
        }
        r
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl AsRef<[u8]> for Ciphertext {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r@ == self.spec_bytes()))]
    fn as_ref(&self) -> &[u8] {
        self.0.as_slice()
    }
}

impl fmt::Debug for Ciphertext {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Ciphertext({} bytes)", self.0.len())
    }
}

/// A FrodoKEM shared secret of 16, 24 or 32 bytes. It is held on the heap, so that moving the
/// value copies no secret, and is wiped when dropped.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct SharedSecret(Heap);

impl SharedSecret {
    /// The secret bytes. Feed them to a KDF.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r@ == self.spec_bytes()))]
    #[must_use]
    pub fn expose(&self) -> &[u8] {
        self.0.bytes()
    }
}

impl Zeroize for SharedSecret {
    fn zeroize(&mut self) {
        crate::secret::wipe_bytes(self.0.bytes_mut());
    }
}

/// Dropping a `SharedSecret` wipes it.
impl zeroize::ZeroizeOnDrop for SharedSecret {}

impl fmt::Debug for SharedSecret {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("SharedSecret(<secret>)")
    }
}

/// A key from the one call of `fill`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        forall|b: &mut [u8; DRAW_LEN]| #[trigger] call_requires(fill, (b,)),
    ensures
        r is Err ==> failed(fill),
        r matches Ok(key) ==> key.wf() && key.spec_public().spec_set() == set && exists|bytes: Seq<u8>| {
            &&& #[trigger] filled(fill, bytes)
            &&& bytes.len() == DRAW_LEN
            &&& key.spec_seed() == Some(bytes.take(spec::kem::seed_len(spec::params(set)) as int))
        },
))]
#[inline(always)]
#[allow(clippy::question_mark)] // the prover reads the explicit form
fn generate_from(
    set: ParamSet,
    fill: impl FnOnce(&mut [u8; DRAW_LEN]) -> Result<(), OpaqueError>,
) -> Result<Box<kem::SecretKey>, OpaqueError> {
    let _op = Operation::begin();
    let _scrub = PendingScrub::<SECRET_OP_SCRUB_DEPTH>;
    let mut bytes = SecretBytes::<DRAW_LEN>::zeroed();
    if let Err(e) = fill(bytes.expose_mut()) {
        return Err(e);
    }
    proof! {
        math::params::lemma_params(set);
    }
    let (seed, _) = bytes.expose().split_at(set.seed_len());
    let key = kem::expand(kernel::detect(), set, seed);
    proof! {
        assert(filled(fill, bytes@));
        assert(seed@ =~= bytes@.take(seed@.len() as int));
    }
    Ok(key)
}

/// The work of both `generate` methods.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with Tracked(log): Tracked<&mut Draws>
    ensures
        final(log)@ == old(log)@.push(final(log)@.last()),
        r is Ok == final(log)@.last().accepted(),
        r matches Ok(key) ==> {
            &&& key.wf()
            &&& key.spec_public().spec_set() == set
            &&& key.spec_seed() == Some(final(log)@.last().bytes.take(spec::kem::seed_len(spec::params(set)) as int))
        },
))]
#[inline(always)]
fn generate(set: ParamSet) -> Result<Box<kem::SecretKey>, OpaqueError> {
    #[cfg(verus_keep_ghost)]
    let draw = draws::logged(&self::draw, &draw, verus_exec_expr!(Tracked(log)));
    generate_from(set, draw)
}

/// The work of both `from_bytes` methods of decapsulation keys.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r is Ok == is_loadable(spec::params(set), bytes@),
        r matches Ok(key) ==> {
            &&& key.wf()
            &&& key.spec_public().spec_set() == set
            &&& key.spec_bytes() == bytes@
            &&& key.spec_seed() is None
        },
))]
#[inline(always)]
fn load(set: ParamSet, bytes: &[u8]) -> Result<Box<kem::SecretKey>, BadKeyError> {
    let _op = Operation::begin();
    let _scrub = PendingScrub::<SECRET_OP_SCRUB_DEPTH>;
    match kem::load(kernel::detect(), set, bytes) {
        Some(key) => Ok(key),
        None => Err(BadKeyError::new(
            "FrodoKEM decapsulation key of the wrong length or damaged",
        )),
    }
}

/// Encapsulates with the `u || salt` that the one call of `fill` begins with.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        key.wf(),
        key.spec_set() == set,
        forall|b: &mut [u8; DRAW_LEN]| #[trigger] call_requires(fill, (b,)),
    ensures
        r is Err ==> failed(fill),
        r matches Ok((ct, ss)) ==> exists|coins: Seq<u8>| {
            &&& #[trigger] filled(fill, coins)
            &&& coins.len() == DRAW_LEN
            &&& encaps_with_coins(set, key.spec_bytes(), coins) == (ct.spec_bytes(), ss.spec_bytes())
            &&& ct.spec_bytes().len() == spec::kem::ct_len(spec::params(set))
            &&& ss.spec_bytes().len() == spec::params(set).len_sec / 8
        },
))]
#[inline(always)]
#[allow(clippy::question_mark)] // the prover reads the explicit form
fn encapsulate_from(
    set: ParamSet,
    key: &kem::PublicKey,
    fill: impl FnOnce(&mut [u8; DRAW_LEN]) -> Result<(), OpaqueError>,
) -> Result<(Ciphertext, SharedSecret), OpaqueError> {
    let _op = Operation::begin();
    let _scrub = PendingScrub::<SECRET_OP_SCRUB_DEPTH>;
    let mut coins = SecretBytes::<DRAW_LEN>::zeroed();
    if let Err(e) = fill(coins.expose_mut()) {
        return Err(e);
    }
    let (u, rest) = coins.expose().split_at(set.sec_len());
    let (salt, _) = rest.split_at(set.salt_len());
    let mut ct: Vec<u8> = alloc::vec![0; set.ct_len()];
    let mut ss = Heap::new(set.sec_len());
    kem::encaps(
        kernel::detect(),
        key,
        u,
        salt,
        ct.as_mut_slice(),
        ss.bytes_mut(),
    );
    proof! {
        let sec = spec::params(set).len_sec / 8;
        assert(u@ =~= spec::kem::cut(coins@, sec).0);
        assert(salt@ =~= spec::kem::cut(coins@, sec).1.take(salt@.len() as int));
        assert(filled(fill, coins@));
    }
    Ok((Ciphertext(ct), SharedSecret(ss)))
}

/// The work of both `encapsulate` methods.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with Tracked(log): Tracked<&mut Draws>
    requires
        key.wf(),
        key.spec_set() == set,
    ensures
        final(log)@ == old(log)@.push(final(log)@.last()),
        r is Ok == final(log)@.last().accepted(),
        r matches Ok((ct, ss)) ==> {
            &&& encaps_with_coins(set, key.spec_bytes(), final(log)@.last().bytes) == (ct.spec_bytes(), ss.spec_bytes())
            &&& ct.spec_bytes().len() == spec::kem::ct_len(spec::params(set))
            &&& ss.spec_bytes().len() == spec::params(set).len_sec / 8
        },
))]
#[inline(always)]
fn encapsulate(
    set: ParamSet,
    key: &kem::PublicKey,
) -> Result<(Ciphertext, SharedSecret), OpaqueError> {
    #[cfg(verus_keep_ghost)]
    let draw = draws::logged(&self::draw, &draw, verus_exec_expr!(Tracked(log)));
    encapsulate_from(set, key, draw)
}

/// Calls `kdf` in a frame of its own, which [`PendingScrub`] clears.
#[cfg_attr(verus_keep_ghost, verus_spec(r => requires kdf.requires((k,)), ensures kdf.ensures((k,), r)))]
#[inline(never)]
fn show<R>(kdf: impl FnOnce(&[u8]) -> R, k: &[u8]) -> R {
    kdf(k)
}

/// The work of both `encapsulate_with` methods.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with Tracked(log): Tracked<&mut Draws>
    requires
        key.wf(),
        key.spec_set() == set,
        forall|k: &[u8]| final(log)@.last().accepted() && k@.len() == spec::params(set).len_sec / 8
            && k@ == encaps_with_coins(set, key.spec_bytes(), final(log)@.last().bytes).1 ==> #[trigger] kdf.requires((k,)),
    ensures
        final(log)@ == old(log)@.push(final(log)@.last()),
        r is Ok == final(log)@.last().accepted(),
        r matches Ok((ct, out)) ==> exists|k: &[u8]| {
            &&& encaps_with_coins(set, key.spec_bytes(), final(log)@.last().bytes) == (ct.spec_bytes(), k@)
            &&& ct.spec_bytes().len() == spec::kem::ct_len(spec::params(set))
            &&& k@.len() == spec::params(set).len_sec / 8
            &&& #[trigger] kdf.ensures((k,), out)
        },
))]
#[inline(always)]
fn encapsulate_with<R>(
    set: ParamSet,
    key: &kem::PublicKey,
    kdf: impl FnOnce(&[u8]) -> R,
) -> Result<(Ciphertext, R), OpaqueError> {
    let _op = Operation::begin();
    let _scrub = PendingScrub::<SECRET_OP_SCRUB_DEPTH>;
    proof_with! { Tracked(log) }
    let (ct, ss) = encapsulate(set, key)?;
    let k = ss.expose();
    let r = Ok((ct, show(kdf, k)));
    proof! {
        assert(kdf.ensures((k,), r->Ok_0.1));
    }
    r
}

/// The work of both `decapsulate` methods.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        key.wf(),
        key.spec_public().spec_set() == set,
    ensures
        r is Ok == (ciphertext@.len() == spec::kem::ct_len(spec::params(set))),
        r matches Ok(ss) ==> ss.spec_bytes().len() == spec::params(set).len_sec / 8,
        r matches Ok(ss) ==> ss.spec_bytes() == spec::kem::decaps(
            spec::params(set),
            ciphertext@,
            key.spec_bytes(),
        ),
))]
#[inline(always)]
fn decapsulate(
    set: ParamSet,
    key: &kem::SecretKey,
    ciphertext: &[u8],
) -> Result<SharedSecret, OpaqueError> {
    if ciphertext.len() != set.ct_len() {
        return Err(OpaqueError);
    }
    let _op = Operation::begin();
    let _scrub = PendingScrub::<SECRET_OP_SCRUB_DEPTH>;
    let mut ss = Heap::new(set.sec_len());
    kem::decaps(kernel::detect(), key, ciphertext, ss.bytes_mut());
    Ok(SharedSecret(ss))
}

/// The work of both `decapsulate_with` methods.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        key.wf(),
        key.spec_public().spec_set() == set,
        forall|k: &[u8]| ciphertext@.len() == spec::kem::ct_len(spec::params(set)) && k@.len() == spec::params(set).len_sec / 8
            && k@ == spec::kem::decaps(spec::params(set), ciphertext@, key.spec_bytes()) ==> #[trigger] kdf.requires((k,)),
    ensures
        r is Ok == (ciphertext@.len() == spec::kem::ct_len(spec::params(set))),
        r matches Ok(out) ==> exists|k: &[u8]| {
            &&& k@.len() == spec::params(set).len_sec / 8
            &&& k@ == spec::kem::decaps(spec::params(set), ciphertext@, key.spec_bytes())
            &&& #[trigger] kdf.ensures((k,), out)
        },
))]
#[inline(always)]
fn decapsulate_with<R>(
    set: ParamSet,
    key: &kem::SecretKey,
    ciphertext: &[u8],
    kdf: impl FnOnce(&[u8]) -> R,
) -> Result<R, OpaqueError> {
    let _op = Operation::begin();
    let _scrub = PendingScrub::<SECRET_OP_SCRUB_DEPTH>;
    let ss = decapsulate(set, key, ciphertext)?;
    let k = ss.expose();
    let r = Ok(show(kdf, k));
    proof! {
        assert(kdf.ensures((k,), r->Ok_0));
    }
    r
}

/// A FrodoKEM encapsulation (public) key.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct EncapsulationKey {
    alg: &'static Algorithm,
    key: kem::PublicKey,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Clone for EncapsulationKey {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.spec_algorithm() == self.spec_algorithm(),
            r.spec_bytes() == self.spec_bytes(),
    ))]
    fn clone(&self) -> Self {
        proof! {
            use_type_invariant(self);
        }
        Self {
            alg: self.alg,
            key: self.key.duplicate(),
        }
    }
}

impl EncapsulationKey {
    /// Reads an encapsulation key. Every string of the right length is a key.
    ///
    /// # Errors
    ///
    /// If `bytes` is not of the algorithm's length.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r is Ok == (bytes@.len() == alg.spec_ek_len()),
            r matches Ok(key) ==> key.spec_algorithm() == *alg && key.spec_bytes() == bytes@,
    ))]
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    pub fn from_bytes(alg: &'static Algorithm, bytes: &[u8]) -> Result<Self, BadKeyError> {
        match kem::import(kernel::detect(), alg.param_set(), bytes) {
            Some(key) => Ok(Self { alg, key }),
            None => Err(BadKeyError::new(
                "FrodoKEM encapsulation key of the wrong length",
            )),
        }
    }

    /// The key's algorithm.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures *r == self.spec_algorithm()))]
    #[must_use]
    pub const fn algorithm(&self) -> &'static Algorithm {
        self.alg
    }

    /// The key's bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r@ == self.spec_bytes(),
            r@.len() == self.spec_algorithm().spec_ek_len(),
    ))]
    #[must_use]
    pub fn bytes(&self) -> &[u8] {
        proof! {
            use_type_invariant(self);
            self.key.lemma_len();
        }
        self.key.bytes()
    }

    /// Makes a fresh shared secret, passes it to `kdf`, and returns the ciphertext for the holder
    /// of the decapsulation key with what `kdf` returned.
    ///
    /// # Errors
    ///
    /// If the random source fails or leaves 16 aligned zero bytes. `kdf` is not called then.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        with Tracked(log): Tracked<&mut Draws>
        requires
            forall|k: &[u8]| final(log)@.last().accepted() && k@.len() == self.spec_algorithm().spec_ss_len()
                && k@ == self.spec_algorithm().spec_encaps(self.spec_bytes(), final(log)@.last().bytes).1 ==> #[trigger] kdf.requires((k,)),
        ensures
            final(log)@ == old(log)@.push(final(log)@.last()),
            r is Ok == final(log)@.last().accepted(),
            r matches Ok((ct, out)) ==> exists|k: &[u8]| {
                &&& self.spec_algorithm().spec_encaps(self.spec_bytes(), final(log)@.last().bytes) == (ct.spec_bytes(), k@)
                &&& ct.spec_bytes().len() == self.spec_algorithm().spec_ct_len()
                &&& k@.len() == self.spec_algorithm().spec_ss_len()
                &&& #[trigger] kdf.ensures((k,), out)
            },
    ))]
    pub fn encapsulate_with<R>(
        &self,
        kdf: impl FnOnce(&[u8]) -> R,
    ) -> Result<(Ciphertext, R), OpaqueError> {
        proof! {
            use_type_invariant(self);
        }
        proof_with! { Tracked(log) }
        encapsulate_with(self.alg.param_set(), &self.key, kdf)
    }

    /// Makes a fresh shared secret and returns it with the ciphertext.
    ///
    /// # Errors
    ///
    /// If the random source fails or leaves 16 aligned zero bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        with Tracked(log): Tracked<&mut Draws>
        ensures
            final(log)@ == old(log)@.push(final(log)@.last()),
            r is Ok == final(log)@.last().accepted(),
            r matches Ok((ct, ss)) ==> {
                &&& self.spec_algorithm().spec_encaps(self.spec_bytes(), final(log)@.last().bytes) == (ct.spec_bytes(), ss.spec_bytes())
                &&& ct.spec_bytes().len() == self.spec_algorithm().spec_ct_len()
                &&& ss.spec_bytes().len() == self.spec_algorithm().spec_ss_len()
            },
    ))]
    pub fn encapsulate(&self) -> Result<(Ciphertext, SharedSecret), OpaqueError> {
        proof! {
            use_type_invariant(self);
        }
        proof_with! { Tracked(log) }
        encapsulate(self.alg.param_set(), &self.key)
    }
}

/// A FrodoKEM decapsulation (private) key.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct DecapsulationKey {
    alg: &'static Algorithm,
    key: Box<kem::SecretKey>,
}

impl DecapsulationKey {
    /// Generates a key from the random source.
    ///
    /// # Errors
    ///
    /// If the random source fails or leaves 16 aligned zero bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        with Tracked(log): Tracked<&mut Draws>
        ensures
            final(log)@ == old(log)@.push(final(log)@.last()),
            r is Ok == final(log)@.last().accepted(),
            r matches Ok(key) ==> {
                let seed = final(log)@.last().bytes.take(alg.spec_seed_len() as int);
                &&& key.spec_algorithm() == *alg
                &&& key.spec_seed() == Some(seed)
                &&& key.spec_bytes() == alg.spec_keygen(seed).1
            },
    ))]
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    pub fn generate(alg: &'static Algorithm) -> Result<Self, OpaqueError> {
        proof_with! { Tracked(log) }
        let key = generate(alg.param_set())?;
        proof! {
            key.lemma_pair();
        }
        Ok(Self { alg, key })
    }

    /// The key's algorithm.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures *r == self.spec_algorithm()))]
    #[must_use]
    pub const fn algorithm(&self) -> &'static Algorithm {
        self.alg
    }

    /// Reads a key in the draft's encoding, `s || seedA || b || S^T || pkh`. The encoding does not
    /// name its algorithm, so a key of another set with the same `n` loads too. A change to `s`, to
    /// `S^T` within its range, or to the public key and its hash together is not detected.
    ///
    /// # Errors
    ///
    /// If `bytes` is not of the algorithm's length, an entry of `S^T` is further from zero than key
    /// generation samples (12, 10, 6), or `pkh` is not the hash of `seedA || b`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r is Ok == alg.spec_is_loadable(bytes@),
            r matches Ok(key) ==> key.spec_algorithm() == *alg && key.spec_bytes() == bytes@ && key.spec_seed() is None,
    ))]
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    pub fn from_bytes(alg: &'static Algorithm, bytes: &[u8]) -> Result<Self, BadKeyError> {
        let key = load(alg.param_set(), bytes)?;
        Ok(Self { alg, key })
    }

    /// The key in the draft's encoding, `s || seedA || b || S^T || pkh`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r@ == self.spec_bytes(),
            self.spec_algorithm().spec_is_loadable(r@),
            self.spec_seed() matches Some(seed) ==> r@ == self.spec_algorithm().spec_keygen(seed).1,
    ))]
    #[must_use]
    pub fn expose_bytes(&self) -> &[u8] {
        proof! {
            use_type_invariant(self);
            self.key.lemma_pair();
        }
        self.key.bytes()
    }

    /// Computes a key from the bytes that [`expose_seed`](Self::expose_seed) gave.
    ///
    /// # Errors
    ///
    /// If `bytes` is not of the length of the seed form, or does not end with the hash of the
    /// public key that its seeds give at this algorithm.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r is Ok == alg.spec_is_seed_form(bytes@),
            r matches Ok(key) ==> {
                &&& key.spec_algorithm() == *alg
                &&& key.spec_seed() == Some(bytes@.take(alg.spec_seed_len() as int))
                &&& key.spec_bytes() == alg.spec_keygen(bytes@.take(alg.spec_seed_len() as int)).1
            },
    ))]
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    pub fn from_seed(alg: &'static Algorithm, bytes: &[u8]) -> Result<Self, BadKeyError> {
        let _op = Operation::begin();
        let _scrub = PendingScrub::<SECRET_OP_SCRUB_DEPTH>;
        let key = kem::load_seed_form(kernel::detect(), alg.param_set(), bytes);
        match key {
            Some(key) => {
                proof! {
                    key.lemma_pair();
                }
                Ok(Self { alg, key })
            }
            None => Err(BadKeyError::new(
                "FrodoKEM seeds of the wrong length, of another algorithm, or damaged",
            )),
        }
    }

    /// The key's seed form: the draft's seeds `s || seedSE || z`, then `pkh`, the hash of the
    /// public key. A key that [`from_bytes`](Self::from_bytes) read has none.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r is Some == self.spec_seed() is Some,
            r matches Some(bytes) ==> {
                &&& bytes@ == self.spec_algorithm().spec_seed_form(self.spec_seed()->Some_0)
                &&& self.spec_algorithm().spec_is_seed_form(bytes@)
                &&& bytes@.take(self.spec_algorithm().spec_seed_len() as int) == self.spec_seed()->Some_0
            },
    ))]
    #[must_use]
    pub fn expose_seed(&self) -> Option<&[u8]> {
        proof! {
            use_type_invariant(self);
            self.key.lemma_pair();
        }
        let r = self.key.seed_form();
        proof! {
            if r is Some {
                assert(r->Some_0@.take(self.spec_seed()->Some_0.len() as int) =~= self.spec_seed()->Some_0);
            }
        }
        r
    }

    /// The matching encapsulation key.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.spec_algorithm() == self.spec_algorithm(),
            r.spec_bytes() == self.spec_algorithm().spec_public_part(self.spec_bytes()),
            self.spec_seed() matches Some(seed) ==> {
                &&& r.spec_bytes() == self.spec_algorithm().spec_keygen(seed).0
                &&& seed.len() == self.spec_algorithm().spec_seed_len()
            },
    ))]
    #[must_use]
    pub fn encapsulation_key(&self) -> EncapsulationKey {
        proof! {
            use_type_invariant(self);
            self.key.lemma_pair();
        }
        EncapsulationKey {
            alg: self.alg,
            key: self.key.public().duplicate(),
        }
    }

    /// Recovers the shared secret of `ciphertext` and returns what `kdf` makes of it. A
    /// ciphertext of the right length that was not made for this key gives an unrelated secret
    /// and no error.
    ///
    /// # Errors
    ///
    /// If `ciphertext` is not of the algorithm's length. `kdf` is not called then.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            forall|k: &[u8]| ciphertext@.len() == self.spec_algorithm().spec_ct_len() && k@.len() == self.spec_algorithm().spec_ss_len()
                && k@ == self.spec_algorithm().spec_decaps(ciphertext@, self.spec_bytes()) ==> #[trigger] kdf.requires((k,)),
        ensures
            r is Ok == (ciphertext@.len() == self.spec_algorithm().spec_ct_len()),
            r matches Ok(out) ==> exists|k: &[u8]| {
                &&& k@.len() == self.spec_algorithm().spec_ss_len()
                &&& k@ == self.spec_algorithm().spec_decaps(ciphertext@, self.spec_bytes())
                &&& #[trigger] kdf.ensures((k,), out)
            },
    ))]
    pub fn decapsulate_with<R>(
        &self,
        ciphertext: &[u8],
        kdf: impl FnOnce(&[u8]) -> R,
    ) -> Result<R, OpaqueError> {
        proof! {
            use_type_invariant(self);
        }
        decapsulate_with(self.alg.param_set(), &self.key, ciphertext, kdf)
    }

    /// Recovers the shared secret of `ciphertext` and returns it, as
    /// [`decapsulate_with`](Self::decapsulate_with) does.
    ///
    /// # Errors
    ///
    /// As [`decapsulate_with`](Self::decapsulate_with).
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r is Ok == (ciphertext@.len() == self.spec_algorithm().spec_ct_len()),
            r matches Ok(ss) ==> ss.spec_bytes().len() == self.spec_algorithm().spec_ss_len(),
            r matches Ok(ss) ==> ss.spec_bytes()
                == self.spec_algorithm().spec_decaps(ciphertext@, self.spec_bytes()),
    ))]
    pub fn decapsulate(&self, ciphertext: &[u8]) -> Result<SharedSecret, OpaqueError> {
        proof! {
            use_type_invariant(self);
        }
        decapsulate(self.alg.param_set(), &self.key, ciphertext)
    }
}

/// Dropping a `DecapsulationKey` wipes its seeds and its encoding.
impl zeroize::ZeroizeOnDrop for DecapsulationKey {}

impl fmt::Debug for EncapsulationKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "EncapsulationKey({})", self.alg.name)
    }
}

impl fmt::Debug for DecapsulationKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "DecapsulationKey({}, <secret>)", self.alg.name)
    }
}

/// The functions whose contracts Verus trusts, for the Kani harnesses of `crate::kernels`.
#[cfg(kani)]
pub(crate) mod trusted {
    pub(crate) use super::kernel::*;
}

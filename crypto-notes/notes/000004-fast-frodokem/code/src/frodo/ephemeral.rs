//! eFrodoKEM, for keys that are used once.
//!
//! Prefer the standard sets of [`super`], also for keys that are used once. These sets are for
//! compatibility: what liboqs 0.15 calls FrodoKEM is eFrodoKEM.
//!
//! The draft forbids these sets where one public key may see 256 ciphertexts or more. The types
//! here allow one use: decapsulation consumes a decapsulation key, and encapsulation an
//! encapsulation key. Nothing here can stop the same key bytes from being read twice or sent to
//! many senders, or the bytes of a long-lived standard key from being read as an eFrodoKEM one. A
//! protocol sends a fresh key to one sender for each exchange.
//!
//! ```
//! use fastfrodo::frodo::ephemeral::{DecapsulationKey, EFRODO_976_AES, EncapsulationKey};
//!
//! let dk = DecapsulationKey::generate(&EFRODO_976_AES)?;
//! let ek = EncapsulationKey::from_bytes(&EFRODO_976_AES, dk.encapsulation_key_bytes())?;
//! let (ciphertext, sent) = ek.encapsulate()?;
//! let received = dk.decapsulate(ciphertext.as_ref())?;
//! assert_eq!(sent.expose(), received.expose());
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```
//!
//! A second use of either key does not compile, and neither does a copy:
//!
//! ```compile_fail,E0382
//! fn twice(dk: fastfrodo::frodo::ephemeral::DecapsulationKey, ciphertext: &[u8]) {
//!     let _first = dk.decapsulate(ciphertext);
//!     let _second = dk.decapsulate(ciphertext);
//! }
//! ```
//!
//! ```compile_fail,E0382
//! fn twice(ek: fastfrodo::frodo::ephemeral::EncapsulationKey) {
//!     let _first = ek.encapsulate();
//!     let _second = ek.encapsulate();
//! }
//! ```
//!
//! ```compile_fail,E0277
//! fn copy<T: Clone>() {}
//! copy::<fastfrodo::frodo::ephemeral::EncapsulationKey>();
//! ```
//!
//! ```compile_fail,E0277
//! fn copy<T: Clone>() {}
//! copy::<fastfrodo::frodo::ephemeral::DecapsulationKey>();
//! ```

// The names that Verus gives to the forms that take the log of draws.
#[cfg(verus_keep_ghost)]
use super::{_VERUS_VERIFIED_encapsulate, _VERUS_VERIFIED_encapsulate_with, _VERUS_VERIFIED_generate};
use super::Ciphertext;
use super::SharedSecret;
use super::decapsulate;
use super::decapsulate_with;
#[cfg(verus_keep_ghost)]
use super::draws::Draws;
#[cfg(verus_keep_ghost)]
use super::encaps_with_coins;
use super::encapsulate;
use super::encapsulate_with;
use super::generate;
#[cfg(verus_keep_ghost)]
use super::is_loadable;
use super::kem;
use super::kernel;
use super::load;
#[cfg(verus_keep_ghost)]
use super::lemma_accepts_with_coins;
#[cfg(verus_keep_ghost)]
use super::math;
#[cfg(verus_keep_ghost)]
use super::noise_in_margin_with_coins;
use super::params::Level;
use super::params::ParamSet;
use super::params::Prg;
#[cfg(verus_keep_ghost)]
use super::spec;
#[cfg(verus_keep_ghost)]
use super::split_coins;
use crate::error::BadKeyError;
use crate::error::OpaqueError;
use alloc::boxed::Box;
use core::fmt;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// An eFrodoKEM parameter set, such as [`EFRODO_976_AES`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct Algorithm {
    level: Level,
    prg: Prg,
    name: &'static str,
}

#[cfg(verus_keep_ghost)]
verus! {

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
    pub(super) closed spec fn spec_set(&self) -> ParamSet {
        ParamSet { level: self.level, prg: self.prg, ephemeral: true }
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

    /// Encapsulation for the `u` that `coins` begins with: `(c, ss)`. These sets have no salt.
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
            self.spec_n() == 640 ==> self.spec_ct_len() == 9720,
            self.spec_n() == 976 ==> self.spec_ct_len() == 15744,
            self.spec_n() == 1344 ==> self.spec_ct_len() == 21632,
            self.spec_seed_len() == 16 + 2 * self.spec_ss_len(),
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

    /// The private key of a seed loads, begins with the same `s` and holds the public key.
    pub proof fn lemma_key_loads(&self, seed: Seq<u8>)
        requires
            seed.len() == self.spec_seed_len(),
        ensures
            self.spec_is_loadable(self.spec_keygen(seed).1),
            forall|c: Seq<u8>| #[trigger] self.spec_rejection(self.spec_keygen(seed).1, c) == self.spec_rejection(seed, c),
            self.spec_public_part(self.spec_keygen(seed).1) == self.spec_keygen(seed).0,
    {
        math::correct::lemma_key_of_seed(self.spec_set(), seed);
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
    pub(super) const fn param_set(&self) -> ParamSet {
        ParamSet {
            level: self.level,
            prg: self.prg,
            ephemeral: true,
        }
    }

    /// The draft's name, such as `"eFrodoKEM-976-AES"`.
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

    /// Bytes of an encapsulation key (9616, 15632, 21520).
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.spec_ek_len()))]
    #[must_use]
    pub const fn encapsulation_key_len(&self) -> usize {
        self.param_set().pk_len()
    }

    /// Bytes of a ciphertext (9720, 15744, 21632).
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

/// eFrodoKEM-640-AES.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        EFRODO_640_AES.spec_n() == 640,
        EFRODO_640_AES.spec_uses_aes(),
))]
pub static EFRODO_640_AES: Algorithm = Algorithm {
    level: Level::N640,
    prg: Prg::Aes,
    name: "eFrodoKEM-640-AES",
};

/// eFrodoKEM-640-SHAKE.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        EFRODO_640_SHAKE.spec_n() == 640,
        !EFRODO_640_SHAKE.spec_uses_aes(),
))]
pub static EFRODO_640_SHAKE: Algorithm = Algorithm {
    level: Level::N640,
    prg: Prg::Shake,
    name: "eFrodoKEM-640-SHAKE",
};

/// eFrodoKEM-976-AES.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        EFRODO_976_AES.spec_n() == 976,
        EFRODO_976_AES.spec_uses_aes(),
))]
pub static EFRODO_976_AES: Algorithm = Algorithm {
    level: Level::N976,
    prg: Prg::Aes,
    name: "eFrodoKEM-976-AES",
};

/// eFrodoKEM-976-SHAKE.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        EFRODO_976_SHAKE.spec_n() == 976,
        !EFRODO_976_SHAKE.spec_uses_aes(),
))]
pub static EFRODO_976_SHAKE: Algorithm = Algorithm {
    level: Level::N976,
    prg: Prg::Shake,
    name: "eFrodoKEM-976-SHAKE",
};

/// eFrodoKEM-1344-AES.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        EFRODO_1344_AES.spec_n() == 1344,
        EFRODO_1344_AES.spec_uses_aes(),
))]
pub static EFRODO_1344_AES: Algorithm = Algorithm {
    level: Level::N1344,
    prg: Prg::Aes,
    name: "eFrodoKEM-1344-AES",
};

/// eFrodoKEM-1344-SHAKE.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        EFRODO_1344_SHAKE.spec_n() == 1344,
        !EFRODO_1344_SHAKE.spec_uses_aes(),
))]
pub static EFRODO_1344_SHAKE: Algorithm = Algorithm {
    level: Level::N1344,
    prg: Prg::Shake,
    name: "eFrodoKEM-1344-SHAKE",
};

/// An eFrodoKEM encapsulation (public) key, for one encapsulation.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct EncapsulationKey {
    alg: &'static Algorithm,
    key: kem::PublicKey,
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

    /// Makes a fresh shared secret, passes it to `kdf`, and returns the ciphertext for the holder
    /// of the decapsulation key with what `kdf` returned. The key is consumed.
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
        self,
        kdf: impl FnOnce(&[u8]) -> R,
    ) -> Result<(Ciphertext, R), OpaqueError> {
        proof! {
            use_type_invariant(&self);
        }
        proof_with! { Tracked(log) }
        encapsulate_with(self.alg.param_set(), &self.key, kdf)
    }

    /// Makes a fresh shared secret and returns it with the ciphertext. The key is consumed.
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
    pub fn encapsulate(self) -> Result<(Ciphertext, SharedSecret), OpaqueError> {
        proof! {
            use_type_invariant(&self);
        }
        proof_with! { Tracked(log) }
        encapsulate(self.alg.param_set(), &self.key)
    }
}

/// An eFrodoKEM decapsulation (private) key, for one decapsulation.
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

    /// Reads a key in the draft's encoding, as
    /// [the standard sets do](super::DecapsulationKey::from_bytes). Each load gives one more use
    /// of the key, and the count of ciphertexts is the caller's to keep.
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

    /// The bytes of the matching encapsulation key, to send to the one party that encapsulates.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r@ == self.spec_algorithm().spec_public_part(self.spec_bytes()),
            r@.len() == self.spec_algorithm().spec_ek_len(),
            self.spec_seed() matches Some(seed) ==> {
                &&& r@ == self.spec_algorithm().spec_keygen(seed).0
                &&& seed.len() == self.spec_algorithm().spec_seed_len()
            },
    ))]
    #[must_use]
    pub fn encapsulation_key_bytes(&self) -> &[u8] {
        proof! {
            use_type_invariant(self);
            self.key.lemma_pair();
            self.key.spec_public().lemma_len();
        }
        self.key.public().bytes()
    }

    /// Recovers the shared secret of `ciphertext` and returns what `kdf` makes of it. A
    /// ciphertext of the right length that was not made for this key gives an unrelated secret
    /// and no error. The key is consumed, also on an error.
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
        self,
        ciphertext: &[u8],
        kdf: impl FnOnce(&[u8]) -> R,
    ) -> Result<R, OpaqueError> {
        proof! {
            use_type_invariant(&self);
        }
        decapsulate_with(self.alg.param_set(), &self.key, ciphertext, kdf)
    }

    /// Recovers the shared secret of `ciphertext` and returns it, as
    /// [`decapsulate_with`](Self::decapsulate_with) does. The key is consumed, also on an error.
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
    pub fn decapsulate(self, ciphertext: &[u8]) -> Result<SharedSecret, OpaqueError> {
        proof! {
            use_type_invariant(&self);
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

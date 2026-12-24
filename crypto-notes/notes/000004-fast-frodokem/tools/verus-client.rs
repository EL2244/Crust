//! Callers in another crate, which see the public contracts of fastfrodo alone. Each states a claim
//! of SOUNDNESS.md again, as what a sequence of calls gives, and no longer verifies if a clause that
//! it needs is dropped or weakened. tools/verus.sh verifies it.

#![feature(proc_macro_hygiene)]

use fastfrodo::frodo::draws::*;
use vstd::prelude::*;

verus! {

/// `after` is `before` with one more draw, and the call succeeded exactly if that draw is accepted.
spec fn one_more(before: Seq<Draw>, after: Seq<Draw>, ok: bool) -> bool {
    after.len() == before.len() + 1 && after.drop_last() == before && (ok <==> after.last().accepted())
}

/// The bytes of `k`, as a key derivation function that keeps everything.
fn copy(k: &[u8]) -> (r: Vec<u8>)
    ensures
        r@ == k@,
{
    vstd::slice::slice_to_vec(k)
}

}

mod standard {
    use super::copy;
    use super::one_more;
    use fastfrodo::frodo::draws::*;
    use fastfrodo::frodo::*;
    use vstd::prelude::*;

    verus! {

    /// The lengths of `pk`, `sk`, `c`, `ss` and the seeds, from Table 6 of the draft.
    spec fn has_lengths(alg: Algorithm, pk: nat, sk: nat, c: nat, ss: nat, seed: nat) -> bool {
        &&& alg.spec_ek_len() == pk
        &&& alg.spec_dk_len() == sk
        &&& alg.spec_ct_len() == c
        &&& alg.spec_ss_len() == ss
        &&& alg.spec_seed_len() == seed
    }

    fn sets() -> (r: [&'static Algorithm; 6])
        ensures
            r[0].spec_n() == 640 && r[0].spec_uses_aes() && has_lengths(*r[0], 9616, 19888, 9752, 16, 64),
            r[1].spec_n() == 640 && !r[1].spec_uses_aes() && has_lengths(*r[1], 9616, 19888, 9752, 16, 64),
            r[2].spec_n() == 976 && r[2].spec_uses_aes() && has_lengths(*r[2], 15632, 31296, 15792, 24, 88),
            r[3].spec_n() == 976 && !r[3].spec_uses_aes() && has_lengths(*r[3], 15632, 31296, 15792, 24, 88),
            r[4].spec_n() == 1344 && r[4].spec_uses_aes() && has_lengths(*r[4], 21520, 43088, 21696, 32, 112),
            r[5].spec_n() == 1344 && !r[5].spec_uses_aes() && has_lengths(*r[5], 21520, 43088, 21696, 32, 112),
    {
        let r = [&FRODO_640_AES, &FRODO_640_SHAKE, &FRODO_976_AES, &FRODO_976_SHAKE, &FRODO_1344_AES, &FRODO_1344_SHAKE];
        proof {
            r[0].lemma_lengths();
            r[1].lemma_lengths();
            r[2].lemma_lengths();
            r[3].lemma_lengths();
            r[4].lemma_lengths();
            r[5].lemma_lengths();
        }
        r
    }

    /// A draw has room for the seeds of every set, and a key that loads has the length of `sk`.
    proof fn sizes(alg: Algorithm, sk: Seq<u8>)
        ensures
            16 <= alg.spec_ss_len() <= 32,
            alg.spec_seed_len() <= 112,
            alg.spec_is_loadable(sk) ==> sk.len() == alg.spec_dk_len(),
    {
        alg.lemma_lengths();
    }

    fn lengths(alg: &Algorithm) -> (r: [usize; 5])
        ensures
            has_lengths(*alg, r[0] as nat, r[1] as nat, r[2] as nat, r[3] as nat, (r[4] - r[3]) as nat),
    {
        [
            alg.encapsulation_key_len(),
            alg.decapsulation_key_len(),
            alg.ciphertext_len(),
            alg.shared_secret_len(),
            alg.seed_form_len(),
        ]
    }

    /// `(c, ss)` is the encapsulation to `pk` with `coins`.
    spec fn encapsulated(alg: Algorithm, pk: Seq<u8>, coins: Seq<u8>, c: Seq<u8>, ss: Seq<u8>) -> bool {
        c.len() == alg.spec_ct_len() && ss.len() == alg.spec_ss_len() && alg.spec_encaps(pk, coins) == (c, ss)
    }

    /// C6a.
    fn generated(alg: &'static Algorithm, Tracked(log): Tracked<&mut Draws>) -> (r: Option<DecapsulationKey>)
        ensures
            one_more(old(log)@, final(log)@, r is Some),
            r matches Some(dk) ==> {
                &&& dk.spec_algorithm() == *alg
                &&& dk.spec_seed() == Some(final(log)@.last().bytes.take(alg.spec_seed_len() as int))
                &&& dk.spec_bytes() == alg.spec_keygen(dk.spec_seed()->Some_0).1
            },
    {
        let r = #[verus_spec(with Tracked(log))] DecapsulationKey::generate(alg);
        assert(log@.drop_last() =~= old(log)@);
        match r {
            Ok(dk) => Some(dk),
            Err(_) => None,
        }
    }

    /// C6b: the bytes come back, and the key has no seed form.
    fn loaded(alg: &'static Algorithm, bytes: &[u8]) -> (r: Option<(Vec<u8>, bool, &'static Algorithm)>)
        ensures
            r is Some <==> alg.spec_is_loadable(bytes@),
            bytes@.len() != alg.spec_dk_len() ==> r is None,
            r matches Some((sk, seeded, named)) ==> sk@ == bytes@ && !seeded && *named == *alg,
    {
        proof {
            alg.lemma_lengths();
        }
        match DecapsulationKey::from_bytes(alg, bytes) {
            Ok(dk) => Some((copy(dk.expose_bytes()), dk.expose_seed().is_some(), dk.algorithm())),
            Err(_) => None,
        }
    }

    /// C6c.
    fn seeded(alg: &'static Algorithm, bytes: &[u8]) -> (r: Option<DecapsulationKey>)
        ensures
            r is Some <==> {
                &&& bytes@.len() == alg.spec_seed_len() + alg.spec_ss_len()
                &&& bytes@ == alg.spec_seed_form(bytes@.take(alg.spec_seed_len() as int))
            },
            r matches Some(dk) ==> {
                let seed = bytes@.take(alg.spec_seed_len() as int);
                dk.spec_algorithm() == *alg && dk.spec_seed() == Some(seed) && dk.spec_bytes() == alg.spec_keygen(seed).1
            },
    {
        match DecapsulationKey::from_seed(alg, bytes) {
            Ok(dk) => Some(dk),
            Err(_) => None,
        }
    }

    /// C6d: the encoding loads again, and is that of the seed if there is one.
    fn stored(dk: &DecapsulationKey) -> (r: (DecapsulationKey, &[u8]))
        ensures
            r.0.spec_algorithm() == dk.spec_algorithm(),
            r.0.spec_bytes() == dk.spec_bytes(),
            dk.spec_seed() matches Some(seed) ==> r.1@ == dk.spec_algorithm().spec_keygen(seed).1,
    {
        let bytes = dk.expose_bytes();
        (DecapsulationKey::from_bytes(dk.algorithm(), bytes).unwrap(), bytes)
    }

    /// C6d: the seed form exists for a key with a seed, and gives the same key.
    fn stored_as_seed(dk: &DecapsulationKey) -> (r: Option<(DecapsulationKey, &[u8])>)
        ensures
            r is Some <==> dk.spec_seed() is Some,
            r matches Some((again, form)) ==> {
                &&& again.spec_seed() == dk.spec_seed()
                &&& again.spec_bytes() == dk.spec_bytes()
                &&& form@ == dk.spec_algorithm().spec_seed_form(dk.spec_seed()->Some_0)
            },
    {
        proof {
            dk.lemma_bytes();
        }
        match dk.expose_seed() {
            Some(form) => Some((DecapsulationKey::from_seed(dk.algorithm(), form).unwrap(), form)),
            None => None,
        }
    }

    /// C6d, for a key that is only named.
    proof fn held(tracked dk: &DecapsulationKey)
        ensures
            dk.spec_algorithm().spec_is_loadable(dk.spec_bytes()),
            dk.spec_seed() matches Some(seed) ==> seed.len() == dk.spec_algorithm().spec_seed_len(),
    {
        dk.lemma_bytes();
    }

    /// C6d: the public key is the public part of the encoding, and it loads, also from a copy.
    fn published(dk: &DecapsulationKey) -> (r: EncapsulationKey)
        ensures
            r.spec_algorithm() == dk.spec_algorithm(),
            r.spec_bytes() == dk.spec_algorithm().spec_public_part(dk.spec_bytes()),
            dk.spec_seed() matches Some(seed) ==> {
                &&& seed.len() == dk.spec_algorithm().spec_seed_len()
                &&& r.spec_bytes() == dk.spec_algorithm().spec_keygen(seed).0
            },
    {
        let ek = dk.encapsulation_key().clone();
        EncapsulationKey::from_bytes(ek.algorithm(), ek.bytes()).unwrap()
    }

    /// C6d.
    fn imported(alg: &'static Algorithm, bytes: &[u8]) -> (r: bool)
        ensures
            r <==> bytes@.len() == alg.spec_ek_len(),
    {
        EncapsulationKey::from_bytes(alg, bytes).is_ok()
    }

    /// C7.
    fn sent(ek: &EncapsulationKey, Tracked(log): Tracked<&mut Draws>) -> (r: Option<(Vec<u8>, Vec<u8>)>)
        ensures
            one_more(old(log)@, final(log)@, r is Some),
            r matches Some((c, ss)) ==> encapsulated(ek.spec_algorithm(), ek.spec_bytes(), final(log)@.last().bytes, c@, ss@),
    {
        let r = #[verus_spec(with Tracked(log))] ek.encapsulate();
        assert(log@.drop_last() =~= old(log)@);
        match r {
            Ok((c, ss)) => Some((copy(c.clone().as_ref()), copy(ss.expose()))),
            Err(_) => None,
        }
    }

    /// C7, with a closure that accepts the encapsulated secret alone.
    fn sent_with(ek: &EncapsulationKey, Tracked(log): Tracked<&mut Draws>) -> (r: Option<(Vec<u8>, Vec<u8>)>)
        ensures
            one_more(old(log)@, final(log)@, r is Some),
            r matches Some((c, ss)) ==> encapsulated(ek.spec_algorithm(), ek.spec_bytes(), final(log)@.last().bytes, c@, ss@),
    {
        let ghost (alg, pk) = (ek.spec_algorithm(), ek.spec_bytes());
        let kdf = |k: &[u8]| -> (out: Vec<u8>)
            requires
                k@.len() == alg.spec_ss_len(),
                exists|draw: Draw| #[trigger] draw.accepted() && k@ == alg.spec_encaps(pk, draw.bytes).1,
            ensures
                out@ == k@,
            { copy(k) };
        let r = #[verus_spec(with Tracked(log))] ek.encapsulate_with(kdf);
        assert(log@.drop_last() =~= old(log)@);
        match r {
            Ok((c, ss)) => Some((copy(c.as_ref()), ss)),
            Err(_) => None,
        }
    }

    /// C8.
    fn received(dk: &DecapsulationKey, c: &[u8]) -> (r: Option<Vec<u8>>)
        ensures
            r is Some <==> c@.len() == dk.spec_algorithm().spec_ct_len(),
            r matches Some(ss) ==> {
                &&& ss@.len() == dk.spec_algorithm().spec_ss_len()
                &&& ss@ == dk.spec_algorithm().spec_decaps(c@, dk.spec_bytes())
            },
    {
        match dk.decapsulate(c) {
            Ok(ss) => Some(copy(ss.expose())),
            Err(_) => None,
        }
    }

    /// C8, with a closure that accepts the secret of a ciphertext of the right length alone.
    fn received_with(dk: &DecapsulationKey, c: &[u8]) -> (r: Option<Vec<u8>>)
        ensures
            r is Some <==> c@.len() == dk.spec_algorithm().spec_ct_len(),
            r matches Some(ss) ==> {
                &&& ss@.len() == dk.spec_algorithm().spec_ss_len()
                &&& ss@ == dk.spec_algorithm().spec_decaps(c@, dk.spec_bytes())
            },
    {
        let ghost (alg, sk) = (dk.spec_algorithm(), dk.spec_bytes());
        let kdf = |k: &[u8]| -> (out: Vec<u8>)
            requires
                c@.len() == alg.spec_ct_len(),
                k@.len() == alg.spec_ss_len(),
                k@ == alg.spec_decaps(c@, sk),
            ensures
                out@ == k@,
            { copy(k) };
        match dk.decapsulate_with(c, kdf) {
            Ok(ss) => Some(ss),
            Err(_) => None,
        }
    }

    /// C9, from end to end: both parties hold the same secret unless the noise of the two draws
    /// leaves the margin.
    fn exchange(alg: &'static Algorithm, Tracked(log): Tracked<&mut Draws>) -> (r: Option<(Vec<u8>, Vec<u8>)>)
        ensures
            r is None ==> !final(log)@.last().accepted(),
            r matches Some((a, b)) ==> {
                let n = old(log)@.len() as int;
                let (seed, coins) = (final(log)@[n].bytes.take(alg.spec_seed_len() as int), final(log)@[n + 1].bytes);
                final(log)@.len() == n + 2 && (alg.spec_noise_in_margin(seed, coins) ==> a@ == b@)
            },
    {
        let Some(dk) = generated(alg, Tracked(log)) else { return None };
        let Some((c, a)) = sent(&published(&dk), Tracked(log)) else { return None };
        let b = received(&dk, c.as_slice()).unwrap();
        proof {
            let seed = dk.spec_seed()->Some_0;
            let coins = log@.last().bytes;
            assert(log@[old(log)@.len() as int] == log@.drop_last().last());
            if alg.spec_noise_in_margin(seed, coins) {
                alg.lemma_correct(seed, coins);
            }
        }
        Some((a, b))
    }

    /// `ss` is the secret of an encapsulation to `pk` that gives `c`.
    spec fn opens(alg: Algorithm, pk: Seq<u8>, c: Seq<u8>, ss: Seq<u8>) -> bool {
        exists|coins: Seq<u8>| coins.len() == 112 && #[trigger] alg.spec_encaps(pk, coins) == (c, ss)
    }

    /// C10, for any key and any ciphertext of the right length.
    fn rejected(dk: &DecapsulationKey, c: &[u8]) -> (ss: Vec<u8>)
        requires
            c@.len() == dk.spec_algorithm().spec_ct_len(),
        ensures
            ({
                let (alg, sk) = (dk.spec_algorithm(), dk.spec_bytes());
                opens(alg, alg.spec_public_part(sk), c@, ss@) || ss@ == alg.spec_rejection(sk, c@)
            }),
    {
        proof {
            dk.lemma_bytes();
            dk.spec_algorithm().lemma_accepts_only_encapsulations_for_key(dk.spec_bytes(), c@);
        }
        received(dk, c).unwrap()
    }

    /// C10, for the key of a seed.
    proof fn rejected_for_seed(alg: Algorithm, seed: Seq<u8>, c: Seq<u8>)
        requires
            seed.len() == alg.spec_seed_len(),
            c.len() == alg.spec_ct_len(),
        ensures
            ({
                let (pk, sk) = alg.spec_keygen(seed);
                opens(alg, pk, c, alg.spec_decaps(c, sk)) || alg.spec_decaps(c, sk) == alg.spec_rejection(seed, c)
            }),
    {
        alg.lemma_accepts_only_encapsulations(seed, c);
    }

    /// The key pair of a seed: both forms load, and they hold the public key and the same `s`.
    proof fn pair(alg: Algorithm, seed: Seq<u8>, c: Seq<u8>)
        requires
            seed.len() == alg.spec_seed_len(),
        ensures
            ({
                let (pk, sk) = alg.spec_keygen(seed);
                &&& alg.spec_is_loadable(sk)
                &&& alg.spec_is_seed_form(alg.spec_seed_form(seed))
                &&& alg.spec_public_part(sk) == pk
                &&& alg.spec_rejection(sk, c) == alg.spec_rejection(seed, c)
            }),
    {
        alg.lemma_key_loads(seed);
    }

    /// At n = 640, two keys that load and agree in bytes 16 to 9631 agree in their last 16 bytes.
    proof fn layout(alg: Algorithm, a: Seq<u8>, b: Seq<u8>)
        requires
            alg.spec_n() == 640,
            alg.spec_is_loadable(a),
            alg.spec_is_loadable(b),
        ensures
            alg.spec_public_part(a) == a.subrange(16, 9632),
            a.subrange(16, 9632) == b.subrange(16, 9632) ==> a.skip(19872) == b.skip(19872),
    {
        alg.lemma_lengths();
        alg.lemma_layout(a, b);
        alg.lemma_layout(b, a);
    }

    }
}

mod ephemeral {
    use super::copy;
    use super::one_more;
    use fastfrodo::frodo::draws::*;
    use fastfrodo::frodo::ephemeral::*;
    use vstd::prelude::*;

    verus! {

    /// The lengths of `pk`, `sk`, `c`, `ss` and the seeds, from Table 6 of the draft.
    spec fn has_lengths(alg: Algorithm, pk: nat, sk: nat, c: nat, ss: nat, seed: nat) -> bool {
        &&& alg.spec_ek_len() == pk
        &&& alg.spec_dk_len() == sk
        &&& alg.spec_ct_len() == c
        &&& alg.spec_ss_len() == ss
        &&& alg.spec_seed_len() == seed
    }

    fn sets() -> (r: [&'static Algorithm; 6])
        ensures
            r[0].spec_n() == 640 && r[0].spec_uses_aes() && has_lengths(*r[0], 9616, 19888, 9720, 16, 48),
            r[1].spec_n() == 640 && !r[1].spec_uses_aes() && has_lengths(*r[1], 9616, 19888, 9720, 16, 48),
            r[2].spec_n() == 976 && r[2].spec_uses_aes() && has_lengths(*r[2], 15632, 31296, 15744, 24, 64),
            r[3].spec_n() == 976 && !r[3].spec_uses_aes() && has_lengths(*r[3], 15632, 31296, 15744, 24, 64),
            r[4].spec_n() == 1344 && r[4].spec_uses_aes() && has_lengths(*r[4], 21520, 43088, 21632, 32, 80),
            r[5].spec_n() == 1344 && !r[5].spec_uses_aes() && has_lengths(*r[5], 21520, 43088, 21632, 32, 80),
    {
        let r = [&EFRODO_640_AES, &EFRODO_640_SHAKE, &EFRODO_976_AES, &EFRODO_976_SHAKE, &EFRODO_1344_AES, &EFRODO_1344_SHAKE];
        proof {
            r[0].lemma_lengths();
            r[1].lemma_lengths();
            r[2].lemma_lengths();
            r[3].lemma_lengths();
            r[4].lemma_lengths();
            r[5].lemma_lengths();
        }
        r
    }

    /// A draw has room for the seeds of every set, and a key that loads has the length of `sk`.
    proof fn sizes(alg: Algorithm, sk: Seq<u8>)
        ensures
            16 <= alg.spec_ss_len() <= 32,
            alg.spec_seed_len() <= 80,
            alg.spec_is_loadable(sk) ==> sk.len() == alg.spec_dk_len(),
    {
        alg.lemma_lengths();
    }

    fn lengths(alg: &Algorithm) -> (r: [usize; 4])
        ensures
            has_lengths(*alg, r[0] as nat, r[1] as nat, r[2] as nat, r[3] as nat, alg.spec_seed_len()),
    {
        [
            alg.encapsulation_key_len(),
            alg.decapsulation_key_len(),
            alg.ciphertext_len(),
            alg.shared_secret_len(),
        ]
    }

    /// `(c, ss)` is the encapsulation to `pk` with `coins`.
    spec fn encapsulated(alg: Algorithm, pk: Seq<u8>, coins: Seq<u8>, c: Seq<u8>, ss: Seq<u8>) -> bool {
        c.len() == alg.spec_ct_len() && ss.len() == alg.spec_ss_len() && alg.spec_encaps(pk, coins) == (c, ss)
    }

    /// C6a.
    fn generated(alg: &'static Algorithm, Tracked(log): Tracked<&mut Draws>) -> (r: Option<DecapsulationKey>)
        ensures
            one_more(old(log)@, final(log)@, r is Some),
            r matches Some(dk) ==> {
                &&& dk.spec_algorithm() == *alg
                &&& dk.spec_seed() == Some(final(log)@.last().bytes.take(alg.spec_seed_len() as int))
                &&& dk.spec_bytes() == alg.spec_keygen(dk.spec_seed()->Some_0).1
            },
    {
        let r = #[verus_spec(with Tracked(log))] DecapsulationKey::generate(alg);
        assert(log@.drop_last() =~= old(log)@);
        match r {
            Ok(dk) => Some(dk),
            Err(_) => None,
        }
    }

    /// C6b.
    fn loaded(alg: &'static Algorithm, bytes: &[u8]) -> (r: Option<(DecapsulationKey, &'static Algorithm)>)
        ensures
            r is Some <==> alg.spec_is_loadable(bytes@),
            bytes@.len() != alg.spec_dk_len() ==> r is None,
            r matches Some((dk, named)) ==> dk.spec_bytes() == bytes@ && dk.spec_seed() is None && *named == *alg,
    {
        proof {
            alg.lemma_lengths();
        }
        match DecapsulationKey::from_bytes(alg, bytes) {
            Ok(dk) => {
                let named = dk.algorithm();
                Some((dk, named))
            },
            Err(_) => None,
        }
    }

    /// C6d: the encoding loads again, and is that of the seed if there is one.
    fn stored(dk: &DecapsulationKey) -> (r: (DecapsulationKey, &[u8]))
        ensures
            r.0.spec_algorithm() == dk.spec_algorithm(),
            r.0.spec_bytes() == dk.spec_bytes(),
            dk.spec_seed() matches Some(seed) ==> r.1@ == dk.spec_algorithm().spec_keygen(seed).1,
    {
        let bytes = dk.expose_bytes();
        (DecapsulationKey::from_bytes(dk.algorithm(), bytes).unwrap(), bytes)
    }

    /// C6d, for a key that is only named.
    proof fn held(tracked dk: &DecapsulationKey)
        ensures
            dk.spec_algorithm().spec_is_loadable(dk.spec_bytes()),
            dk.spec_seed() matches Some(seed) ==> {
                &&& seed.len() == dk.spec_algorithm().spec_seed_len()
                &&& dk.spec_bytes() == dk.spec_algorithm().spec_keygen(seed).1
            },
    {
        dk.lemma_bytes();
    }

    /// C6d: the public key is the public part of the encoding, and it loads.
    fn published(dk: &DecapsulationKey) -> (r: EncapsulationKey)
        ensures
            r.spec_algorithm() == dk.spec_algorithm(),
            r.spec_bytes() == dk.spec_algorithm().spec_public_part(dk.spec_bytes()),
            dk.spec_seed() matches Some(seed) ==> {
                &&& seed.len() == dk.spec_algorithm().spec_seed_len()
                &&& r.spec_bytes() == dk.spec_algorithm().spec_keygen(seed).0
            },
    {
        let ek = EncapsulationKey::from_bytes(dk.algorithm(), dk.encapsulation_key_bytes()).unwrap();
        EncapsulationKey::from_bytes(ek.algorithm(), dk.encapsulation_key_bytes()).unwrap()
    }

    /// C6d.
    fn imported(alg: &'static Algorithm, bytes: &[u8]) -> (r: bool)
        ensures
            r <==> bytes@.len() == alg.spec_ek_len(),
    {
        EncapsulationKey::from_bytes(alg, bytes).is_ok()
    }

    /// C7.
    fn sent(ek: EncapsulationKey, Tracked(log): Tracked<&mut Draws>) -> (r: Option<(Vec<u8>, Vec<u8>)>)
        ensures
            one_more(old(log)@, final(log)@, r is Some),
            r matches Some((c, ss)) ==> encapsulated(ek.spec_algorithm(), ek.spec_bytes(), final(log)@.last().bytes, c@, ss@),
    {
        let r = #[verus_spec(with Tracked(log))] ek.encapsulate();
        assert(log@.drop_last() =~= old(log)@);
        match r {
            Ok((c, ss)) => Some((copy(c.as_ref()), copy(ss.expose()))),
            Err(_) => None,
        }
    }

    /// C7, with a closure that accepts the encapsulated secret alone.
    fn sent_with(ek: EncapsulationKey, Tracked(log): Tracked<&mut Draws>) -> (r: Option<(Vec<u8>, Vec<u8>)>)
        ensures
            one_more(old(log)@, final(log)@, r is Some),
            r matches Some((c, ss)) ==> encapsulated(ek.spec_algorithm(), ek.spec_bytes(), final(log)@.last().bytes, c@, ss@),
    {
        let ghost (alg, pk) = (ek.spec_algorithm(), ek.spec_bytes());
        let kdf = |k: &[u8]| -> (out: Vec<u8>)
            requires
                k@.len() == alg.spec_ss_len(),
                exists|draw: Draw| #[trigger] draw.accepted() && k@ == alg.spec_encaps(pk, draw.bytes).1,
            ensures
                out@ == k@,
            { copy(k) };
        let r = #[verus_spec(with Tracked(log))] ek.encapsulate_with(kdf);
        assert(log@.drop_last() =~= old(log)@);
        match r {
            Ok((c, ss)) => Some((copy(c.as_ref()), ss)),
            Err(_) => None,
        }
    }

    /// C8.
    fn received(dk: DecapsulationKey, c: &[u8]) -> (r: Option<Vec<u8>>)
        ensures
            r is Some <==> c@.len() == dk.spec_algorithm().spec_ct_len(),
            r matches Some(ss) ==> {
                &&& ss@.len() == dk.spec_algorithm().spec_ss_len()
                &&& ss@ == dk.spec_algorithm().spec_decaps(c@, dk.spec_bytes())
            },
    {
        match dk.decapsulate(c) {
            Ok(ss) => Some(copy(ss.expose())),
            Err(_) => None,
        }
    }

    /// C8, with a closure that accepts the secret of a ciphertext of the right length alone.
    fn received_with(dk: DecapsulationKey, c: &[u8]) -> (r: Option<Vec<u8>>)
        ensures
            r is Some <==> c@.len() == dk.spec_algorithm().spec_ct_len(),
            r matches Some(ss) ==> {
                &&& ss@.len() == dk.spec_algorithm().spec_ss_len()
                &&& ss@ == dk.spec_algorithm().spec_decaps(c@, dk.spec_bytes())
            },
    {
        let ghost (alg, sk) = (dk.spec_algorithm(), dk.spec_bytes());
        let kdf = |k: &[u8]| -> (out: Vec<u8>)
            requires
                c@.len() == alg.spec_ct_len(),
                k@.len() == alg.spec_ss_len(),
                k@ == alg.spec_decaps(c@, sk),
            ensures
                out@ == k@,
            { copy(k) };
        match dk.decapsulate_with(c, kdf) {
            Ok(ss) => Some(ss),
            Err(_) => None,
        }
    }

    /// C9, from end to end: both parties hold the same secret unless the noise of the two draws
    /// leaves the margin.
    fn exchange(alg: &'static Algorithm, Tracked(log): Tracked<&mut Draws>) -> (r: Option<(Vec<u8>, Vec<u8>)>)
        ensures
            r is None ==> !final(log)@.last().accepted(),
            r matches Some((a, b)) ==> {
                let n = old(log)@.len() as int;
                let (seed, coins) = (final(log)@[n].bytes.take(alg.spec_seed_len() as int), final(log)@[n + 1].bytes);
                final(log)@.len() == n + 2 && (alg.spec_noise_in_margin(seed, coins) ==> a@ == b@)
            },
    {
        let Some(dk) = generated(alg, Tracked(log)) else { return None };
        let Some((c, a)) = sent(published(&dk), Tracked(log)) else { return None };
        let ghost seed = dk.spec_seed()->Some_0;
        let b = received(dk, c.as_slice()).unwrap();
        proof {
            let coins = log@.last().bytes;
            assert(log@[old(log)@.len() as int] == log@.drop_last().last());
            if alg.spec_noise_in_margin(seed, coins) {
                alg.lemma_correct(seed, coins);
            }
        }
        Some((a, b))
    }

    /// `ss` is the secret of an encapsulation to `pk` that gives `c`.
    spec fn opens(alg: Algorithm, pk: Seq<u8>, c: Seq<u8>, ss: Seq<u8>) -> bool {
        exists|coins: Seq<u8>| coins.len() == 112 && #[trigger] alg.spec_encaps(pk, coins) == (c, ss)
    }

    /// C10, for any key and any ciphertext of the right length.
    fn rejected(dk: DecapsulationKey, c: &[u8]) -> (ss: Vec<u8>)
        requires
            c@.len() == dk.spec_algorithm().spec_ct_len(),
        ensures
            ({
                let (alg, sk) = (dk.spec_algorithm(), dk.spec_bytes());
                opens(alg, alg.spec_public_part(sk), c@, ss@) || ss@ == alg.spec_rejection(sk, c@)
            }),
    {
        proof {
            dk.lemma_bytes();
            dk.spec_algorithm().lemma_accepts_only_encapsulations_for_key(dk.spec_bytes(), c@);
        }
        received(dk, c).unwrap()
    }

    /// C10, for the key of a seed.
    proof fn rejected_for_seed(alg: Algorithm, seed: Seq<u8>, c: Seq<u8>)
        requires
            seed.len() == alg.spec_seed_len(),
            c.len() == alg.spec_ct_len(),
        ensures
            ({
                let (pk, sk) = alg.spec_keygen(seed);
                opens(alg, pk, c, alg.spec_decaps(c, sk)) || alg.spec_decaps(c, sk) == alg.spec_rejection(seed, c)
            }),
    {
        alg.lemma_accepts_only_encapsulations(seed, c);
    }

    /// The key pair of a seed: the private key loads, and holds the public key and the same `s`.
    proof fn pair(alg: Algorithm, seed: Seq<u8>, c: Seq<u8>)
        requires
            seed.len() == alg.spec_seed_len(),
        ensures
            ({
                let (pk, sk) = alg.spec_keygen(seed);
                &&& alg.spec_is_loadable(sk)
                &&& alg.spec_public_part(sk) == pk
                &&& alg.spec_rejection(sk, c) == alg.spec_rejection(seed, c)
            }),
    {
        alg.lemma_key_loads(seed);
    }

    /// At n = 640, two keys that load and agree in bytes 16 to 9631 agree in their last 16 bytes.
    proof fn layout(alg: Algorithm, a: Seq<u8>, b: Seq<u8>)
        requires
            alg.spec_n() == 640,
            alg.spec_is_loadable(a),
            alg.spec_is_loadable(b),
        ensures
            alg.spec_public_part(a) == a.subrange(16, 9632),
            a.subrange(16, 9632) == b.subrange(16, 9632) ==> a.skip(19872) == b.skip(19872),
    {
        alg.lemma_lengths();
        alg.lemma_layout(a, b);
        alg.lemma_layout(b, a);
    }

    }
}

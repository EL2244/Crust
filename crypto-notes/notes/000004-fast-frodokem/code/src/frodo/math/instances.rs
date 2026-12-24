//! The lemmas on the margin at `n = 640`, with the lengths and the margin as numbers.

use super::super::params::Level;
use super::super::params::ParamSet;
use super::super::spec::kem::*;
use super::super::spec::*;
use super::correct::*;
use super::encrypt::derive;
use super::inverse::*;
use super::params::lemma_params;
use vstd::arithmetic::power2::lemma2_to64;
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// Entry `[i,j]` of the noise, for the key of `seed` and the encapsulation of `u` and `salt`.
spec fn noise_at(p: Params, seed: Seq<u8>, u: Seq<u8>, salt: Seq<u8>, i: int, j: int) -> int {
    let hash = shake(p, keygen(p, seed).0, 128);
    error(p, cut(cut(seed, 16).1, 32).0, cut(derive(p, hash, u, salt), 32).0, i, j)
}

/// Noise from -4096 to 4095 gives the encapsulated secret.
proof fn lemma_inside(set: ParamSet, seed: Seq<u8>, u: Seq<u8>, salt: Seq<u8>)
    requires
        set.level == Level::N640 && !set.ephemeral,
        seed.len() == 64 && u.len() == 16 && salt.len() == 32,
        forall|i: int, j: int| 0 <= i < 8 && 0 <= j < 8 ==> -4096 <= #[trigger] noise_at(params(set), seed, u, salt, i, j) < 4096,
    ensures
        ({
            let (pk, sk) = keygen(params(set), seed);
            decaps(params(set), encaps(params(set), pk, u, salt).0, sk) == encaps(params(set), pk, u, salt).1
        }),
{
    let p = params(set);
    let (key, coins) = (cut(cut(seed, 16).1, 32).0, cut(derive(p, shake(p, keygen(p, seed).0, 128), u, salt), 32).0);
    lemma_params(set);
    lemma2_to64();
    assert forall|i: int, j: int| 0 <= i < 8 && 0 <= j < 8 implies in_margin(p, #[trigger] error(p, key, coins, i, j)) by {
        let x = noise_at(p, seed, u, salt, i, j);
        assert(x == error(p, key, coins, i, j) && x * pow2(p.b + 1) == x * 8);
    }
    lemma_correct_for_seed(set, seed, u, salt);
}

/// An entry of -4097 or 4096, at any place, gives the secret of a rejection, unless another `u` gives
/// the same ciphertext.
proof fn lemma_outside(set: ParamSet, seed: Seq<u8>, u: Seq<u8>, salt: Seq<u8>, i: int, j: int)
    requires
        set.level == Level::N640 && !set.ephemeral,
        seed.len() == 64 && u.len() == 16 && salt.len() == 32,
        0 <= i <= 7 && 0 <= j <= 7,
        noise_at(params(set), seed, u, salt, i, j) == -4097 || noise_at(params(set), seed, u, salt, i, j) == 4096,
        forall|other: Seq<u8>| other.len() == 16 && other != u ==> #[trigger] encaps(params(set), keygen(params(set), seed).0, other, salt).0
            != encaps(params(set), keygen(params(set), seed).0, u, salt).0,
    ensures
        ({
            let (pk, sk) = keygen(params(set), seed);
            let c = encaps(params(set), pk, u, salt).0;
            decaps(params(set), c, sk) == shake(params(set), c + seed.take(16), 128)
        }),
{
    let p = params(set);
    lemma_params(set);
    lemma2_to64();
    assert(centered(p, -4097) == -4097 && centered(p, 4096) == 4096);
    lemma_fails_outside_margin(set, seed, u, salt, i, j);
}

} // verus!

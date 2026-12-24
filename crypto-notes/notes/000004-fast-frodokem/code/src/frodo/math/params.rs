//! The numbers of each parameter set.

use super::super::params::Level;
use super::super::params::ParamSet;
use super::super::spec::kem::*;
use super::super::spec::kernels::word;
use super::super::spec::*;
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

/// The rate of `SHAKE` in bytes.
pub(crate) open spec fn rate(set: ParamSet) -> nat {
    if params(set).shake_is_128 { 168 } else { 136 }
}

/// Bytes of the whole blocks that hold the noise of encryption.
pub(crate) open spec fn noise_len(set: ParamSet) -> int {
    column(set.level, 123int * 168, 231int * 136, 318int * 136)
}

/// `table` holds `T_X(0)` to `T_X(d - 1)`, then 32767.
pub(crate) open spec fn is_table(set: ParamSet, table: Seq<u8>) -> bool {
    &&& table.len() == 24
    &&& forall|i: int| 0 <= i < 12 ==> #[trigger] word(table, i) == if i < params(set).d { params(set).t_x[i] } else { 32767 }
    &&& forall|i: int| 0 <= i < 12 ==> #[trigger] word(table, i) <= 32767
}

/// `q`, `2^B`, and the key and ciphertext sizes of Table 6 with their packed parts.
pub(crate) proof fn lemma_params(set: ParamSet)
    ensures
        q(params(set)) == column(set.level, 32768int, 65536, 65536),
        pow2(params(set).b) == column(set.level, 4nat, 8, 16),
        packed_len(params(set)) == column(set.level, 9600nat, 15616, 21504),
        c2_len(params(set)) == column(set.level, 120nat, 128, 128),
        pk_len(params(set)) == column(set.level, 9616nat, 15632, 21520),
        sk_len(params(set)) == column(set.level, 19888nat, 31296, 43088),
        ct_len(params(set)) == if set.ephemeral {
            column(set.level, 9720nat, 15744, 21632)
        } else {
            column(set.level, 9752nat, 15792, 21696)
        },
{
    lemma2_to64();
    match set.level {
        Level::N640 => {
            assert(15nat * 640 * 8 / 8 == 9600 && 15nat * 8 * 8 / 8 == 120 && 2nat * 8 * 640 == 10240) by (compute);
        },
        Level::N976 => {
            assert(16nat * 976 * 8 / 8 == 15616 && 16nat * 8 * 8 / 8 == 128 && 2nat * 8 * 976 == 15616) by (compute);
        },
        Level::N1344 => {
            assert(16nat * 1344 * 8 / 8 == 21504 && 16nat * 8 * 8 / 8 == 128 && 2nat * 8 * 1344 == 21504) by (compute);
        },
    }
}

/// Products and remainders of the sizes.
pub(crate) proof fn lemma_sizes(set: ParamSet)
    ensures
        ({
            let p = params(set);
            &&& 8 * packed_len(p) == p.log_q * (8 * p.n)
            &&& 8 * packed_len(p) == p.log_q * (p.n * 8)
            &&& 8 * packed_len(p) == p.log_q * p.n * 8
            &&& 8 * c2_len(p) == p.log_q * (8 * 8)
            &&& p.n * 8 == 8 * p.n
            &&& 2 * p.n_hat * p.n == 16 * p.n
            &&& p.n % 16 == 0
            &&& ct_len(p) as int % rate(set) as int + p.len_sec / 8 < rate(set)
            &&& (pk_len(p) as int % rate(set) as int) < rate(set)
        }),
{
    lemma_params(set);
    match set.level {
        Level::N640 => {
            assert(15nat * (8 * 640) == 76800 && 15nat * (640 * 8) == 76800 && 15nat * 640 * 8 == 76800 && 15nat * (8 * 8) == 960
                && 2nat * 8 * 640 == 16 * 640 && 9720int % 168 == 144 && 9752int % 168 == 8 && 9616int % 168 == 40) by (compute);
        },
        Level::N976 => {
            assert(16nat * (8 * 976) == 124928 && 16nat * (976 * 8) == 124928 && 16nat * 976 * 8 == 124928 && 16nat * (8 * 8) == 1024
                && 2nat * 8 * 976 == 16 * 976 && 15744int % 136 == 104 && 15792int % 136 == 16 && 15632int % 136 == 128) by (compute);
        },
        Level::N1344 => {
            assert(16nat * (8 * 1344) == 172032 && 16nat * (1344 * 8) == 172032 && 16nat * 1344 * 8 == 172032 && 16nat * (8 * 8) == 1024
                && 2nat * 8 * 1344 == 16 * 1344 && 21632int % 136 == 8 && 21696int % 136 == 72 && 21520int % 136 == 32) by (compute);
        },
    }
}

} // verus!

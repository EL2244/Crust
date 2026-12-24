//! The AES-128 key schedule of `seedA`. The seed is public, so the S-box is a table.

#[cfg(verus_keep_ghost)]
use crate::aes::portable::lemma_first_word;
#[cfg(verus_keep_ghost)]
use crate::aes::portable::lemma_is_the_inverse;
#[cfg(verus_keep_ghost)]
use crate::aes::portable::lemma_key_byte;
#[cfg(verus_keep_ghost)]
use crate::aes::portable::lemma_next_byte;
#[cfg(verus_keep_ghost)]
use crate::aes::portable::lemma_schedule;
#[cfg(verus_keep_ghost)]
use crate::aes::portable::word_byte;
#[cfg(verus_keep_ghost)]
use crate::aes::spec::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Bytes of a key schedule.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(crate) const SCHEDULE_LEN: usize = 176;

/// FIPS 197, Table 4.
#[cfg_attr(verus_keep_ghost, verus_spec)]
#[rustfmt::skip]
const SBOX: [u8; 256] = [
    0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
    0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
    0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
    0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
    0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
    0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
    0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
    0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
    0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
    0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
    0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
    0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
    0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
    0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
    0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
    0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16,
];

#[cfg(verus_keep_ghost)]
verus! {

/// The byte that the affine map of FIPS 197 section 5.1.1 takes to `s`.
spec fn affine_inverse(s: u8) -> u8 {
    ((s << 1u8) | (s >> 7u8)) ^ ((s << 3u8) | (s >> 5u8)) ^ ((s << 6u8) | (s >> 2u8)) ^ 0x05u8
}

/// Entry `b` of the table comes from an inverse of `b`.
#[verifier::opaque]
spec fn entry_inverts(b: u8) -> bool {
    let c = affine_inverse(SBOX@[b as int]);
    if b == 0 { c == 0 } else { product(b, c) == 1 }
}

/// [`entry_inverts`] for the `n` entries from `from` on.
spec fn entries_invert(from: nat, n: nat) -> bool
    decreases n,
{
    n == 0 || (entry_inverts((from + n - 1) as u8) && entries_invert(from, (n - 1) as nat))
}

proof fn lemma_entries_invert(from: nat, n: nat, b: u8)
    requires
        entries_invert(from, n),
        from <= b < from + n,
    ensures
        entry_inverts(b),
    decreases n,
{
    if b < from + n - 1 {
        lemma_entries_invert(from, (n - 1) as nat, b);
    }
}

/// The table is the S-box.
proof fn lemma_table(b: u8)
    ensures
        SBOX@[b as int] == sbox(b),
{
    assert(entries_invert(0, 256)) by (compute_only);
    lemma_entries_invert(0, 256, b);
    let s = SBOX@[b as int];
    let c = affine_inverse(s);
    assert(if b == 0 { c == 0 } else { is_inverse(b, c) }) by {
        reveal(entry_inverts);
        reveal(gf_mul);
    }
    lemma_is_the_inverse(b, c);
    assert(affine(c) == s) by (bit_vector)
        requires
            c == ((s << 1u8) | (s >> 7u8)) ^ ((s << 3u8) | (s >> 5u8)) ^ ((s << 6u8) | (s >> 2u8)) ^ 0x05u8,
    ;
    reveal(sbox);
}

} // verus!

/// `SBox(b)`, read from memory at an address that depends on `b`.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == sbox(b)))]
#[inline(always)]
fn sub_public_byte(b: u8) -> u8 {
    proof! {
        lemma_table(b);
    }
    SBOX[usize::from(b)]
}

/// Four loaded bytes that become addresses, behind one fence.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (a, b, c, d)))]
#[inline(always)]
fn fenced(a: u8, b: u8, c: u8, d: u8) -> (u8, u8, u8, u8) {
    let (a8, b8, c8, d8) = (u64::from(a), u64::from(b), u64::from(c), u64::from(d));
    let w = crate::ct::fenced_u64(a8 | (b8 << 8) | (c8 << 16) | (d8 << 24));
    proof! {
        assert(w & 0xff == a8 && (w >> 8u64) & 0xff == b8 && (w >> 16u64) & 0xff == c8 && (w >> 24u64) & 0xff == d8) by (bit_vector)
            requires
                a8 < 256 && b8 < 256 && c8 < 256 && d8 < 256,
                w == a8 | (b8 << 8u64) | (c8 << 16u64) | (d8 << 24u64),
        ;
    }
    ((w & 0xff) as u8, ((w >> 8) & 0xff) as u8, ((w >> 16) & 0xff) as u8, ((w >> 24) & 0xff) as u8)
}

/// `schedule := KeyExpansion(key)`. The memory that this reads depends on `key`, which must be
/// public.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(schedule)@ == schedule_128(key@),
))]
pub(crate) fn expand_public_key(key: &[u8; 16], schedule: &mut [u8; SCHEDULE_LEN]) {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= 16,
            forall|j: int| 0 <= j < i ==> #[trigger] schedule@[j] == key@[j],
        decreases 16 - i,
    ))]
    while i < 16 {
        schedule[i] = key[i];
        i += 1;
    }
    proof! {
        assert forall|j: int| 0 <= j < 16 implies #[trigger] schedule@[j] == word_byte(key@, j) by {
            lemma_key_byte(key@, j);
        }
    }
    proof_decl! {
        let ghost mut r = 1int;
    }
    let mut rc = 1u8;
    let mut at = 16;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= r <= 11,
            at == 16 * r,
            rc == x_pow((r - 1) as nat),
            forall|j: int| 0 <= j < at ==> #[trigger] schedule@[j] == word_byte(key@, j),
        decreases 176 - at,
    ))]
    while at < SCHEDULE_LEN {
        proof_decl! {
            let ghost before = schedule@;
        }
        let (a, b, c, d) = fenced(schedule[at - 3], schedule[at - 2], schedule[at - 1], schedule[at - 4]);
        schedule[at] = schedule[at - 16] ^ (sub_public_byte(a) ^ rc);
        schedule[at + 1] = schedule[at - 15] ^ sub_public_byte(b);
        schedule[at + 2] = schedule[at - 14] ^ sub_public_byte(c);
        schedule[at + 3] = schedule[at - 13] ^ sub_public_byte(d);
        proof! {
            lemma_first_word(key@, r, before, schedule@, rc);
        }
        let mut k = 4;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                4 <= k <= 16,
                1 <= r <= 10,
                at == 16 * r,
                forall|j: int| 0 <= j < at + k ==> #[trigger] schedule@[j] == word_byte(key@, j),
            decreases 16 - k,
        ))]
        while k < 16 {
            proof_decl! {
                let ghost mid = schedule@;
            }
            schedule[at + k] = schedule[at + k - 16] ^ schedule[at + k - 4];
            proof! {
                assert((at + k) / 4 == 4 * r + k / 4 && 1 <= k / 4 <= 3);
                lemma_next_byte(key@, (at + k) as int);
                assert(forall|t: int| 0 <= t < at + k ==> #[trigger] schedule@[t] == mid[t]);
            }
            k += 1;
        }
        proof! {
            r = r + 1;
        }
        rc = (rc << 1) ^ (if rc & 0x80 == 0 { 0 } else { 0x1b });
        at += 16;
    }
    proof! {
        lemma_schedule(key@, schedule@);
    }
}

//! Packing and encoding (sections 6.3 and 6.4 of the draft), adding and comparing of matrices. A
//! word is an entry of 16 bits, two bytes in little-endian order.
//!
//! Every loop bound, index and shift count here follows from the parameter set and the lengths.

#[cfg(verus_keep_ghost)]
use super::math::adding::*;
#[cfg(verus_keep_ghost)]
use super::math::message::*;
#[cfg(verus_keep_ghost)]
use super::math::packing::*;
#[cfg(verus_keep_ghost)]
use super::math::params::*;
#[cfg(verus_keep_ghost)]
use super::math::support::*;
#[cfg(verus_keep_ghost)]
use super::math::words::*;
use super::params::Level;
use super::params::ParamSet;
#[cfg(verus_keep_ghost)]
use super::spec;
#[cfg(verus_keep_ghost)]
use super::spec::kernels::word;
#[cfg(verus_keep_ghost)]
use super::spec::params;
use crate::ct::value_barrier_u64;
#[cfg(verus_keep_ghost)]
use crate::std_specs::be64_at;
#[cfg(verus_keep_ghost)]
use crate::std_specs::be64_byte;
#[cfg(verus_keep_ghost)]
use crate::std_specs::lemma_be64_round_trip;
use crate::sha3::load_le64;
#[cfg(verus_keep_ghost)]
use crate::sha3::spec::le64_at;
use crate::sha3::store_le64;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The low 15 bits of each 32-bit half.
#[cfg_attr(verus_keep_ghost, verus_spec)]
const LOW15: u64 = 0x0000_7fff_0000_7fff;
/// The low 16 bits of each 32-bit half.
#[cfg_attr(verus_keep_ghost, verus_spec)]
const LOW16: u64 = 0x0000_ffff_0000_ffff;
/// The low byte of each 16-bit quarter.
#[cfg_attr(verus_keep_ghost, verus_spec)]
const LOW8: u64 = 0x00ff_00ff_00ff_00ff;
/// The top bit of each 16-bit quarter.
#[cfg_attr(verus_keep_ghost, verus_spec)]
const SIGNS: u64 = 0x8000_8000_8000_8000;

/// Word `i` of `m`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        2 * i + 2 <= m@.len(),
    ensures
        r == word(m@, i as int),
        r < 0x1_0000,
))]
#[inline(always)]
fn get(m: &[u8], i: usize) -> u32 {
    proof! {
        assert(m@.len() == m.len());
    }
    u32::from(m[2 * i]) + 256 * u32::from(m[2 * i + 1])
}

/// A check of lengths before a loop lets the compiler drop the bounds checks in it, and with them
/// the words that it would reload from the stack.
#[cfg_attr(verus_keep_ghost, verus_spec(requires false))]
#[inline(always)]
fn refuse() -> ! {
    crate::error::refuse("frodo::codec", "a length is out of range")
}

/// Copies `from` to `to` with the two bytes of each word exchanged, 32 bytes at a time so that the
/// compiler can vectorize the copy.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(to)@.len() == from@.len(),
        from@.len() % 32 == 0,
    ensures
        final(to)@.len() == from@.len(),
        forall|i: int| 0 <= i < from@.len() / 2 ==> #[trigger] final(to)@[2 * i] == from@[2 * i + 1] && final(to)@[2 * i + 1] == from@[2 * i],
))]
fn swap_bytes(to: &mut [u8], from: &[u8]) {
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= from.len(),
            at % 32 == 0,
            from@.len() % 32 == 0,
            to@.len() == from@.len(),
            forall|i: int| 0 <= i < at / 2 ==> #[trigger] swapped(to@, from@, i),
        decreases from.len() - at,
    ))]
    while at < from.len() {
        proof_decl! {
            let ghost before = to@;
        }
        let (_, x) = from.split_at(at);
        let (x, _) = x.split_at(32);
        let (_, y) = to.split_at_mut(at);
        let (y, _) = y.split_at_mut(32);
        swap_block(y, x);
        proof! {
            assert forall|i: int| 0 <= i < (at + 32) / 2 implies #[trigger] swapped(to@, from@, i) by {
                if i < at / 2 {
                    assert(swapped(before, from@, i));
                } else {
                    assert(swapped(y@, x@, i - at / 2));
                }
            }
        }
        at += 32;
    }
    proof! {
        assert forall|i: int| 0 <= i < from@.len() / 2 implies #[trigger] to@[2 * i] == from@[2 * i + 1] && to@[2 * i + 1] == from@[2 * i] by {
            assert(swapped(to@, from@, i));
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// Word `i` of `y` is word `i` of `x` with its bytes exchanged.
spec fn swapped(y: Seq<u8>, x: Seq<u8>, i: int) -> bool {
    y[2 * i] == x[2 * i + 1] && y[2 * i + 1] == x[2 * i]
}

} // verus!

/// [`swap_bytes`] on 32 bytes.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(y)@.len() == 32,
        x@.len() == 32,
    ensures
        final(y)@.len() == 32,
        forall|i: int| 0 <= i < 16 ==> #[trigger] swapped(final(y)@, x@, i),
))]
#[inline(always)]
fn swap_block(y: &mut [u8], x: &[u8]) {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= 16,
            y@.len() == 32,
            x@.len() == 32,
            forall|t: int| 0 <= t < i ==> #[trigger] swapped(y@, x@, t),
        decreases 16 - i,
    ))]
    while i < 16 {
        proof_decl! {
            let ghost before = y@;
        }
        y[2 * i] = x[2 * i + 1];
        y[2 * i + 1] = x[2 * i];
        proof! {
            assert forall|t: int| 0 <= t < i + 1 implies #[trigger] swapped(y@, x@, t) by {
                if t < i {
                    assert(swapped(before, x@, t));
                }
            }
        }
        i += 1;
    }
}

/// The low 15 bits of the four words of `x`, joined with the first word at the top.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r < 0x1000_0000_0000_0000,
        forall|l: int| 0 <= l < 4 ==> #[trigger] part15(r, l) == quarter(x, l) % 0x8000,
))]
#[inline(always)]
const fn join15(x: u64) -> u64 {
    let t = ((x & LOW15) << 15) | ((x >> 16) & LOW15);
    let r = ((t & 0x3fff_ffff) << 30) | (t >> 32);
    proof! {
        assert(r < 0x1000_0000_0000_0000 && (r >> 45u64) & 0x7fff == ((x >> 0u64) & 0xffff) % 0x8000
            && (r >> 30u64) & 0x7fff == ((x >> 16u64) & 0xffff) % 0x8000
            && (r >> 15u64) & 0x7fff == ((x >> 32u64) & 0xffff) % 0x8000
            && (r >> 0u64) & 0x7fff == ((x >> 48u64) & 0xffff) % 0x8000) by (bit_vector)
            requires
                t == ((x & 0x0000_7fff_0000_7fff) << 15u64) | ((x >> 16u64) & 0x0000_7fff_0000_7fff),
                r == ((t & 0x3fff_ffff) << 30u64) | (t >> 32u64),
        ;
        assert forall|l: int| 0 <= l < 4 implies #[trigger] part15(r, l) == quarter(x, l) % 0x8000 by {
            assert(l == 0 || l == 1 || l == 2 || l == 3);
        }
    }
    r
}

/// The four 15-bit fields of `r`, from the top, as words.
#[cfg_attr(verus_keep_ghost, verus_spec(x =>
    requires
        r < 0x1000_0000_0000_0000,
    ensures
        forall|l: int| 0 <= l < 4 ==> #[trigger] quarter(x, l) == part15(r, l),
))]
#[inline(always)]
const fn split15(r: u64) -> u64 {
    let t = (r >> 30) | ((r & 0x3fff_ffff) << 32);
    let x = ((t >> 15) & LOW15) | ((t & LOW15) << 16);
    proof! {
        assert(r < 0x1000_0000_0000_0000 ==> (x >> 0u64) & 0xffff == (r >> 45u64) & 0x7fff && (x >> 16u64) & 0xffff == (r >> 30u64) & 0x7fff
            && (x >> 32u64) & 0xffff == (r >> 15u64) & 0x7fff && (x >> 48u64) & 0xffff == (r >> 0u64) & 0x7fff) by (bit_vector)
            requires
                t == (r >> 30u64) | ((r & 0x3fff_ffff) << 32u64),
                x == ((t >> 15u64) & 0x0000_7fff_0000_7fff) | ((t & 0x0000_7fff_0000_7fff) << 16u64),
        ;
        assert forall|l: int| 0 <= l < 4 implies #[trigger] quarter(x, l) == part15(r, l) by {
            assert(l == 0 || l == 1 || l == 2 || l == 3);
        }
    }
    x
}

/// The four words of `x`, each with its bytes exchanged.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        forall|l: int| 0 <= l < 4 ==> #[trigger] quarter(r, l) == 256 * (quarter(x, l) % 256) + quarter(x, l) / 256,
))]
#[inline(always)]
const fn swap4(x: u64) -> u64 {
    let r = ((x & LOW8) << 8) | ((x >> 8) & LOW8);
    proof! {
        assert forall|l: int| 0 <= l < 4 implies #[trigger] quarter(r, l) == 256 * (quarter(x, l) % 256) + quarter(x, l) / 256 by {
            let s = (16 * l) as u64;
            let (a, b) = (quarter(r, l), quarter(x, l));
            assert(a == 256 * (b % 256) + b / 256) by (bit_vector)
                requires
                    s == 0 || s == 16 || s == 32 || s == 48,
                    r == ((x & 0x00ff_00ff_00ff_00ff) << 8u64) | ((x >> 8u64) & 0x00ff_00ff_00ff_00ff),
                    a == (r >> s) & 0xffff,
                    b == (x >> s) & 0xffff,
            ;
        }
    }
    r
}

/// The bytes of `x` in the other order.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        forall|k: int| 0 <= k < 8 ==> ((r >> ((8 * k) as u64)) & 0xff) as u8 == #[trigger] be64_byte(x, k),
        r == reversed(x),
))]
#[inline(always)]
const fn reverse_bytes(x: u64) -> u64 {
    proof! {
        lemma_reversed_bytes(x);
    }
    (x << 56)
        | ((x & 0xff00) << 40)
        | ((x & 0xff_0000) << 24)
        | ((x & 0xff00_0000) << 8)
        | ((x >> 8) & 0xff00_0000)
        | ((x >> 24) & 0xff_0000)
        | ((x >> 40) & 0xff00)
        | (x >> 56)
}

/// The big-endian value at `m[at..at + 8]`. The barrier keeps the compiler from splitting the load
/// into bytes again.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        at + 8 <= m.len(),
    ensures
        r == be64_at(m@, at as int),
))]
#[inline(always)]
fn load_be64(m: &[u8], at: usize) -> u64 {
    proof! {
        lemma_reversed_load(m@, at as int);
    }
    value_barrier_u64(reverse_bytes(load_le64(m, at)))
}

/// Stores `v` at `m[at..at + 8]` in big-endian order, as one store.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        at + 8 <= old(m).len(),
    ensures
        final(m)@.len() == old(m)@.len(),
        forall|j: int| at <= j < at + 8 ==> #[trigger] final(m)@[j] == be64_byte(v, j - at),
        forall|j: int| 0 <= j < old(m)@.len() && !(at <= j < at + 8) ==> #[trigger] final(m)@[j] == old(m)@[j],
))]
#[inline(always)]
fn store_be64(m: &mut [u8], at: usize, v: u64) {
    store_le64(m, at, reverse_bytes(value_barrier_u64(v)));
}

/// Entries `8 g` to `8 g + 7` of `o`, which packs them at `d` bits each, as four words to a `u64`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        d == 15 || d == 16,
        d == 15 ==> 15 * g + 15 <= o@.len(),
        d == 16 ==> 16 * g + 16 <= o@.len(),
    ensures
        forall|l: int| 0 <= l < 4 ==> #[trigger] quarter(r.0, l) == field(d as nat, o@, 8 * g + l),
        forall|l: int| 0 <= l < 4 ==> #[trigger] quarter(r.1, l) == field(d as nat, o@, 8 * g + 4 + l),
))]
#[inline(always)]
fn unpack_group(d: usize, o: &[u8], g: usize) -> (u64, u64) {
    proof! {
        assert(o@.len() == o.len());
    }
    if d == 15 {
        let (_, w) = o.split_at(15 * g);
        let (w, _) = w.split_at(15);
        let (x, y) = (load_be64(w, 0), load_be64(w, 7));
        let (high, low) = (x >> 4, y & 0x0fff_ffff_ffff_ffff);
        proof! {
            assert(high < 0x1000_0000_0000_0000 && low < 0x1000_0000_0000_0000) by (bit_vector)
                requires
                    high == x >> 4u64,
                    low == y & 0x0fff_ffff_ffff_ffff,
            ;
            assert(x == be64_at(o@, 15 * g) && y == be64_at(o@, 15 * g + 7));
            lemma_group15(o@, g as int, high, low);
        }
        (split15(high), split15(low))
    } else {
        let (_, w) = o.split_at(16 * g);
        let (w, _) = w.split_at(16);
        let (x, y) = (load_le64(w, 0), load_le64(w, 8));
        let r = (swap4(x), swap4(y));
        proof! {
            assert(x == le64_at(o@, 16 * g) && y == le64_at(o@, 16 * g + 8));
            lemma_group16(o@, 8 * g, x, r.0);
            lemma_group16(o@, 8 * g + 4, y, r.1);
        }
        r
    }
}

/// Packs the low 15 bits of eight words into 15 bytes.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(y)@.len() == 15,
        x@.len() == 16,
    ensures
        final(y)@.len() == 15,
        forall|l: int| 0 <= l < 4 ==> #[trigger] part15(be64_at(final(y)@, 0) >> 4u64, l) == word(x@, l) % 0x8000,
        forall|l: int| 0 <= l < 4 ==> #[trigger] part15(be64_at(final(y)@, 7) & 0x0fff_ffff_ffff_ffff, l) == word(x@, 4 + l) % 0x8000,
))]
#[inline(always)]
fn pack_group15(y: &mut [u8], x: &[u8]) {
    let high = join15(value_barrier_u64(load_le64(x, 0)));
    let low = join15(value_barrier_u64(load_le64(x, 8)));
    // Bytes 0 to 7 and bytes 7 to 14 of the 120 bits; both give byte 7 the same value.
    let (front, back) = ((high << 4) | (low >> 56), (high << 60) | low);
    store_be64(y, 0, front);
    proof_decl! {
        let ghost between = y@;
    }
    store_be64(y, 7, back);
    proof! {
        assert(front >> 4u64 == high && back & 0x0fff_ffff_ffff_ffff == low && (back >> 56u64) as u8 == (front & 0xff) as u8) by (bit_vector)
            requires
                high < 0x1000_0000_0000_0000,
                low < 0x1000_0000_0000_0000,
                front == (high << 4u64) | (low >> 56u64),
                back == (high << 60u64) | low,
        ;
        assert forall|k: int| 0 <= k < 7 implies #[trigger] y@[k] == be64_byte(front, k) by {
            assert(y@[k] == between[k]);
        }
        assert forall|k: int| 7 <= k < 15 implies #[trigger] y@[k] == be64_byte(back, k - 7) by {}
        lemma_be64_round_trip(front, y@, 0);
        lemma_be64_round_trip(back, y@, 7);
        lemma_quarters(x@, 0);
        lemma_quarters(x@, 4);
        assert forall|l: int| 0 <= l < 4 implies #[trigger] part15(high, l) == word(x@, l) % 0x8000 by {
            assert(quarter(le64_at(x@, 2 * 0int), l) == word(x@, 0 + l));
        }
        assert forall|l: int| 0 <= l < 4 implies #[trigger] part15(low, l) == word(x@, 4 + l) % 0x8000 by {
            assert(quarter(le64_at(x@, 2 * 4int), l) == word(x@, 4 + l));
        }
    }
}

/// `out := Pack(C, n1, n2)` for the matrix `C` in `words`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    with Ghost(n1): Ghost<nat>, Ghost(n2): Ghost<nat>
    requires
        words@.len() == 2 * (n1 * n2),
        (n1 * n2) % 16 == 0,
        8 * old(out)@.len() == params(set).log_q * (n1 * n2),
    ensures
        final(out)@.len() == old(out)@.len(),
        final(out)@ == spec::codec::pack(params(set), mat(params(set), words@, n1, n2), n1, n2),
        holds_fields(params(set), words@, final(out)@, (n1 * n2) as int),
))]
pub(crate) fn pack(set: ParamSet, out: &mut [u8], words: &[u8]) {
    proof! {
        lemma_params(set);
        lemma_width(set, n1 * n2);
    }
    match set.level {
        Level::N640 => {
            let groups = words.len() / 16;
            let mut g = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    g <= groups,
                    16 * groups == words.len(),
                    15 * groups == out@.len(),
                    forall|e: int| 0 <= e < 8 * g ==> #[trigger] word(words@, e) % 0x8000 == field(15, out@, e),
                decreases groups - g,
            ))]
            while g < groups {
                proof_decl! {
                    let ghost before = out@;
                }
                let (_, x) = words.split_at(16 * g);
                let (x, _) = x.split_at(16);
                let (_, y) = out.split_at_mut(15 * g);
                let (y, _) = y.split_at_mut(15);
                pack_group15(y, x);
                proof! {
                    let (high, low) = (be64_at(y@, 0) >> 4u64, be64_at(y@, 7) & 0x0fff_ffff_ffff_ffff);
                    assert(be64_at(y@, 0) == be64_at(out@, 15 * g) && be64_at(y@, 7) == be64_at(out@, 15 * g + 7));
                    lemma_group15(out@, g as int, high, low);
                    lemma_earlier_groups15(before, out@, g as int);
                    assert forall|e: int| 0 <= e < 8 * g + 8 implies #[trigger] word(words@, e) % 0x8000 == field(15, out@, e) by {
                        let l = e - 8 * g;
                        if 0 <= l < 4 {
                            assert(part15(high, l) == word(x@, l) % 0x8000);
                        } else if 4 <= l {
                            assert(part15(low, l - 4) == word(x@, 4 + (l - 4)) % 0x8000);
                        }
                    }
                }
                g += 1;
            }
        }
        Level::N976 | Level::N1344 => {
            swap_bytes(out, words);
            proof! {
                assert forall|i: int| 0 <= i < n1 * n2 implies #[trigger] word(words@, i) == 256 * out@[2 * i] + out@[2 * i + 1] by {
                    assert(out@[2 * i] == words@[2 * i + 1]);
                }
                lemma_swapped(params(set), words@, out@, (n1 * n2) as int);
            }
        }
    }
    proof! {
        lemma_holds_fields(params(set), words@, out@, n1, n2);
    }
}

/// Stores the four words of `x`, then the four of `y`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(w)@.len() == 16,
    ensures
        final(w)@.len() == 16,
        forall|l: int| 0 <= l < 4 ==> word(final(w)@, l) == #[trigger] quarter(x, l),
        forall|l: int| 0 <= l < 4 ==> word(final(w)@, 4 + l) == #[trigger] quarter(y, l),
))]
#[inline(always)]
fn store_group(w: &mut [u8], x: u64, y: u64) {
    store_le64(w, 0, value_barrier_u64(x));
    proof_decl! {
        let ghost between = w@;
    }
    store_le64(w, 8, value_barrier_u64(y));
    proof! {
        lemma_stored(old(w)@, between, 0, x);
        lemma_stored(between, w@, 4, y);
        assert forall|l: int| 0 <= l < 4 implies word(w@, l) == #[trigger] quarter(x, l) by {
            assert(word(between, l) == quarter(x, l - 0));
        }
        assert forall|l: int| 0 <= l < 4 implies word(w@, 4 + l) == #[trigger] quarter(y, l) by {
            assert(word(w@, 4 + l) == quarter(y, 4 + l - 4));
        }
    }
}

/// `words := Unpack(o, n1, n2)`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    with Ghost(n1): Ghost<nat>, Ghost(n2): Ghost<nat>
    requires
        old(words)@.len() == 2 * (n1 * n2),
        (n1 * n2) % 16 == 0,
        8 * o@.len() == params(set).log_q * (n1 * n2),
    ensures
        final(words)@.len() == old(words)@.len(),
        mat(params(set), final(words)@, n1, n2) == spec::codec::unpack(params(set), o@, n1, n2),
))]
pub(crate) fn unpack(set: ParamSet, words: &mut [u8], o: &[u8]) {
    proof! {
        lemma_params(set);
        lemma_width(set, n1 * n2);
    }
    match set.level {
        Level::N640 => {
            let groups = words.len() / 16;
            let mut g = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    g <= groups,
                    16 * groups == words.len(),
                    15 * groups == o@.len(),
                    forall|e: int| 0 <= e < 8 * g ==> #[trigger] word(words@, e) == field(15, o@, e),
                decreases groups - g,
            ))]
            while g < groups {
                let (x, y) = unpack_group(15, o, g);
                proof_decl! {
                    let ghost before = words@;
                }
                let (_, w) = words.split_at_mut(16 * g);
                let (w, _) = w.split_at_mut(16);
                store_group(w, x, y);
                proof! {
                    assert forall|e: int| 0 <= e < 8 * g + 8 implies #[trigger] word(words@, e) == field(15, o@, e) by {
                        let l = e - 8 * g;
                        if l < 0 {
                            assert(word(words@, e) == word(before, e));
                        } else if l < 4 {
                            assert(word(w@, l) == quarter(x, l));
                        } else {
                            assert(word(w@, 4 + (l - 4)) == quarter(y, l - 4));
                        }
                    }
                }
                g += 1;
            }
            proof! {
                assert forall|e: int| 0 <= e < n1 * n2 implies #[trigger] word(words@, e) % spec::q(params(set)) == field(15, o@, e) by {
                    lemma_field_bound(15, o@, e);
                }
            }
        }
        Level::N976 | Level::N1344 => {
            swap_bytes(words, o);
            proof! {
                assert forall|i: int| 0 <= i < n1 * n2 implies #[trigger] word(words@, i) == 256 * o@[2 * i] + o@[2 * i + 1] by {
                    assert(words@[2 * i] == o@[2 * i + 1]);
                }
                lemma_swapped(params(set), words@, o@, (n1 * n2) as int);
            }
        }
    }
    proof! {
        lemma_holds_fields(params(set), words@, o@, n1, n2);
    }
}

/// The transpose of the 4 by 4 matrix of words whose rows are `a`, `b`, `c` and `d`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        is_column(r.0, a, b, c, d, 0),
        is_column(r.1, a, b, c, d, 1),
        is_column(r.2, a, b, c, d, 2),
        is_column(r.3, a, b, c, d, 3),
))]
#[inline(always)]
const fn transpose4(a: u64, b: u64, c: u64, d: u64) -> (u64, u64, u64, u64) {
    let t0 = (a & LOW16) | ((b & LOW16) << 16);
    let t1 = ((a >> 16) & LOW16) | (b & !LOW16);
    let t2 = (c & LOW16) | ((d & LOW16) << 16);
    let t3 = ((c >> 16) & LOW16) | (d & !LOW16);
    let r0 = (t0 & 0xffff_ffff) | (t2 << 32);
    let r1 = (t1 & 0xffff_ffff) | (t3 << 32);
    let r2 = (t0 >> 32) | (t2 & 0xffff_ffff_0000_0000);
    let r3 = (t1 >> 32) | (t3 & 0xffff_ffff_0000_0000);
    proof! {
        lemma_transpose4(a, b, c, d, t0, t1, t2, t3);
    }
    (r0, r1, r2, r3)
}

/// Stores entries `4 i` to `4 i + 3` of column `k` in `row`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    with Ghost(d): Ghost<nat>, Ghost(b): Ghost<Seq<u8>>, Ghost(k): Ghost<int>
    requires
        8 * i + 8 <= old(row).len(),
        is_column_upto(old(row)@, d, b, k, 4 * i),
        forall|l: int| 0 <= l < 4 ==> #[trigger] quarter(v, l) == field(d, b, 8 * (4 * i + l) + k),
    ensures
        final(row)@.len() == old(row)@.len(),
        is_column_upto(final(row)@, d, b, k, 4 * i + 4),
))]
#[inline(always)]
fn store_column(row: &mut [u8], i: usize, v: u64) {
    store_le64(row, 8 * i, v);
    proof! {
        lemma_column_stored(old(row)@, row@, d, b, k, 4 * i, v);
    }
}

/// Writes four columns, from `h` on, of the `n` by 8 matrix packed in `b` to `o0` through `o3`.
/// With four, the words and the pointers fit the registers.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        d == 15 || d == 16,
        h == 0 || h == 4,
        n <= 1344,
        n % 4 == 0,
        d == 15 ==> b@.len() == 15 * n,
        d == 16 ==> b@.len() == 16 * n,
        old(o0)@.len() == 2 * n,
        old(o1)@.len() == 2 * n,
        old(o2)@.len() == 2 * n,
        old(o3)@.len() == 2 * n,
    ensures
        final(o0)@.len() == 2 * n && is_column_upto(final(o0)@, d as nat, b@, h + 0, n as int),
        final(o1)@.len() == 2 * n && is_column_upto(final(o1)@, d as nat, b@, h + 1, n as int),
        final(o2)@.len() == 2 * n && is_column_upto(final(o2)@, d as nat, b@, h + 2, n as int),
        final(o3)@.len() == 2 * n && is_column_upto(final(o3)@, d as nat, b@, h + 3, n as int),
))]
#[expect(clippy::too_many_arguments, reason = "one slice for each row")]
#[inline(always)]
fn unpack_columns(
    d: usize,
    n: usize,
    b: &[u8],
    h: usize,
    o0: &mut [u8],
    o1: &mut [u8],
    o2: &mut [u8],
    o3: &mut [u8],
) {
    let mut i = 0;
    proof! {
        reveal(is_column_upto);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            d == 15 || d == 16,
            h == 0 || h == 4,
            n <= 1344,
            n % 4 == 0,
            4 * i <= n,
            d == 15 ==> b@.len() == 15 * n,
            d == 16 ==> b@.len() == 16 * n,
            o0@.len() == 2 * n && is_column_upto(o0@, d as nat, b@, h + 0, 4 * i),
            o1@.len() == 2 * n && is_column_upto(o1@, d as nat, b@, h + 1, 4 * i),
            o2@.len() == 2 * n && is_column_upto(o2@, d as nat, b@, h + 2, 4 * i),
            o3@.len() == 2 * n && is_column_upto(o3@, d as nat, b@, h + 3, 4 * i),
        decreases n / 4 - i,
    ))]
    while i < n / 4 {
        proof! {
            assert(4 * d * i == if d == 15 { 60 * i } else { 64 * i }) by (nonlinear_arith)
                requires
                    d == 15 || d == 16,
            ;
        }
        let (_, w) = b.split_at(4 * d * i);
        let (w, _) = w.split_at(4 * d);
        let (x0, y0) = unpack_group(d, w, 0);
        let (x1, y1) = unpack_group(d, w, 1);
        let (x2, y2) = unpack_group(d, w, 2);
        let (x3, y3) = unpack_group(d, w, 3);
        let (w0, w1, w2, w3) = if h == 0 { (x0, x1, x2, x3) } else { (y0, y1, y2, y3) };
        let (r0, r1, r2, r3) = transpose4(w0, w1, w2, w3);
        proof! {
            assert(w@ =~= b@.subrange(4 * d * i, 4 * d * i + 4 * d));
            lemma_column(d as nat, b@, w@, i as int, r0, w0, w1, w2, w3, 0, h + 0);
            lemma_column(d as nat, b@, w@, i as int, r1, w0, w1, w2, w3, 1, h + 1);
            lemma_column(d as nat, b@, w@, i as int, r2, w0, w1, w2, w3, 2, h + 2);
            lemma_column(d as nat, b@, w@, i as int, r3, w0, w1, w2, w3, 3, h + 3);
        }
        proof_with! { Ghost(d as nat), Ghost(b@), Ghost(h + 0) }
        store_column(o0, i, r0);
        proof_with! { Ghost(d as nat), Ghost(b@), Ghost(h + 1) }
        store_column(o1, i, r1);
        proof_with! { Ghost(d as nat), Ghost(b@), Ghost(h + 2) }
        store_column(o2, i, r2);
        proof_with! { Ghost(d as nat), Ghost(b@), Ghost(h + 3) }
        store_column(o3, i, r3);
        i += 1;
    }
}

/// `bt := Unpack(b, n, 8)^T`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(bt)@.len() == 16 * params(set).n,
        b@.len() == spec::kem::packed_len(params(set)),
    ensures
        final(bt)@.len() == old(bt)@.len(),
        all_reduced(params(set), final(bt)@),
        mat(params(set), final(bt)@, 8, params(set).n) == spec::transpose(spec::codec::unpack(params(set), b@, params(set).n, 8)),
))]
pub(crate) fn unpack_transposed(set: ParamSet, bt: &mut [u8], b: &[u8]) {
    proof! {
        lemma_params(set);
    }
    // One copy of the loop for each level, so that the eight rows are constants apart.
    match set.level {
        Level::N640 => unpack_rows(set, 15, 640, bt, b),
        Level::N976 => unpack_rows(set, 16, 976, bt, b),
        Level::N1344 => unpack_rows(set, 16, 1344, bt, b),
    }
}

/// [`unpack_transposed`], for the width `d` and the dimension `n` of `set`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        n == params(set).n,
        d == if set.level is N640 { 15usize } else { 16 },
        old(bt)@.len() == 16 * params(set).n,
        b@.len() == spec::kem::packed_len(params(set)),
    ensures
        final(bt)@.len() == old(bt)@.len(),
        all_reduced(params(set), final(bt)@),
        mat(params(set), final(bt)@, 8, params(set).n) == spec::transpose(spec::codec::unpack(params(set), b@, params(set).n, 8)),
))]
#[cfg_attr(not(verus_keep_ghost), expect(unused_variables, reason = "the proof reads `set`"))]
#[inline(always)]
fn unpack_rows(set: ParamSet, d: usize, n: usize, bt: &mut [u8], b: &[u8]) {
    proof! {
        lemma_params(set);
    }
    proof! {
        assert(set.level is N640 ==> n == 640 && b@.len() == 9600);
        assert(n == 640 ==> 15 * n == 9600) by (nonlinear_arith);
        lemma_width(set, (n * 8) as nat);
        assert(d * n == if d == 15 { 15 * n } else { 16 * n }) by (nonlinear_arith)
            requires
                d == 15 || d == 16,
        ;
    }
    if bt.len() != 16 * n || b.len() != d * n {
        refuse();
    }
    let (o0, rest) = bt.split_at_mut(2 * n);
    let (o1, rest) = rest.split_at_mut(2 * n);
    let (o2, rest) = rest.split_at_mut(2 * n);
    let (o3, rest) = rest.split_at_mut(2 * n);
    let (o4, rest) = rest.split_at_mut(2 * n);
    let (o5, rest) = rest.split_at_mut(2 * n);
    let (o6, o7) = rest.split_at_mut(2 * n);
    unpack_columns(d, n, b, 0, o0, o1, o2, o3);
    unpack_columns(d, n, b, 4, o4, o5, o6, o7);
    proof! {
        lemma_columns(params(set), bt@, b@, n as nat, seq![o0@, o1@, o2@, o3@, o4@, o5@, o6@, o7@]);
    }
}

/// The `b` bytes of `u` from `at` on, little-endian: the bits that one row of `Encode(u)` takes.
#[cfg_attr(verus_keep_ghost, verus_spec(row =>
    requires
        2 <= b <= 4,
        at + b <= u@.len(),
    ensures
        forall|s: int| 0 <= s < 8 * b ==> #[trigger] bit32(row, s) == spec::bits::bits(u@)[8 * at + s],
))]
#[inline(always)]
fn load_row(u: &[u8], at: usize, b: usize) -> u32 {
    let mut row = 0u32;
    let mut t = 0;
    proof! {
        assert((0u32 as u64) >> 0u32 == 0) by (bit_vector);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t <= b <= 4,
            at + b <= u.len(),
            (row as u64) >> ((8 * t) as u32) == 0,
            forall|s: int| 0 <= s < 8 * t ==> #[trigger] bit32(row, s) == spec::bits::bits(u@)[8 * at + s],
        decreases b - t,
    ))]
    while t < b {
        let byte = u32::from(u[at + t]);
        proof! {
            assert((byte as u64) >> 8u32 == 0) by (bit_vector)
                requires
                    byte < 256,
            ;
            lemma_append(row, byte, (8 * t) as u32, 8);
            assert forall|k: int| 0 <= k < 8 implies #[trigger] bit32(byte, k) == spec::bits::bits(u@)[8 * (at + t) + k] by {
                lemma_bit32(byte, k);
                lemma_bits_index(u@, at + t, k);
            }
        }
        row |= byte << (8 * t as u32);
        t += 1;
    }
    row
}

/// `c := S' B + E" + Encode(u)`, for `(S' B)^T` in `vt` and `E"` in `e2`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(c)@.len() == 128,
        vt@.len() == 128,
        e2@.len() == 128,
        u@.len() == params(set).len_sec / 8,
    ensures
        final(c)@.len() == 128,
        mat(params(set), final(c)@, 8, 8) == spec::mat_add(
            params(set),
            spec::mat_add(params(set), spec::transpose(mat(params(set), vt@, 8, 8)), smat(e2@, 8, 8)),
            spec::codec::encode(params(set), spec::bits::bits(u@)),
        ),
))]
pub(crate) fn add_message(set: ParamSet, c: &mut [u8], vt: &[u8], e2: &[u8], u: &[u8]) {
    if c.len() != 128 || vt.len() != 128 || e2.len() != 128 {
        refuse();
    }
    let b = set.b();
    let shift = set.log_q() - b as u32;
    proof! {
        lemma_params(set);
        assert(1u32 << 2usize == 4 && 1u32 << 3usize == 8 && 1u32 << 4usize == 16) by (bit_vector);
    }
    let mask = (1u32 << b) - 1;
    let mut i = 0;
    let mut at = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= 8,
            at == times_b(set, i as int),
            b == params(set).b,
            shift == spec::column(set.level, 13u32, 13, 12),
            mask == spec::column(set.level, 3u32, 7, 15),
            c@.len() == 128,
            vt@.len() == 128,
            e2@.len() == 128,
            u@.len() == times_b(set, 8),
            forall|r: int, j: int| 0 <= r < i && 0 <= j < 8 ==> #[trigger] message_added(set, c@, vt@, e2@, u@, r, j),
        decreases 8 - i,
    ))]
    while i < 8 {
        let row = load_row(u, at, b);
        let mut j = 0;
        let mut from = 0u32;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i < 8,
                j <= 8,
                at == times_b(set, i as int),
                from == times_b(set, j as int),
                b == params(set).b,
                shift == spec::column(set.level, 13u32, 13, 12),
                mask == spec::column(set.level, 3u32, 7, 15),
                c@.len() == 128,
                vt@.len() == 128,
                e2@.len() == 128,
                u@.len() == times_b(set, 8),
                forall|s: int| 0 <= s < 8 * b ==> #[trigger] bit32(row, s) == spec::bits::bits(u@)[8 * at + s],
                forall|r: int, k: int| 0 <= r < i && 0 <= k < 8 ==> #[trigger] message_added(set, c@, vt@, e2@, u@, r, k),
                forall|k: int| 0 <= k < j ==> #[trigger] message_added(set, c@, vt@, e2@, u@, i as int, k),
            decreases 8 - j,
        ))]
        while j < 8 {
            let val = (row >> from) & mask;
            proof! {
                lemma_field(set, u@, row, i as int, j as int, from, mask, shift, val);
            }
            let x = get(vt, 8 * j + i) + get(e2, 8 * i + j) + (val << shift);
            proof_decl! {
                let ghost before = c@;
            }
            c[2 * (8 * i + j)] = (x & 0xff) as u8;
            c[2 * (8 * i + j) + 1] = ((x >> 8) & 0xff) as u8;
            proof! {
                assert((x & 0xff) as u8 + 256 * (((x >> 8) & 0xff) as u8) == x % 0x1_0000) by (bit_vector);
                assert(message_added(set, c@, vt@, e2@, u@, i as int, j as int));
                assert forall|r: int, k: int| 0 <= r < i && 0 <= k < 8 implies #[trigger] message_added(set, c@, vt@, e2@, u@, r, k) by {
                    assert(message_added(set, before, vt@, e2@, u@, r, k));
                }
                assert forall|k: int| 0 <= k < j implies #[trigger] message_added(set, c@, vt@, e2@, u@, i as int, k) by {
                    assert(message_added(set, before, vt@, e2@, u@, i as int, k));
                }
            }
            j += 1;
            from += b as u32;
        }
        i += 1;
        at += b;
    }
    proof! {
        lemma_add_message(set, c@, vt@, e2@, u@);
    }
}

/// `u := Decode(C - M)`, for `C` in `c` and `M` in `m`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(u)@.len() == params(set).len_sec / 8,
        c@.len() == 128,
        m@.len() == 128,
    ensures
        final(u)@.len() == old(u)@.len(),
        final(u)@ == spec::bits::bytes(spec::codec::decode(params(set), spec::mat_sub(params(set), mat(params(set), c@, 8, 8), mat(params(set), m@, 8, 8)))),
))]
pub(crate) fn decode_difference(set: ParamSet, u: &mut [u8], c: &[u8], m: &[u8]) {
    if c.len() != 128 || m.len() != 128 {
        refuse();
    }
    let b = set.b();
    let shift = set.log_q() - b as u32;
    proof! {
        lemma_params(set);
        assert(1u32 << 2usize == 4 && 1u32 << 3usize == 8 && 1u32 << 4usize == 16) by (bit_vector);
        assert(1u32 << 12u32 == 4096 && 1u32 << 11u32 == 2048) by (bit_vector);
    }
    let mask = (1u32 << b) - 1;
    let half = 1u32 << (shift - 1);
    proof_decl! {
        let ghost d = spec::codec::decode(params(set), spec::mat_sub(params(set), mat(params(set), c@, 8, 8), mat(params(set), m@, 8, 8)));
    }
    let mut i = 0;
    let mut at = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= 8,
            at == times_b(set, i as int),
            b == params(set).b,
            shift == spec::column(set.level, 13u32, 13, 12),
            mask == spec::column(set.level, 3u32, 7, 15),
            half == spec::column(set.level, 4096u32, 4096, 2048),
            c@.len() == 128,
            m@.len() == 128,
            u@.len() == times_b(set, 8),
            d == spec::codec::decode(params(set), spec::mat_sub(params(set), mat(params(set), c@, 8, 8), mat(params(set), m@, 8, 8))),
            forall|t: int| 0 <= t < at ==> #[trigger] u@[t] == spec::bits::bytes(d)[t],
        decreases 8 - i,
    ))]
    while i < 8 {
        let mut row = 0u32;
        let mut j = 0;
        let mut to = 0u32;
        proof! {
            assert((0u32 as u64) >> 0u32 == 0) by (bit_vector);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i < 8,
                j <= 8,
                at == times_b(set, i as int),
                to == times_b(set, j as int),
                b == params(set).b,
                shift == spec::column(set.level, 13u32, 13, 12),
                mask == spec::column(set.level, 3u32, 7, 15),
                half == spec::column(set.level, 4096u32, 4096, 2048),
                c@.len() == 128,
                m@.len() == 128,
                d == spec::codec::decode(params(set), spec::mat_sub(params(set), mat(params(set), c@, 8, 8), mat(params(set), m@, 8, 8))),
                (row as u64) >> to == 0,
                forall|s: int| 0 <= s < to ==> #[trigger] bit32(row, s) == d[8 * at + s],
            decreases 8 - j,
        ))]
        while j < 8 {
            // `2^16` is a multiple of `q`, and the mask drops what a multiple of `q` adds.
            let x = 0x1_0000 + get(c, 8 * i + j) - get(m, 8 * i + j);
            let val = ((x + half) >> shift) & mask;
            proof! {
                lemma_decoded_field(set, c@, m@, i as int, j as int, x, half, shift, mask, val);
                lemma_append(row, val, to, b as u32);
            }
            row |= val << to;
            j += 1;
            to += b as u32;
        }
        let mut t = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i < 8,
                t <= b,
                at == times_b(set, i as int),
                b == params(set).b,
                u@.len() == times_b(set, 8),
                d == spec::codec::decode(params(set), spec::mat_sub(params(set), mat(params(set), c@, 8, 8), mat(params(set), m@, 8, 8))),
                forall|s: int| 0 <= s < 8 * b ==> #[trigger] bit32(row, s) == d[8 * at + s],
                forall|s: int| 0 <= s < at + t ==> #[trigger] u@[s] == spec::bits::bytes(d)[s],
            decreases b - t,
        ))]
        while t < b {
            let byte = ((row >> (8 * t as u32)) & 0xff) as u8;
            proof! {
                lemma_decode_len(set, spec::mat_sub(params(set), mat(params(set), c@, 8, 8), mat(params(set), m@, 8, 8)));
                lemma_row_byte(d, row, at as int, t as u32, byte);
            }
            u[at + t] = byte;
            t += 1;
        }
        i += 1;
        at += b;
    }
    proof! {
        lemma_decode_len(set, spec::mat_sub(params(set), mat(params(set), c@, 8, 8), mat(params(set), m@, 8, 8)));
        lemma_bytes_len(d);
        assert(u@ =~= spec::bits::bytes(d));
    }
}

/// The sums modulo `2^16` of the four words of `x` and of `y`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        forall|l: int| 0 <= l < 4 ==> #[trigger] quarter(r, l) == (quarter(x, l) + quarter(y, l)) % 0x1_0000,
))]
#[inline(always)]
const fn add4(x: u64, y: u64) -> u64 {
    let (a, b) = (x & 0x7fff_7fff_7fff_7fff, y & 0x7fff_7fff_7fff_7fff);
    proof! {
        assert(a <= 0x7fff_7fff_7fff_7fff && b <= 0x7fff_7fff_7fff_7fff) by (bit_vector)
            requires
                a == x & 0x7fff_7fff_7fff_7fff,
                b == y & 0x7fff_7fff_7fff_7fff,
        ;
    }
    // With the top bits cleared no carry leaves a word, and the xor adds them back modulo 2.
    let low = a + b;
    let r = low ^ ((x ^ y) & 0x8000_8000_8000_8000);
    proof! {
        assert forall|l: int| 0 <= l < 4 implies #[trigger] quarter(r, l) == (quarter(x, l) + quarter(y, l)) % 0x1_0000 by {
            let s = (16 * l) as u64;
            assert((r >> s) & 0xffff == (((x >> s) & 0xffff) + ((y >> s) & 0xffff)) % 0x1_0000) by (bit_vector)
                requires
                    s == 0 || s == 16 || s == 32 || s == 48,
                    a == x & 0x7fff_7fff_7fff_7fff,
                    b == y & 0x7fff_7fff_7fff_7fff,
                    low == a + b,
                    r == low ^ ((x ^ y) & 0x8000_8000_8000_8000),
            ;
        }
    }
    r
}

/// Adds eight words of `y` to those of `x`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(x)@.len() == 16,
        y@.len() == 16,
    ensures
        final(x)@.len() == 16,
        forall|i: int| 0 <= i < 8 ==> #[trigger] word(final(x)@, i) == (word(old(x)@, i) + word(y@, i)) % 0x1_0000,
))]
#[inline(always)]
fn add8(x: &mut [u8], y: &[u8]) {
    let a = add4(load_le64(x, 0), load_le64(y, 0));
    let b = add4(load_le64(x, 8), load_le64(y, 8));
    store_le64(x, 0, a);
    proof_decl! {
        let ghost half = x@;
    }
    store_le64(x, 8, b);
    proof! {
        lemma_quarters(old(x)@, 0);
        lemma_quarters(old(x)@, 4);
        lemma_quarters(y@, 0);
        lemma_quarters(y@, 4);
        lemma_stored(old(x)@, half, 0, a);
        lemma_stored(half, x@, 4, b);
        assert forall|i: int| 0 <= i < 8 implies #[trigger] word(x@, i) == (word(old(x)@, i) + word(y@, i)) % 0x1_0000 by {
            if i < 4 {
                assert(word(x@, i) == word(half, i));
                assert(quarter(le64_at(old(x)@, 2 * 0int), i) == word(old(x)@, 0 + i));
                assert(quarter(le64_at(y@, 2 * 0int), i) == word(y@, 0 + i));
            } else {
                assert(quarter(le64_at(old(x)@, 2 * 4int), i - 4) == word(old(x)@, 4 + (i - 4)));
                assert(quarter(le64_at(y@, 2 * 4int), i - 4) == word(y@, 4 + (i - 4)));
            }
        }
    }
}

/// Adds the eight words of `y` from word `from` to those of `x` from word `at`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        2 * at + 16 <= old(x)@.len() <= 0x1_0000,
        2 * from + 16 <= y@.len() <= 0x1_0000,
    ensures
        final(x)@.len() == old(x)@.len(),
        forall|i: int| at <= i < at + 8 ==> #[trigger] word(final(x)@, i) == (word(old(x)@, i) + word(y@, from + (i - at))) % 0x1_0000,
        forall|i: int| 0 <= i < old(x)@.len() / 2 && !(at <= i < at + 8) ==> #[trigger] word(final(x)@, i) == word(old(x)@, i),
))]
#[inline(always)]
fn add8_at(x: &mut [u8], at: usize, y: &[u8], from: usize) {
    let (_, p) = x.split_at_mut(2 * at);
    let (p, _) = p.split_at_mut(16);
    let (_, r) = y.split_at(2 * from);
    let (r, _) = r.split_at(16);
    proof_decl! {
        let ghost window = p@;
    }
    add8(p, r);
    proof! {
        assert forall|i: int| at <= i < at + 8 implies #[trigger] word(x@, i) == (word(old(x)@, i) + word(y@, from + (i - at))) % 0x1_0000 by {
            let t = i - at;
            assert(word(x@, i) == word(p@, t));
            assert(word(old(x)@, i) == word(window, t));
            assert(word(y@, from + t) == word(r@, t));
        }
    }
}

/// Adds the words of `y` to those of `x`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(x)@.len() == y@.len(),
        y@.len() % 128 == 0,
        y@.len() <= 0x1_0000,
    ensures
        final(x)@.len() == old(x)@.len(),
        forall|i: int| 0 <= i < y@.len() / 2 ==> #[trigger] word(final(x)@, i) == (word(old(x)@, i) + word(y@, i)) % 0x1_0000,
))]
pub(crate) fn add_words(x: &mut [u8], y: &[u8]) {
    // Both slices are cut to the bound of the loop, so that the compiler vectorizes it.
    let lanes = y.len() / 8;
    let (p, _) = x.split_at_mut(8 * lanes);
    let r = &y[0..8 * lanes];
    let mut l = 0;
    proof! {
        assert(p@ =~= old(x)@);
        assert(r@ =~= y@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            l <= lanes,
            8 * lanes == y@.len(),
            y@.len() <= 0x1_0000,
            r@ == y@,
            p@.len() == y@.len(),
            forall|i: int| 0 <= i < 4 * l ==> #[trigger] word(p@, i) == (word(old(x)@, i) + word(y@, i)) % 0x1_0000,
            forall|i: int| 4 * l <= i < 4 * lanes ==> #[trigger] word(p@, i) == word(old(x)@, i),
        decreases lanes - l,
    ))]
    while l < lanes {
        proof_decl! {
            let ghost before = p@;
        }
        let v = add4(load_le64(p, 8 * l), load_le64(r, 8 * l));
        store_le64(p, 8 * l, v);
        proof! {
            let at = 4 * l as int;
            lemma_quarters(before, at);
            lemma_quarters(y@, at);
            lemma_stored(before, p@, at, v);
            assert forall|i: int| 0 <= i < at + 4 implies #[trigger] word(p@, i) == (word(old(x)@, i) + word(y@, i)) % 0x1_0000 by {
                if i < at {
                    assert(word(p@, i) == word(before, i));
                } else {
                    assert(quarter(le64_at(before, 2 * at), i - at) == word(before, at + (i - at)));
                    assert(quarter(le64_at(y@, 2 * at), i - at) == word(y@, at + (i - at)));
                    assert(word(before, i) == word(old(x)@, i));
                }
            }
            assert forall|i: int| at + 4 <= i < 4 * lanes implies #[trigger] word(p@, i) == word(old(x)@, i) by {
                assert(word(p@, i) == word(before, i));
            }
        }
        l += 1;
    }
    proof! {
        assert(x@ =~= p@);
    }
}

/// Adds the matrix in `tiles`, held as blocks of 8 columns, to the one that `x` holds row by row.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        spec::kernels::valid_n(n as nat),
        old(x)@.len() == 16 * n,
        tiles@.len() == 16 * n,
    ensures
        final(x)@.len() == old(x)@.len(),
        forall|k: int, j: int| 0 <= k < 8 && 0 <= j < n ==> #[trigger] word(final(x)@, k * n + j)
            == (word(old(x)@, k * n + j) + word(tiles@, spec::kernels::place(true, n as nat, k, j))) % 0x1_0000,
))]
pub(crate) fn add_tiles(x: &mut [u8], tiles: &[u8], n: usize) {
    let (mut k, mut row) = (0usize, 0usize);
    proof! {
        lemma_tiles_start(x@, tiles@, n as nat);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spec::kernels::valid_n(n as nat),
            k <= 8,
            row == k * n,
            x@.len() == 16 * n,
            tiles@.len() == 16 * n,
            tiles_added(old(x)@, x@, tiles@, n as nat, row as int),
        decreases 8 - k,
    ))]
    while k < 8 {
        let mut j = 0usize;
        proof! {
            assert(row + n == (k + 1) * n && row + n <= 8 * n) by (nonlinear_arith)
                requires
                    row == k * n,
                    k < 8,
            ;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                spec::kernels::valid_n(n as nat),
                k < 8,
                row == k * n,
                row + n <= 8 * n,
                j <= n,
                j % 8 == 0,
                x@.len() == 16 * n,
                tiles@.len() == 16 * n,
                tiles_added(old(x)@, x@, tiles@, n as nat, row + j),
            decreases n - j,
        ))]
        while j < n {
            proof_decl! {
                let ghost before = x@;
            }
            add8_at(x, row + j, tiles, 8 * (j + k));
            proof! {
                lemma_tiles_step(old(x)@, before, x@, tiles@, n as nat, k as int, j as int);
            }
            j += 8;
        }
        k += 1;
        row += n;
    }
    proof! {
        lemma_tiles_end(old(x)@, x@, tiles@, n as nat);
    }
}

/// Zero exactly when `x` and `y` hold the same matrix over `Z_q`. Every byte is read whatever the
/// others hold.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with Ghost(n1): Ghost<nat>, Ghost(n2): Ghost<nat>
    requires
        x@.len() == y@.len(),
        x@.len() == 2 * (n1 * n2),
        x@.len() % 32 == 0,
    ensures
        (r == 0) == (mat(params(set), x@, n1, n2) == mat(params(set), y@, n1, n2)),
))]
#[must_use]
pub(crate) fn difference(set: ParamSet, x: &[u8], y: &[u8]) -> u64 {
    // One accumulator, and slices cut to the bound of the loop, so that the compiler vectorizes it.
    let lanes = x.len() / 8;
    proof! {
        lemma_same_matrix(set, x@, y@, n1, n2);
    }
    let (p, r) = (&x[0..8 * lanes], &y[0..8 * lanes]);
    let mut acc = 0u64;
    let mut l = 0;
    proof! {
        let mask = in_use(set);
        assert(0u64 & mask == 0) by (bit_vector);
        assert(p@ =~= x@ && r@ =~= y@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            l <= lanes,
            8 * lanes == x.len(),
            x@.len() == y@.len(),
            p@ == x@,
            r@ == y@,
            (acc & in_use(set) == 0) == all_agree(set, x@, y@, 4 * l),
        decreases lanes - l,
    ))]
    while l < lanes {
        proof! {
            lemma_difference_step(set, x@, y@, l as int, acc);
        }
        acc |= load_le64(p, 8 * l) ^ load_le64(r, 8 * l);
        l += 1;
    }
    let mask = match set.level {
        Level::N640 => 0x7fff_7fff_7fff_7fff,
        Level::N976 | Level::N1344 => u64::MAX,
    };
    // Without the barrier the compiler picks `acc` or the masked value with a conditional move.
    acc & value_barrier_u64(mask)
}

/// Zero exactly when every word of `st`, read as a signed integer, is at most `d` from zero. Every
/// byte is read whatever the others hold.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        st@.len() == 16 * params(set).n,
    ensures
        (r == 0) == all_within(st@, params(set).d as int, 8 * params(set).n as int),
))]
#[must_use]
pub(crate) fn excess(set: ParamSet, st: &[u8]) -> u64 {
    let d: u64 = match set.level {
        Level::N640 => 0x000c_000c_000c_000c,
        Level::N976 => 0x000a_000a_000a_000a,
        Level::N1344 => 0x0006_0006_0006_0006,
    };
    let lanes = st.len() / 8;
    let p = &st[0..8 * lanes];
    let mut acc = 0u64;
    let mut l = 0;
    proof! {
        assert(p@ =~= st@);
        lemma_excess_start(st@, params(set).d as int);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            l <= lanes,
            8 * lanes == st.len(),
            p@ == st@,
            d == four(set),
            (acc & SIGNS == 0) == all_within(st@, params(set).d as int, 4 * l),
        decreases lanes - l,
    ))]
    while l < lanes {
        // With `low` the low 15 bits of a word, the top bit of `low + (0x7fff - d)` says that
        // `low > d`, which is out of range under a clear sign, and that of `low + d` says that
        // `low - 2^15 >= -d`, which is in range under a set sign. Neither sum leaves its word.
        let x = load_le64(p, 8 * l);
        let low = x & !SIGNS;
        let (over, near) = (low.wrapping_add(!SIGNS ^ d), low.wrapping_add(d));
        proof! {
            lemma_excess_step(set, st@, l as int, acc);
        }
        acc |= (over & !x) | (x & !near);
        l += 1;
    }
    acc & SIGNS
}

/// `out := if diff == 0 { same } else { other }`, under a mask. The value barrier stands on both
/// sides of the shift that forms the mask, so that the compiler neither reads the arithmetic as a
/// comparison nor learns that the mask has two values. The barrier on each result keeps the loop
/// from being vectorized.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        same@.len() == old(out)@.len(),
        other@.len() == old(out)@.len(),
        old(out)@.len() % 8 == 0,
    ensures
        final(out)@ == if diff == 0 { same@ } else { other@ },
))]
pub(crate) fn select(diff: u64, out: &mut [u8], same: &[u8], other: &[u8]) {
    let top = value_barrier_u64(diff | 0u64.wrapping_sub(diff));
    let keep = value_barrier_u64(value_barrier_u64(top >> 63).wrapping_sub(1));
    proof_decl! {
        let ghost want = if diff == 0 { same@ } else { other@ };
    }
    proof! {
        assert(keep == if diff == 0 { u64::MAX } else { 0u64 }) by (bit_vector)
            requires
                top == diff | 0u64.wrapping_sub(diff),
                keep == (top >> 63u64).wrapping_sub(1),
        ;
    }
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= out.len(),
            at % 8 == 0,
            out@.len() % 8 == 0,
            same@.len() == out@.len(),
            other@.len() == out@.len(),
            keep == if diff == 0 { u64::MAX } else { 0u64 },
            want == if diff == 0 { same@ } else { other@ },
            forall|j: int| 0 <= j < at ==> #[trigger] out@[j] == want[j],
        decreases out.len() - at,
    ))]
    while at < out.len() {
        let (x, y) = (load_le64(same, at), load_le64(other, at));
        let v = value_barrier_u64(y ^ ((x ^ y) & keep));
        proof! {
            assert(y ^ ((x ^ y) & u64::MAX) == x && y ^ ((x ^ y) & 0u64) == y) by (bit_vector);
            lemma_word_bytes(want, at as int);
        }
        store_le64(out, at, v);
        at += 8;
    }
    proof! {
        assert(out@ =~= want);
    }
}

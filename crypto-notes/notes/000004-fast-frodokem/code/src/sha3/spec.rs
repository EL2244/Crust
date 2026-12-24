//! SHAKE128 and SHAKE256 as FIPS 202 writes them, in Verus specification functions.
//!
//! The first half transcribes the standard at byte granularity: the step mappings and
//! KECCAK-p[1600, 24] ([`keccak_f1600`]), the state's bytes, the padding, and the sponge
//! ([`shake128`], [`shake256`]). The second half has the byte-at-a-time sponge that the code runs
//! ([`absorbed`], [`finalized`], [`stream`]), proved equal to Algorithm 8's definitions.

use super::{LANES, RATE_128, RATE_256, SHAKE_PAD};
use vstd::prelude::*;

verus! {

// ---- §3.2: the step mappings -----------------------------------------------------------------

/// Lane `(x, y)` of the state: `A[x, y, z]` is bit `z` of `s[x + 5y]` (§3.1.2's
/// `A[x, y, z] = S[w(5y + x) + z]` with `w = 64`, a lane's bit `z` being bit `z` of its word,
/// which is where §B.1's little-endian byte order puts it).
pub(crate) open spec fn lane(s: Seq<u64>, x: int, y: int) -> u64 {
    s[x + 5 * y]
}

/// The lane whose bit `(z + n) mod w` is bit `z` of `v`, for `0 <= n < 64`: how a lane reads
/// after §3.2.1's `C[x, (z − 1) mod w]` (`n = 1`) and §3.2.2's `A[x, y, (z − offset) mod w]`.
pub(crate) open spec fn rotl64(v: u64, n: nat) -> u64
    recommends
        n < 64,
{
    if n == 0 {
        v
    } else {
        (v << (n as u64)) | (v >> ((64 - n) as u64))
    }
}

/// §3.2.1, Algorithm 1 step 1: `C[x, z] = A[x, 0, z] ⊕ A[x, 1, z] ⊕ A[x, 2, z] ⊕ A[x, 3, z] ⊕
/// A[x, 4, z]`, a lane at a time.
pub(crate) open spec fn theta_c(s: Seq<u64>, x: int) -> u64 {
    lane(s, x, 0) ^ lane(s, x, 1) ^ lane(s, x, 2) ^ lane(s, x, 3) ^ lane(s, x, 4)
}

/// Algorithm 1 step 2: `D[x, z] = C[(x − 1) mod 5, z] ⊕ C[(x + 1) mod 5, (z − 1) mod w]`.
pub(crate) open spec fn theta_d(s: Seq<u64>, x: int) -> u64 {
    theta_c(s, (x + 4) % 5) ^ rotl64(theta_c(s, (x + 1) % 5), 1)
}

/// §3.2.1 `θ`, Algorithm 1 step 3: `A′[x, y, z] = A[x, y, z] ⊕ D[x, z]`.
pub(crate) open spec fn theta(s: Seq<u64>) -> Seq<u64> {
    Seq::new(LANES as nat, |i: int| s[i] ^ theta_d(s, i % 5))
}

/// §3.2.2, Algorithm 2 steps 2 and 3b: the lane `x + 5y` the walk stands at after `t` of its 24
/// steps, starting from `(x, y) = (1, 0)` and moving `(x, y) ← (y, (2x + 3y) mod 5)`.
pub(crate) open spec fn rho_lane(t: nat) -> int
    decreases t,
{
    if t == 0 {
        1
    } else {
        let i = rho_lane((t - 1) as nat);
        let x = i % 5;
        let y = i / 5;
        y + 5 * ((2 * x + 3 * y) % 5)
    }
}

/// Algorithm 2 step 3a: the offset `(t + 1)(t + 2)/2`, modulo the lane size, given to the lane
/// the walk visits at step `t`, found by searching the first `n` steps; a lane the walk does not
/// visit (only `(0, 0)`, step 1) keeps offset 0.
pub(crate) open spec fn rho_offset_within(i: int, n: nat) -> nat
    decreases n,
{
    if n == 0 {
        0
    } else {
        let t = (n - 1) as nat;
        if rho_lane(t) == i {
            (((t + 1) * (t + 2)) / 2) % 64
        } else {
            rho_offset_within(i, t)
        }
    }
}

/// The rotation offset of lane `i = x + 5y` (Algorithm 2 over its 24 steps; Table 2 lists them).
pub(crate) open spec fn rho_offset(i: int) -> nat {
    rho_offset_within(i, 24)
}

/// §3.2.2 `ρ`: `A′[x, y, z] = A[x, y, (z − offset(x, y)) mod w]`.
pub(crate) open spec fn rho(s: Seq<u64>) -> Seq<u64> {
    Seq::new(LANES as nat, |i: int| rotl64(s[i], rho_offset(i)))
}

/// §3.2.3, Algorithm 3: the lane `π` moves to `i = x + 5y` is `((x + 3y) mod 5, x)`, whose index
/// is this.
pub(crate) open spec fn pi_source(i: int) -> int {
    (i % 5 + 3 * (i / 5)) % 5 + 5 * (i % 5)
}

/// §3.2.3 `π`, Algorithm 3: `A′[x, y, z] = A[(x + 3y) mod 5, x, z]`.
pub(crate) open spec fn pi(s: Seq<u64>) -> Seq<u64> {
    Seq::new(LANES as nat, |i: int| s[pi_source(i)])
}

/// §3.2.4 `χ`, Algorithm 4: `A′[x, y, z] = A[x, y, z] ⊕ ((A[(x + 1) mod 5, y, z] ⊕ 1) ·
/// A[(x + 2) mod 5, y, z])` — the complement of the next lane in the row ANDed with the one after.
pub(crate) open spec fn chi(s: Seq<u64>) -> Seq<u64> {
    Seq::new(
        LANES as nat,
        |i: int| s[i] ^ (!lane(s, (i % 5 + 1) % 5, i / 5) & lane(s, (i % 5 + 2) % 5, i / 5)),
    )
}

/// §3.2.5, Algorithm 5 steps 2–3: the linear feedback shift register `R` after `n` steps from
/// `R = 10000000`, held with `R[k]` as bit `k`. One step is `R = 0 ‖ R` (every bit up one
/// place), then `R[0], R[4], R[5], R[6] ^= R[8]` and `R = Trunc8[R]` (the bit shifted out of
/// place 7 folded back into places 0, 4, 5 and 6).
pub(crate) open spec fn rc_register(n: nat) -> u8
    decreases n,
{
    if n == 0 {
        0x01u8
    } else {
        let r = rc_register((n - 1) as nat);
        (r << 1u8) ^ (if (r >> 7u8) & 1u8 == 1u8 {
            0x71u8
        } else {
            0u8
        })
    }
}

/// Algorithm 5 `rc(t)`: 1 when `t mod 255 = 0`, else bit `R[0]` after `t mod 255` steps (the
/// register after no steps has `R[0] = 1`, so the one expression serves both).
pub(crate) open spec fn rc(t: int) -> bool {
    rc_register((t % 255) as nat) & 1u8 == 1u8
}

/// The lane with only bit `z` set, or nothing, as `rc(t)` says: one term of Algorithm 6 step 3.
pub(crate) open spec fn rc_bit(t: int, z: u64) -> u64 {
    if rc(t) {
        1u64 << z
    } else {
        0u64
    }
}

/// Algorithm 6 steps 2–3: the round constant of round `i_r`, `RC[2^j − 1] = rc(j + 7 i_r)` for
/// `j = 0 .. l` with `l = 6`, every other bit zero.
pub(crate) open spec fn round_constant(ir: int) -> u64 {
    rc_bit(7 * ir, 0) | rc_bit(7 * ir + 1, 1) | rc_bit(7 * ir + 2, 3) | rc_bit(7 * ir + 3, 7)
        | rc_bit(7 * ir + 4, 15) | rc_bit(7 * ir + 5, 31) | rc_bit(7 * ir + 6, 63)
}

/// §3.2.5 `ι`, Algorithm 6 step 4: `A′[0, 0, z] = A′[0, 0, z] ⊕ RC[z]`, every other lane as it
/// was.
pub(crate) open spec fn iota(s: Seq<u64>, ir: int) -> Seq<u64> {
    s.update(0, s[0] ^ round_constant(ir))
}

/// §3.3, Algorithm 7 step 2: `Rnd(A, i_r) = ι(χ(π(ρ(θ(A)))), i_r)`.
pub(crate) open spec fn keccak_round(s: Seq<u64>, ir: int) -> Seq<u64> {
    iota(chi(pi(rho(theta(s)))), ir)
}

/// Algorithm 7 step 2 iterated: rounds `0 .. n` applied in order (for KECCAK-p[1600, 24] the
/// round index runs from `12 + 2l − n_r = 0` to `12 + 2l − 1 = 23`).
pub(crate) open spec fn keccak_rounds(s: Seq<u64>, n: nat) -> Seq<u64>
    decreases n,
{
    if n == 0 {
        s
    } else {
        keccak_round(keccak_rounds(s, (n - 1) as nat), n - 1)
    }
}

/// §3.3, §3.4: KECCAK-p[1600, 24], which is KECCAK-f[1600], on the lanes `A[x + 5y]`.
pub(crate) open spec fn keccak_f1600(s: Seq<u64>) -> Seq<u64> {
    keccak_rounds(s, 24)
}

// ---- §3: the state and the permutation ------------------------------------------------------

/// Lane `i` of [`keccak_f1600`] of `s`. Opaque, so that the sponge lemmas, which need only the
/// permutation's width, never unfold twenty-four rounds. The contracts of the routine calls in
/// `mod.rs` identify it with `keccak_f` of `lean/Spec/Keccak.lean`.
#[verifier::opaque]
pub(crate) open spec fn keccak_p_lane(s: Seq<u64>, i: int) -> u64 {
    keccak_f1600(s)[i]
}

/// KECCAK-p[1600, 24] (§3.3 with n_r = 24, i.e. KECCAK-f[1600], §3.4) on the lanes `A[x + 5y]`.
pub(crate) open spec fn keccak_p(s: Seq<u64>) -> Seq<u64> {
    Seq::new(LANES as nat, |i: int| keccak_p_lane(s, i))
}

/// The all-zero state the sponge starts from (Algorithm 8 step 5: `S = 0^b`).
pub(crate) open spec fn zero_lanes() -> Seq<u64> {
    Seq::new(LANES as nat, |_i: int| 0u64)
}

/// `keccak_p` applied `k` times.
pub(crate) open spec fn iter_p(s: Seq<u64>, k: nat) -> Seq<u64>
    decreases k,
{
    if k == 0 {
        s
    } else {
        keccak_p(iter_p(s, (k - 1) as nat))
    }
}

// ---- §3.1.2, §B.1: bytes of the state --------------------------------------------------------

/// The shift that places byte `j mod 8` of a lane.
pub(crate) open spec fn byte_shift(j: int) -> u64 {
    (8 * (j % 8)) as u64
}

/// The state with byte `b` XORed into byte position `j` of its string form (`0 <= j < 200`):
/// lane `j / 8`, bits `8 (j mod 8) .. 8 (j mod 8) + 8`.
pub(crate) open spec fn xor_byte(s: Seq<u64>, j: int, b: u8) -> Seq<u64> {
    s.update(j / 8, s[j / 8] ^ ((b as u64) << byte_shift(j)))
}

/// The state with the bytes of `t` XORed into positions `0 .. t.len()`, in order.
pub(crate) open spec fn xor_prefix(s: Seq<u64>, t: Seq<u8>) -> Seq<u64>
    decreases t.len(),
{
    if t.len() == 0 {
        s
    } else {
        xor_byte(xor_prefix(s, t.drop_last()), t.len() - 1, t.last())
    }
}

/// The little-endian 64-bit word at bytes `i .. i + 8` of `b`.
pub(crate) open spec fn le64_at(b: Seq<u8>, i: int) -> u64 {
    (b[i] as u64) | ((b[i + 1] as u64) << 8u64) | ((b[i + 2] as u64) << 16u64) | ((b[i + 3]
        as u64) << 24u64) | ((b[i + 4] as u64) << 32u64) | ((b[i + 5] as u64) << 40u64) | ((b[i
        + 6] as u64) << 48u64) | ((b[i + 7] as u64) << 56u64)
}

/// `S ⊕ (P ‖ 0^c)` for a block `P` whose length is a multiple of 8 (every rate is): lane `l`
/// takes the little-endian word at bytes `8l .. 8l + 8` of `P` while they exist (Algorithm 8
/// step 6, under §3.1.2's mapping of strings to lanes).
pub(crate) open spec fn xor_block(s: Seq<u64>, p: Seq<u8>) -> Seq<u64> {
    Seq::new(LANES as nat, |l: int| if 8 * l + 8 <= p.len() { s[l] ^ le64_at(p, 8 * l) } else { s[l] })
}

/// Byte `j` of the state's string form.
pub(crate) open spec fn state_byte(s: Seq<u64>, j: int) -> u8 {
    ((s[j / 8] >> byte_shift(j)) & 0xff) as u8
}

/// The first `n` bytes of the state's string form: `Trunc` over `S` for `n <= r` (Algorithm 8
/// step 8 reads `Trunc_r(S)`).
pub(crate) open spec fn state_bytes(s: Seq<u64>, n: nat) -> Seq<u8> {
    Seq::new(n, |j: int| state_byte(s, j))
}

// ---- §4, §5.1, §6: padding and the sponge ----------------------------------------------------

/// The rates, in bytes, the crate's sponges run at: 1600 − 2·256 bits for SHAKE256 (136) and
/// 1600 − 2·128 for SHAKE128 (168) (§6.2).
pub(crate) open spec fn valid_rate(r: nat) -> bool {
    r == RATE_256 || r == RATE_128
}

/// The rates a single sponge runs at: [`valid_rate`]'s.
pub(crate) open spec fn sponge_rate(r: nat) -> bool {
    valid_rate(r)
}

/// The first padding byte: SHAKE's domain-separation suffix `1111` followed by pad10*1's leading
/// 1, as a byte (§B.2, Table 6): `0x1f`.
pub(crate) open spec fn valid_suffix(ds: u8) -> bool {
    ds == SHAKE_PAD
}

/// `M ‖ suffix ‖ pad10*1(r, ·)` in bytes (§5.1 with §6's suffixes, as §B.2 states it): `q =
/// r − (len(M) mod r)` bytes are appended, the first carrying the suffix bits and pad10*1's first
/// 1, the last its final 1 (`0x80`), the two coinciding when `q = 1`.
pub(crate) open spec fn pad(m: Seq<u8>, r: nat, ds: u8) -> Seq<u8>
    recommends
        r > 0,
{
    let q = r - m.len() % r;
    m + Seq::new(
        q as nat,
        |i: int| (if i == 0 { ds } else { 0u8 }) | (if i == q - 1 { 0x80u8 } else { 0u8 }),
    )
}

/// Algorithm 8 steps 5–6: from `s`, XOR in each `r`-byte block of `p` and permute. A tail shorter
/// than a block is not absorbed (every caller passes a padded message).
pub(crate) open spec fn absorb_blocks(s: Seq<u64>, p: Seq<u8>, r: nat) -> Seq<u64>
    decreases p.len(),
{
    if r == 0 || p.len() < r {
        s
    } else {
        absorb_blocks(keccak_p(xor_block(s, p.take(r as int))), p.skip(r as int), r)
    }
}

/// Algorithm 8 steps 7–10: `outlen` bytes read from `s`, `r` at a time with a permutation before
/// each block after the first.
pub(crate) open spec fn squeeze(s: Seq<u64>, r: nat, outlen: nat) -> Seq<u8>
    decreases outlen,
{
    if r == 0 || outlen <= r {
        state_bytes(s, outlen)
    } else {
        state_bytes(s, r) + squeeze(keccak_p(s), r, (outlen - r) as nat)
    }
}

/// SPONGE[KECCAK-p[1600, 24], pad10*1, r](M ‖ suffix, 8·outlen) (§4 Algorithm 8, §5.2), with the
/// suffix carried by `ds`.
pub(crate) open spec fn sponge(m: Seq<u8>, r: nat, ds: u8, outlen: nat) -> Seq<u8> {
    squeeze(absorb_blocks(zero_lanes(), pad(m, r, ds), r), r, outlen)
}

/// §6.2: SHAKE128(M, d) = KECCAK[256](M ‖ 1111, d), for `d = 8·outlen`.
pub(crate) open spec fn shake128(m: Seq<u8>, outlen: nat) -> Seq<u8> {
    sponge(m, RATE_128 as nat, SHAKE_PAD, outlen)
}

/// §6.2: SHAKE256(M, d) = KECCAK[512](M ‖ 1111, d), for `d = 8·outlen`.
pub(crate) open spec fn shake256(m: Seq<u8>, outlen: nat) -> Seq<u8> {
    sponge(m, RATE_256 as nat, SHAKE_PAD, outlen)
}

// ---- The byte-at-a-time sponge ---------------------------------------------------------------

/// The state after absorbing `m` a byte at a time from the zero state: each byte XORed in at its
/// position modulo `r`, the permutation applied whenever a block fills.
pub(crate) open spec fn absorbed(m: Seq<u8>, r: nat) -> Seq<u64>
    recommends
        r > 0,
    decreases m.len(),
{
    if m.len() == 0 || r == 0 {
        zero_lanes()
    } else {
        let j = (m.len() - 1) as int % (r as int);
        let x = xor_byte(absorbed(m.drop_last(), r), j, m.last());
        if j == r - 1 {
            keccak_p(x)
        } else {
            x
        }
    }
}

/// The state the absorbing phase ends in: every block of the padded message absorbed.
pub(crate) open spec fn finalized(m: Seq<u8>, r: nat, ds: u8) -> Seq<u64> {
    absorb_blocks(zero_lanes(), pad(m, r, ds), r)
}

/// Byte `t` of the unbounded output squeezed from `s`: byte `t mod r` of the state after `t / r`
/// further permutations.
pub(crate) open spec fn stream_byte(s: Seq<u64>, r: nat, t: int) -> u8
    recommends
        r > 0,
{
    state_byte(iter_p(s, (t / r as int) as nat), t % r as int)
}

/// The first `n` bytes squeezed from `s`, byte by byte.
pub(crate) open spec fn stream(s: Seq<u64>, r: nat, n: nat) -> Seq<u8> {
    Seq::new(n, |t: int| stream_byte(s, r, t))
}

/// The largest multiple of `r` not above `n`.
pub(crate) open spec fn whole(n: nat, r: nat) -> nat
    recommends
        r > 0,
{
    (n - n % r) as nat
}

/// The first `i` bytes of `w` assembled little-endian: the word a lane holds after `i` byte XORs
/// into a lane that was zero there.
pub(crate) open spec fn partial_le(w: Seq<u8>, i: nat) -> u64
    decreases i,
{
    if i == 0 {
        0
    } else {
        partial_le(w, (i - 1) as nat) | ((w[i - 1] as u64) << ((8 * (i - 1)) as u64))
    }
}

// ---- Lemmas: the permutation's shape ----------------------------------------------------------

/// The permutation and its iterates keep twenty-five lanes.
pub(crate) proof fn lemma_iter_p_len(s: Seq<u64>, k: nat)
    requires
        s.len() == LANES,
    ensures
        iter_p(s, k).len() == LANES,
    decreases k,
{
    if k > 0 {
        lemma_iter_p_len(s, (k - 1) as nat);
    }
}

/// One more permutation after `k` is `k + 1` of them, counted from either end.
pub(crate) proof fn lemma_iter_p_step(s: Seq<u64>, k: nat)
    ensures
        iter_p(keccak_p(s), k) == keccak_p(iter_p(s, k)),
        iter_p(s, k + 1) == keccak_p(iter_p(s, k)),
    decreases k,
{
    if k > 0 {
        lemma_iter_p_step(s, (k - 1) as nat);
    }
}

// ---- Lemmas: absorbing -------------------------------------------------------------------------

/// The absorbed state is twenty-five lanes.
pub(crate) proof fn lemma_absorbed_len(m: Seq<u8>, r: nat)
    requires
        sponge_rate(r),
    ensures
        absorbed(m, r).len() == LANES,
    decreases m.len(),
{
    if m.len() > 0 {
        lemma_absorbed_len(m.drop_last(), r);
        lemma_mod_range((m.len() - 1) as int, r as int);
    }
}

/// Facts of the remainder of a position `n` by a rate `r`.
pub(crate) proof fn lemma_mod_range(n: int, r: int)
    requires
        0 <= n,
        0 < r,
    ensures
        0 <= n % r < r,
        n % r <= n,
        (n - n % r) % r == 0,
        n < r ==> n % r == n,
{
    vstd::arithmetic::div_mod::lemma_mod_bound(n, r);
    vstd::arithmetic::div_mod::lemma_mod_decreases(n as nat, r as nat);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n, r);
    assert(n - n % r == (n / r) * r);
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(n / r, r);
    if n < r {
        vstd::arithmetic::div_mod::lemma_small_mod(n as nat, r as nat);
    }
}

/// A position `n` moved `k` bytes on without leaving its block: the remainder moves with it.
pub(crate) proof fn lemma_mod_advance(n: int, k: int, r: int)
    requires
        0 <= n,
        0 <= k,
        0 < r,
        n % r + k < r,
    ensures
        (n + k) % r == n % r + k,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n, r);
    vstd::arithmetic::mul::lemma_mul_is_commutative(r, n / r);
    vstd::arithmetic::div_mod::lemma_mod_bound(n, r);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_mod(n + k, r, n / r, n % r + k);
}

/// A whole number of blocks stays one with a block more or a block fewer, and the byte after a
/// block's last starts the next block.
pub(crate) proof fn lemma_mod_whole(n: int, r: int)
    requires
        0 < r,
    ensures
        n % r == 0 ==> (n + r) % r == 0 && (n - r) % r == 0,
        n % r == r - 1 ==> (n + 1) % r == 0,
{
    vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(n, r);
    vstd::arithmetic::div_mod::lemma_mod_sub_multiples_vanish(n, r);
    if n % r == r - 1 {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n, r);
        vstd::arithmetic::mul::lemma_mul_is_commutative(r, n / r);
        vstd::arithmetic::div_mod::lemma_mod_multiples_basic(n / r, r);
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(n - (r - 1), r);
    }
}

/// Absorbing one more byte: XOR it in at the message length modulo `r`, and permute if that
/// filled the block.
pub(crate) proof fn lemma_absorbed_push(m: Seq<u8>, b: u8, r: nat)
    requires
        r > 0,
    ensures
        absorbed(m.push(b), r) == ({
            let j = m.len() as int % (r as int);
            let x = xor_byte(absorbed(m, r), j, b);
            if j == r - 1 {
                keccak_p(x)
            } else {
                x
            }
        }),
{
    assert(m.push(b).drop_last() =~= m);
}

/// XORing a zero byte changes nothing.
pub(crate) proof fn lemma_xor_zero(s: Seq<u64>, j: int)
    requires
        s.len() == LANES,
        0 <= j < 8 * LANES,
    ensures
        xor_byte(s, j, 0u8) == s,
{
    let l = j / 8;
    let v = s[l];
    let sh = byte_shift(j);
    assert(v ^ ((0u8 as u64) << sh) == v) by (bit_vector);
    assert(xor_byte(s, j, 0u8) =~= s);
}

/// Eight successive byte XORs into one lane, from its low byte up, are one XOR of the
/// little-endian word: step `i`.
proof fn lemma_partial_le_step(v: u64, w: Seq<u8>, i: nat)
    requires
        w.len() == 8,
        i < 8,
    ensures
        (v ^ partial_le(w, i)) ^ ((w[i as int] as u64) << ((8 * i) as u64)) == v ^ partial_le(
            w,
            i + 1,
        ),
        i < 7 ==> partial_le(w, i + 1) >> ((8 * (i + 1)) as u64) == 0,
    decreases i,
{
    // The bytes already placed sit below bit `8i`, so XOR is OR for the new byte.
    if i > 0 {
        lemma_partial_le_step(v, w, (i - 1) as nat);
    }
    let p = partial_le(w, i);
    let b = w[i as int];
    let sh = (8 * i) as u64;
    if i == 0 {
        assert(p == 0);
    }
    assert(p >> sh == 0) by {
        if i == 0 {
            assert(0u64 >> sh == 0) by (bit_vector);
        }
    }
    assert((v ^ p) ^ ((b as u64) << sh) == v ^ (p | ((b as u64) << sh))) by (bit_vector)
        requires
            sh < 64,
            p >> sh == 0,
    ;
    if i < 7 {
        assert((p | ((b as u64) << sh)) >> ((sh + 8) as u64) == 0) by (bit_vector)
            requires
                sh <= 48,
                p >> sh == 0,
        ;
        assert(((8 * (i + 1)) as u64) == (sh + 8) as u64);
    }
}

/// The eight bytes of `w` assembled little-endian are `le64_at(w, 0)`.
pub(crate) proof fn lemma_partial_le_full(w: Seq<u8>)
    requires
        w.len() == 8,
    ensures
        partial_le(w, 8) == le64_at(w, 0),
{
    reveal_with_fuel(partial_le, 9);
    let (b0, b1, b2, b3) = (w[0], w[1], w[2], w[3]);
    let (b4, b5, b6, b7) = (w[4], w[5], w[6], w[7]);
    assert(partial_le(w, 8) == (((((((0u64 | ((b0 as u64) << 0u64)) | ((b1 as u64) << 8u64)) | ((
    b2 as u64) << 16u64)) | ((b3 as u64) << 24u64)) | ((b4 as u64) << 32u64)) | ((b5 as u64)
        << 40u64)) | ((b6 as u64) << 48u64)) | ((b7 as u64) << 56u64));
    assert((((((((0u64 | ((b0 as u64) << 0u64)) | ((b1 as u64) << 8u64)) | ((b2 as u64)
        << 16u64)) | ((b3 as u64) << 24u64)) | ((b4 as u64) << 32u64)) | ((b5 as u64) << 40u64))
        | ((b6 as u64) << 48u64)) | ((b7 as u64) << 56u64) == (b0 as u64) | ((b1 as u64) << 8u64)
        | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64) | ((b4 as u64) << 32u64) | ((b5 as u64)
        << 40u64) | ((b6 as u64) << 48u64) | ((b7 as u64) << 56u64)) by (bit_vector);
}

/// Absorbing the bytes `w.take(i)` (`i <= 8`) at a lane-aligned position that does not complete a
/// block XORs `partial_le(w, i)` into that lane and touches nothing else.
proof fn lemma_absorbed_partial_word(m: Seq<u8>, w: Seq<u8>, r: nat, i: nat)
    requires
        sponge_rate(r),
        w.len() == 8,
        i <= 8,
        m.len() as int % (r as int) % 8 == 0,
        // The eighth byte may complete the block; this lemma stops short of it then.
        i == 8 ==> m.len() as int % (r as int) + 8 < r,
    ensures
        absorbed(m + w.take(i as int), r) == ({
            let s = absorbed(m, r);
            let l = m.len() as int % (r as int) / 8;
            s.update(l, s[l] ^ partial_le(w, i))
        }),
    decreases i,
{
    let s = absorbed(m, r);
    let pos = m.len() as int % (r as int);
    let l = pos / 8;
    lemma_absorbed_len(m, r);
    if i == 0 {
        assert(m + w.take(0) =~= m);
        let v = s[l];
        assert(v ^ 0u64 == v) by (bit_vector);
        assert(s.update(l, s[l] ^ partial_le(w, 0)) =~= s);
    } else {
        let k = (i - 1) as nat;
        lemma_absorbed_partial_word(m, w, r, k);
        // Byte `k` of `w` lands at position `pos + k`, in lane `l` at shift `8k`.
        let mk = m + w.take(k as int);
        assert(m + w.take(i as int) =~= mk.push(w[k as int]));
        lemma_absorbed_push(mk, w[k as int], r);
        assert(mk.len() == m.len() + k);
        // `pos` is lane-aligned and every rate is a multiple of 8, so a whole word fits after it.
        lemma_mod_range(m.len() as int, r as int);
        assert(0 <= pos < r);
        assert(pos + 8 <= r) by (nonlinear_arith)
            requires
                0 <= pos < r,
                pos % 8 == 0,
                r as int % 8 == 0,
        ;
        assert(pos + k < r - 1);
        lemma_mod_advance(m.len() as int, k as int, r as int);
        assert((pos + k) / 8 == l && (pos + k) % 8 == k) by (nonlinear_arith)
            requires
                pos % 8 == 0,
                0 <= k < 8,
                l == pos / 8,
                pos >= 0,
        ;
        lemma_absorbed_len(mk, r);
        lemma_partial_le_step(s[l], w, k);
        assert(absorbed(m + w.take(i as int), r) =~= s.update(l, s[l] ^ partial_le(w, i)));
    }
}

/// Absorbing eight bytes at a lane-aligned position is one XOR of their little-endian word into
/// that lane, followed by the permutation exactly when they complete the block.
pub(crate) proof fn lemma_absorbed_word(m: Seq<u8>, w: Seq<u8>, r: nat)
    requires
        sponge_rate(r),
        w.len() == 8,
        m.len() as int % (r as int) % 8 == 0,
    ensures
        absorbed(m + w, r) == ({
            let s = absorbed(m, r);
            let pos = m.len() as int % (r as int);
            let l = pos / 8;
            let x = s.update(l, s[l] ^ le64_at(w, 0));
            if pos + 8 == r {
                keccak_p(x)
            } else {
                x
            }
        }),
{
    let s = absorbed(m, r);
    let pos = m.len() as int % (r as int);
    let l = pos / 8;
    lemma_absorbed_len(m, r);
    lemma_partial_le_full(w);
    lemma_mod_range(m.len() as int, r as int);
    assert(pos + 8 <= r);
    // Seven bytes never complete the block; the eighth does exactly when `pos + 8 == r`.
    lemma_absorbed_partial_word(m, w, r, 7);
    let m7 = m + w.take(7);
    assert(m + w =~= m7.push(w[7]));
    lemma_absorbed_push(m7, w[7], r);
    assert(m7.len() == m.len() + 7);
    lemma_mod_advance(m.len() as int, 7, r as int);
    assert((pos + 7) / 8 == l && (pos + 7) % 8 == 7) by (nonlinear_arith)
        requires
            pos % 8 == 0,
            l == pos / 8,
            pos >= 0,
    ;
    lemma_absorbed_len(m7, r);
    lemma_partial_le_step(s[l], w, 7);
    let x = s.update(l, s[l] ^ le64_at(w, 0));
    assert(xor_byte(absorbed(m7, r), pos + 7, w[7]) =~= x);
}

/// XORing a block in byte by byte is XORing its little-endian words lane by lane: the byte-level
/// absorb meets Algorithm 8's `S ⊕ (P ‖ 0^c)`.
pub(crate) proof fn lemma_xor_prefix_block(s: Seq<u64>, p: Seq<u8>)
    requires
        s.len() == LANES,
        p.len() % 8 == 0,
        p.len() <= 8 * LANES,
    ensures
        xor_prefix(s, p) == xor_block(s, p),
    decreases p.len(),
{
    if p.len() == 0 {
        assert(xor_prefix(s, p) =~= xor_block(s, p));
    } else {
        // Split off the last word.
        let k = (p.len() / 8 - 1) as int;
        let head = p.take(8 * k);
        let w = p.subrange(8 * k, 8 * k + 8);
        lemma_xor_prefix_block(s, head);
        lemma_xor_prefix_word(s, head, w, k);
        assert(head + w =~= p);
        lemma_partial_le_full(w);
        assert(le64_at(w, 0) == le64_at(p, 8 * k));
        assert(xor_block(s, head)[k] == s[k]);
        assert forall|l: int| 0 <= l < LANES implies #[trigger] xor_prefix(s, p)[l] == xor_block(s, p)[l] by {
            if l != k {
                assert(xor_block(s, head)[l] == xor_block(s, p)[l]);
            }
        }
        lemma_xor_prefix_len(s, p);
        assert(xor_prefix(s, p) =~= xor_block(s, p));
    }
}

/// `xor_prefix` keeps twenty-five lanes.
pub(crate) proof fn lemma_xor_prefix_len(s: Seq<u64>, t: Seq<u8>)
    requires
        s.len() == LANES,
        t.len() <= 8 * LANES,
    ensures
        xor_prefix(s, t).len() == LANES,
    decreases t.len(),
{
    if t.len() > 0 {
        lemma_xor_prefix_len(s, t.drop_last());
    }
}

/// Eight more bytes after a lane-aligned prefix XOR their word into the next lane.
proof fn lemma_xor_prefix_word(s: Seq<u64>, head: Seq<u8>, w: Seq<u8>, k: int)
    requires
        s.len() == LANES,
        head.len() == 8 * k,
        0 <= k < LANES,
        w.len() == 8,
    ensures
        xor_prefix(s, head + w) == ({
            let b = xor_prefix(s, head);
            b.update(k, b[k] ^ partial_le(w, 8))
        }),
{
    lemma_xor_prefix_partial(s, head, w, k, 8);
    assert(w.take(8) =~= w);
}

/// [`lemma_xor_prefix_word`]'s induction: the first `i` of the eight bytes.
proof fn lemma_xor_prefix_partial(s: Seq<u64>, head: Seq<u8>, w: Seq<u8>, k: int, i: nat)
    requires
        s.len() == LANES,
        head.len() == 8 * k,
        0 <= k < LANES,
        w.len() == 8,
        i <= 8,
    ensures
        xor_prefix(s, head + w.take(i as int)) == ({
            let b = xor_prefix(s, head);
            b.update(k, b[k] ^ partial_le(w, i))
        }),
    decreases i,
{
    let b = xor_prefix(s, head);
    lemma_xor_prefix_len(s, head);
    if i == 0 {
        assert(head + w.take(0) =~= head);
        let v = b[k];
        assert(v ^ 0u64 == v) by (bit_vector);
        assert(b.update(k, b[k] ^ partial_le(w, 0)) =~= b);
    } else {
        let j = (i - 1) as nat;
        lemma_xor_prefix_partial(s, head, w, k, j);
        let t = head + w.take(j as int);
        assert(head + w.take(i as int) =~= t.push(w[j as int]));
        assert((head + w.take(i as int)).drop_last() =~= t);
        assert(xor_prefix(s, head + w.take(i as int)) == xor_byte(xor_prefix(s, t), 8 * k + j, w[j as int]));
        assert((8 * k + j) / 8 == k && (8 * k + j) % 8 == j) by (nonlinear_arith)
            requires
                0 <= j < 8,
                0 <= k,
        ;
        lemma_xor_prefix_len(s, t);
        lemma_partial_le_step(b[k], w, j);
        assert(xor_prefix(s, head + w.take(i as int)) =~= b.update(k, b[k] ^ partial_le(w, i)));
    }
}

/// Absorbing whole blocks `a` then whole blocks `b` is absorbing `a ‖ b`.
pub(crate) proof fn lemma_absorb_blocks_append(s: Seq<u64>, a: Seq<u8>, b: Seq<u8>, r: nat)
    requires
        r > 0,
        a.len() as int % (r as int) == 0,
    ensures
        absorb_blocks(s, a + b, r) == absorb_blocks(absorb_blocks(s, a, r), b, r),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
    } else {
        assert(a.len() >= r) by (nonlinear_arith)
            requires
                a.len() > 0,
                a.len() as int % (r as int) == 0,
                r > 0,
        ;
        assert((a + b).take(r as int) =~= a.take(r as int));
        assert((a + b).skip(r as int) =~= a.skip(r as int) + b);
        lemma_mod_whole(a.len() as int, r as int);
        assert(a.skip(r as int).len() == a.len() - r);
        let after_first = keccak_p(xor_block(s, a.take(r as int)));
        let rest = a.skip(r as int);
        lemma_absorb_blocks_append(after_first, rest, b, r);
    }
}

/// One whole block absorbs as `keccak_p(xor_block(s, block))`.
pub(crate) proof fn lemma_absorb_one_block(s: Seq<u64>, block: Seq<u8>, r: nat)
    requires
        r > 0,
        block.len() == r,
    ensures
        absorb_blocks(s, block, r) == keccak_p(xor_block(s, block)),
{
    reveal_with_fuel(absorb_blocks, 2);
    assert(block.take(r as int) =~= block);
    assert(block.skip(r as int).len() < r);
}

/// What [`lemma_absorbed_is_blocks`] states of `m`: the byte-level absorb is the block-level one
/// over the whole blocks with the tail XORed on top.
pub(crate) open spec fn absorbed_is_blocks(m: Seq<u8>, r: nat) -> bool {
    absorbed(m, r) == ({
        let base = absorb_blocks(zero_lanes(), m.take(whole(m.len(), r) as int), r);
        if m.len() as int % (r as int) == 0 {
            base
        } else {
            xor_prefix(base, m.skip(whole(m.len(), r) as int))
        }
    })
}

/// The byte-at-a-time absorb is Algorithm 8's: the state after absorbing `m` is its whole blocks
/// absorbed block by block, with the remaining bytes XORed in on top.
pub(crate) proof fn lemma_absorbed_is_blocks(m: Seq<u8>, r: nat)
    requires
        sponge_rate(r),
    ensures
        absorbed_is_blocks(m, r),
    decreases m.len(),
{
    if m.len() == 0 {
        assert(m.take(0).len() < r);
    } else {
        lemma_absorbed_is_blocks(m.drop_last(), r);
        if (m.len() - 1) as int % (r as int) == r - 1 {
            lemma_absorbed_is_blocks_completes_block(m, r);
        } else {
            lemma_absorbed_is_blocks_extends_tail(m, r);
        }
    }
}

/// The induction hypothesis of [`lemma_absorbed_is_blocks`] as both steps use it: the state after
/// `mp` is its whole blocks absorbed, with its tail XORed on top.
proof fn lemma_absorbed_is_blocks_ih(mp: Seq<u8>, r: nat)
    requires
        sponge_rate(r),
        absorbed_is_blocks(mp, r),
    ensures
        ({
            let wp = whole(mp.len(), r) as int;
            let basep = absorb_blocks(zero_lanes(), mp.take(wp), r);
            &&& absorbed(mp, r) == xor_prefix(basep, mp.skip(wp))
            &&& basep.len() == LANES
            &&& 0 <= wp <= mp.len()
            &&& wp % (r as int) == 0
            &&& mp.len() - wp == mp.len() as int % (r as int)
        }),
{
    let ri = r as int;
    let wp = whole(mp.len(), r) as int;
    let basep = absorb_blocks(zero_lanes(), mp.take(wp), r);
    lemma_absorb_blocks_len(zero_lanes(), mp.take(wp), r);
    lemma_mod_range(mp.len() as int, ri);
    if mp.len() as int % ri == 0 {
        assert(mp.skip(wp) =~= Seq::empty());
        assert(xor_prefix(basep, mp.skip(wp)) == basep);
    }
}

/// [`lemma_absorbed_is_blocks`]'s step when the last byte of `m` completes a block.
proof fn lemma_absorbed_is_blocks_completes_block(m: Seq<u8>, r: nat)
    requires
        sponge_rate(r),
        m.len() > 0,
        (m.len() - 1) as int % (r as int) == r - 1,
        absorbed_is_blocks(m.drop_last(), r),
    ensures
        absorbed_is_blocks(m, r),
{
    let n = m.len() as int;
    let ri = r as int;
    let mp = m.drop_last();
    let b = m.last();
    let wp = whole(mp.len(), r) as int;
    let basep = absorb_blocks(zero_lanes(), mp.take(wp), r);
    assert(mp.push(b) =~= m);
    lemma_absorbed_is_blocks_ih(mp, r);
    lemma_absorbed_push(mp, b, r);
    assert(absorbed(m, r) == keccak_p(xor_byte(absorbed(mp, r), ri - 1, b)));
    lemma_mod_whole(n - 1, ri);
    lemma_mod_range(n, ri);
    assert(whole(m.len(), r) == n);
    assert(m.take(n) =~= m);
    let last = m.skip(wp);
    assert(m =~= mp.take(wp) + last);
    assert(last.len() == r);
    lemma_absorb_blocks_append(zero_lanes(), mp.take(wp), last, r);
    lemma_absorb_one_block(basep, last, r);
    lemma_xor_prefix_block(basep, last);
    assert(last.drop_last() =~= mp.skip(wp));
    assert(last.last() == b);
    assert(xor_prefix(basep, last) == xor_byte(xor_prefix(basep, mp.skip(wp)), last.len() - 1, b));
    assert(absorb_blocks(zero_lanes(), m, r) == keccak_p(xor_block(basep, last)));
}

/// [`lemma_absorbed_is_blocks`]'s step when the last byte of `m` lands inside a block.
proof fn lemma_absorbed_is_blocks_extends_tail(m: Seq<u8>, r: nat)
    requires
        sponge_rate(r),
        m.len() > 0,
        (m.len() - 1) as int % (r as int) != r - 1,
        absorbed_is_blocks(m.drop_last(), r),
    ensures
        absorbed_is_blocks(m, r),
{
    let n = m.len() as int;
    let ri = r as int;
    let mp = m.drop_last();
    let b = m.last();
    let j = (n - 1) % ri;
    let wp = whole(mp.len(), r) as int;
    let basep = absorb_blocks(zero_lanes(), mp.take(wp), r);
    assert(mp.push(b) =~= m);
    lemma_absorbed_is_blocks_ih(mp, r);
    lemma_absorbed_push(mp, b, r);
    assert(absorbed(m, r) == xor_byte(absorbed(mp, r), j, b));
    lemma_mod_range(n - 1, ri);
    lemma_mod_advance(n - 1, 1, ri);
    assert(whole(m.len(), r) == wp);
    assert(m.take(wp) =~= mp.take(wp));
    assert(m.skip(wp).drop_last() =~= mp.skip(wp));
    assert(m.skip(wp).last() == b);
    assert(m.skip(wp).len() - 1 == j);
    assert(xor_prefix(basep, m.skip(wp)) == xor_byte(xor_prefix(basep, mp.skip(wp)), j, b));
}

/// `absorb_blocks` keeps twenty-five lanes.
pub(crate) proof fn lemma_absorb_blocks_len(s: Seq<u64>, p: Seq<u8>, r: nat)
    requires
        s.len() == LANES,
    ensures
        absorb_blocks(s, p, r).len() == LANES,
    decreases p.len(),
{
    if !(r == 0 || p.len() < r) {
        let after_first = keccak_p(xor_block(s, p.take(r as int)));
        lemma_absorb_blocks_len(after_first, p.skip(r as int), r);
    }
}

/// Finalizing: the suffix byte XORed at the message's position, `0x80` at the block's last
/// byte, and one permutation take the absorbed state to the one Algorithm 8's absorbing phase
/// ends in over the padded message.
pub(crate) proof fn lemma_finalize(m: Seq<u8>, r: nat, ds: u8)
    requires
        sponge_rate(r),
        valid_suffix(ds),
    ensures
        keccak_p(xor_byte(xor_byte(absorbed(m, r), m.len() as int % (r as int), ds), r - 1, 0x80u8))
            == finalized(m, r, ds),
{
    let ri = r as int;
    let pos = m.len() as int % ri;
    let q = ri - pos;
    let p = pad(m, r, ds);
    lemma_absorbed_len(m, r);
    // The padded message is whole blocks, so its byte-level absorb is its block-level one.
    assert(p.len() == m.len() + q);
    lemma_mod_range(m.len() as int, ri);
    lemma_mod_whole(m.len() - pos, ri);
    assert(p.len() as int % ri == 0);
    lemma_absorbed_is_blocks(p, r);
    lemma_mod_range(p.len() as int, ri);
    assert(whole(p.len(), r) == p.len());
    assert(p.take(p.len() as int) =~= p);
    assert(absorbed(p, r) == finalized(m, r, ds));
    // Absorbing the padding bytes one at a time from `absorbed(m)` is the left side.
    lemma_absorb_padding(m, r, ds, q as nat);
    assert(m + p.skip(m.len() as int).take(q) =~= p);
}

/// [`lemma_finalize`]'s walk over the `q` padding bytes: after the first `i` of them the state
/// is `absorbed(m)` with the suffix XORed at `pos` (once `i >= 1`), unchanged by the zeros, and,
/// at `i == q`, with `0x80` XORed at `r - 1` and permuted.
proof fn lemma_absorb_padding(m: Seq<u8>, r: nat, ds: u8, i: nat)
    requires
        sponge_rate(r),
        valid_suffix(ds),
        i <= r - m.len() as int % (r as int),
    ensures
        ({
            let ri = r as int;
            let pos = m.len() as int % ri;
            let q = ri - pos;
            let padding = pad(m, r, ds).skip(m.len() as int);
            let s = absorbed(m, r);
            let with_ds = xor_byte(s, pos, ds);
            absorbed(m + padding.take(i as int), r) == if i == 0 {
                s
            } else if i < q {
                with_ds
            } else {
                keccak_p(xor_byte(with_ds, ri - 1, 0x80u8))
            }
        }),
    decreases i,
{
    let ri = r as int;
    let pos = m.len() as int % ri;
    let q = ri - pos;
    let padding = pad(m, r, ds).skip(m.len() as int);
    let s = absorbed(m, r);
    let with_ds = xor_byte(s, pos, ds);
    lemma_absorbed_len(m, r);
    lemma_mod_range(m.len() as int, ri);
    assert(padding.len() == q);
    assert(ds | 0u8 == ds) by (bit_vector);
    assert(0u8 | 0u8 == 0u8) by (bit_vector);
    assert(0u8 | 0x80u8 == 0x80u8) by (bit_vector);
    assert forall|t: int| 0 <= t < q implies #[trigger] padding[t] == ((if t == 0 { ds } else { 0u8 }) | (if t == q - 1 { 0x80u8 } else { 0u8 })) by {
        assert(padding[t] == pad(m, r, ds)[m.len() + t]);
    }
    if i == 0 {
        assert(m + padding.take(0) =~= m);
    } else {
        let k = (i - 1) as nat;
        lemma_absorb_padding(m, r, ds, k);
        let mk = m + padding.take(k as int);
        assert(m + padding.take(i as int) =~= mk.push(padding[k as int]));
        lemma_absorbed_push(mk, padding[k as int], r);
        assert(mk.len() == m.len() + k);
        lemma_mod_advance(m.len() as int, k as int, ri);
        lemma_absorbed_len(mk, r);
        if q == 1 {
            // One padding byte, `ds | 0x80`: two XORs at the same position.
            assert(k == 0 && pos == ri - 1);
            assert(padding[0] == ds | 0x80u8);
            let v = s[pos / 8];
            let sh = byte_shift(pos);
            assert((v ^ ((ds as u64) << sh)) ^ ((0x80u8 as u64) << sh) == v ^ (((ds | 0x80u8) as u64)
                << sh)) by (bit_vector)
                requires
                    sh < 64,
                    ds == 0x06u8 || ds == 0x1fu8,
            ;
            assert(xor_byte(with_ds, ri - 1, 0x80u8) =~= xor_byte(s, pos, padding[0]));
        } else if k == 0 {
            // The suffix byte, not at the block's end.
            assert(padding[0] == ds);
        } else if k < q - 1 {
            // A zero byte in between.
            assert(padding[k as int] == 0u8);
            lemma_xor_zero(with_ds, pos + k);
        } else {
            // The final `0x80` at `r - 1`, then the permutation.
            assert(k == q - 1 && pos + k == ri - 1);
            assert(padding[k as int] == 0x80u8);
        }
    }
}

// ---- Lemmas: squeezing -------------------------------------------------------------------------

/// Algorithm 8's block-at-a-time squeeze is the byte-indexed stream.
pub(crate) proof fn lemma_squeeze_is_stream(s: Seq<u64>, r: nat, n: nat)
    requires
        r > 0,
    ensures
        squeeze(s, r, n) == stream(s, r, n),
    decreases n,
{
    let ri = r as int;
    if n <= r {
        // One block or less: every byte is read from `s` itself (`t / r == 0`).
        assert forall|t: int| 0 <= t < n implies #[trigger] stream(s, r, n)[t] == state_byte(s, t) by {
            vstd::arithmetic::div_mod::lemma_basic_div(t, ri);
            vstd::arithmetic::div_mod::lemma_small_mod(t as nat, r);
            assert(iter_p(s, 0) == s);
        }
        assert(squeeze(s, r, n) =~= stream(s, r, n));
    } else {
        // The first `r` bytes from `s`, the rest the stream of `keccak_p(s)` shifted by `r`.
        lemma_squeeze_is_stream(keccak_p(s), r, (n - r) as nat);
        assert forall|t: int| 0 <= t < n implies #[trigger] stream(s, r, n)[t] == squeeze(s, r, n)[t] by {
            if t < ri {
                vstd::arithmetic::div_mod::lemma_basic_div(t, ri);
                vstd::arithmetic::div_mod::lemma_small_mod(t as nat, r);
                assert(iter_p(s, 0) == s);
            } else {
                // `u` is `t` one block back: the quotient is one less, the remainder the same.
                let u = t - ri;
                assert(ri + u == t);
                vstd::arithmetic::div_mod::lemma_div_plus_one(u, ri);
                vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(u, ri);
                vstd::arithmetic::div_mod::lemma_div_pos_is_pos(u, ri);
                assert(u / ri == t / ri - 1 && u % ri == t % ri && t / ri >= 1);
                lemma_iter_p_step(s, (u / ri) as nat);
                assert(stream_byte(keccak_p(s), r, u) == stream_byte(s, r, t));
                assert(squeeze(s, r, n)[t] == stream(keccak_p(s), r, (n - r) as nat)[u]);
            }
        }
        assert(squeeze(s, r, n) =~= stream(s, r, n));
    }
}

/// At a lane-aligned position `j`, `state_byte` reads byte `k` as `(s[j / 8] >> 8k) & 0xff`.
pub(crate) proof fn lemma_lane_bytes(s: Seq<u64>, j: int, k: int)
    requires
        0 <= j,
        j % 8 == 0,
        0 <= k < 8,
        j / 8 < s.len(),
    ensures
        state_byte(s, j + k) == ((s[j / 8] >> ((8 * k) as u64)) & 0xff) as u8,
{
    assert((j + k) / 8 == j / 8 && (j + k) % 8 == k) by (nonlinear_arith)
        requires
            j % 8 == 0,
            0 <= k < 8,
            0 <= j,
    ;
}

} // verus!

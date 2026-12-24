//! KECCAK-p\[1600, 24\] in portable Rust, written from FIPS 202 §3.2–§3.3 and proved in Verus to
//! compute exactly the permutation the specification transcribes (`spec::keccak_f1600`).
//!
//! The round is the standard's five step mappings in order over the twenty-five lanes
//! `a[x + 5y]`: `θ`, then `ρ` and `π` fused into a second array, `χ` back into the first, and `ι`
//! on lane `(0, 0)`. The proof holds each table (rotation offsets, `π` sources, round constants)
//! to the specification's definition by computation. Nothing branches on or is indexed by a
//! lane's value.
//!
//! The stack is not scrubbed here, so what the compiler spills of the lanes stays in the dead
//! frame.

#[cfg(verus_keep_ghost)]
use super::spec::*;
use super::LANES;
#[cfg(verus_keep_ghost)]
use vstd::compute::RangeAll;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Rounds in KECCAK-p\[1600, 24\] (§3.4: `12 + 2l` with `l = 6`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
const ROUNDS: usize = 24;

/// §3.2.5's round constants `RC` for rounds `0 .. 24`; `lemma_tables` proves each is Algorithm
/// 6's word over Algorithm 5's `rc`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
const RC: [u64; ROUNDS] = [
    0x0000_0000_0000_0001,
    0x0000_0000_0000_8082,
    0x8000_0000_0000_808a,
    0x8000_0000_8000_8000,
    0x0000_0000_0000_808b,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8009,
    0x0000_0000_0000_008a,
    0x0000_0000_0000_0088,
    0x0000_0000_8000_8009,
    0x0000_0000_8000_000a,
    0x0000_0000_8000_808b,
    0x8000_0000_0000_008b,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x0000_0000_0000_800a,
    0x8000_0000_8000_000a,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8008,
];

/// §3.2.2 Table 2: `ρ`'s rotation offset for lane `x + 5y`; `lemma_tables` proves each is the
/// offset Algorithm 2's walk assigns.
#[cfg_attr(verus_keep_ghost, verus_spec)]
const RHO: [u64; LANES] = [
    0, 1, 62, 28, 27, //
    36, 44, 6, 55, 20, //
    3, 10, 43, 25, 39, //
    41, 45, 15, 21, 8, //
    18, 2, 61, 56, 14,
];

/// §3.2.3: the lane `π` moves to position `x + 5y`, which is `(x + 3y) mod 5 + 5x`;
/// `lemma_tables` proves each entry is that.
#[cfg_attr(verus_keep_ghost, verus_spec)]
const PI: [usize; LANES] = [
    0, 6, 12, 18, 24, //
    3, 9, 10, 16, 22, //
    1, 7, 13, 19, 20, //
    4, 5, 11, 17, 23, //
    2, 8, 14, 15, 21,
];

#[cfg(verus_keep_ghost)]
verus! {

// `all_spec_ensures`: a property computed over a range yields it at each point.
broadcast use vstd::compute::all_spec_ensures;

/// The three tables are the specification's, by computation. Every lane that `π` reads for a
/// destination other than 0 has a non-zero offset, which `rotl` requires.
proof fn lemma_tables()
    ensures
        forall|ir: int| 0 <= ir < ROUNDS ==> #[trigger] RC@[ir] == round_constant(ir),
        forall|i: int| 0 <= i < LANES ==> #[trigger] RHO@[i] == rho_offset(i),
        forall|i: int| 0 <= i < LANES ==> #[trigger] RHO@[i] < 64,
        forall|i: int| 0 <= i < LANES ==> #[trigger] PI@[i] == pi_source(i),
        forall|i: int| 0 <= i < LANES ==> #[trigger] PI@[i] < LANES,
        forall|i: int| 1 <= i < LANES ==> 0 < #[trigger] RHO@[PI@[i] as int],
{
    // The interpreter cannot see this function's locals, so each closure is written inline here
    // and bound to a name below. The two copies must stay identical.
    assert((0..ROUNDS as int).all_spec(|ir: int| RC@[ir] == round_constant(ir)))
        by (compute_only);
    assert((0..LANES as int).all_spec(|i: int| RHO@[i] == rho_offset(i) && RHO@[i] < 64))
        by (compute_only);
    assert((0..LANES as int).all_spec(|i: int| PI@[i] == pi_source(i) && PI@[i] < LANES))
        by (compute_only);
    assert((1..LANES as int).all_spec(|i: int| 0 < RHO@[PI@[i] as int])) by (compute_only);
    let p_rc = |ir: int| RC@[ir] == round_constant(ir);
    let p_rho = |i: int| RHO@[i] == rho_offset(i) && RHO@[i] < 64;
    let p_pi = |i: int| PI@[i] == pi_source(i) && PI@[i] < LANES;
    let p_nz = |i: int| 0 < RHO@[PI@[i] as int];
    assert forall|ir: int| 0 <= ir < ROUNDS implies #[trigger] RC@[ir] == round_constant(ir) by {
        assert(p_rc(ir));
    }
    assert forall|i: int| 0 <= i < LANES implies #[trigger] RHO@[i] == rho_offset(i) by {
        assert(p_rho(i));
    }
    assert forall|i: int| 0 <= i < LANES implies #[trigger] RHO@[i] < 64 by {
        assert(p_rho(i));
    }
    assert forall|i: int| 0 <= i < LANES implies #[trigger] PI@[i] == pi_source(i) by {
        assert(p_pi(i));
    }
    assert forall|i: int| 0 <= i < LANES implies #[trigger] PI@[i] < LANES by {
        assert(p_pi(i));
    }
    assert forall|i: int| 1 <= i < LANES implies 0 < #[trigger] RHO@[PI@[i] as int] by {
        assert(p_nz(i));
    }
}

/// One row of `θ`: `a0` holds `θ(s)` in the rows before `y` and `s` from it on, and `a5` holds
/// `θ(s)` in row `y` too.
proof fn lemma_theta_row(s: Seq<u64>, d: Seq<u64>, a0: Seq<u64>, a5: Seq<u64>, y: int)
    requires
        0 <= y < 5,
        s.len() == LANES,
        a0.len() == LANES,
        d.len() == 5,
        forall|x: int| 0 <= x < 5 ==> #[trigger] d[x] == theta_d(s, x),
        forall|j: int| 0 <= j < 5 * y ==> #[trigger] a0[j] == theta(s)[j],
        forall|j: int| 5 * y <= j < LANES ==> #[trigger] a0[j] == s[j],
        a5 == a0.update(5 * y, a0[5 * y] ^ d[0]).update(5 * y + 1, a0[5 * y + 1] ^ d[1]).update(
            5 * y + 2,
            a0[5 * y + 2] ^ d[2],
        ).update(5 * y + 3, a0[5 * y + 3] ^ d[3]).update(5 * y + 4, a0[5 * y + 4] ^ d[4]),
    ensures
        forall|j: int| 0 <= j < 5 * (y + 1) ==> #[trigger] a5[j] == theta(s)[j],
        forall|j: int| 5 * (y + 1) <= j < LANES ==> #[trigger] a5[j] == s[j],
{
    // Lane 5y + x of row y is column x, which is the `d` it took.
    let first = 5 * y;
    assert(first % 5 == 0 && (first + 1) % 5 == 1 && (first + 2) % 5 == 2 && (first + 3) % 5 == 3
        && (first + 4) % 5 == 4);
    assert(a5[first] == theta(s)[first] && a5[first + 1] == theta(s)[first + 1] && a5[first + 2]
        == theta(s)[first + 2] && a5[first + 3] == theta(s)[first + 3] && a5[first + 4] == theta(
        s,
    )[first + 4]);
}

/// The fused `ρπ` step at destination `i` other than 0: `π` reads `ρ`'s lane `PI[i]`, which `ρ`
/// rotated by that lane's offset `RHO[PI[i]]`, a shift count other than 0.
proof fn lemma_rho_pi_lane(t: Seq<u64>, i: int)
    requires
        t.len() == LANES,
        1 <= i < LANES,
    ensures
        PI@[i] < LANES,
        0 < RHO@[PI@[i] as int] < 64,
        pi(rho(t))[i] == rotl64(t[PI@[i] as int], RHO@[PI@[i] as int] as nat),
{
    let s = PI@[i] as int;
    assert(s == pi_source(i) && s < LANES && RHO@[s] == rho_offset(s) && 0 < RHO@[s] < 64) by {
        lemma_tables();
    }
}

/// One row of `χ`: `a0` holds `χ(u)` in the rows before `y`, and `a5` in row `y` too.
proof fn lemma_chi_row(u: Seq<u64>, a0: Seq<u64>, a5: Seq<u64>, y: int)
    requires
        0 <= y < 5,
        u.len() == LANES,
        a0.len() == LANES,
        forall|j: int| 0 <= j < 5 * y ==> #[trigger] a0[j] == chi(u)[j],
        a5 == a0.update(5 * y, u[5 * y] ^ (!u[5 * y + 1] & u[5 * y + 2])).update(
            5 * y + 1,
            u[5 * y + 1] ^ (!u[5 * y + 2] & u[5 * y + 3]),
        ).update(5 * y + 2, u[5 * y + 2] ^ (!u[5 * y + 3] & u[5 * y + 4])).update(
            5 * y + 3,
            u[5 * y + 3] ^ (!u[5 * y + 4] & u[5 * y]),
        ).update(5 * y + 4, u[5 * y + 4] ^ (!u[5 * y] & u[5 * y + 1])),
    ensures
        forall|j: int| 0 <= j < 5 * (y + 1) ==> #[trigger] a5[j] == chi(u)[j],
{
    // Lane 5y + x of row y is column x of row y: the two neighbours χ reads are the row's.
    let first = 5 * y;
    assert(first % 5 == 0 && (first + 1) % 5 == 1 && (first + 2) % 5 == 2 && (first + 3) % 5 == 3
        && (first + 4) % 5 == 4);
    assert(first / 5 == y && (first + 1) / 5 == y && (first + 2) / 5 == y && (first + 3) / 5 == y
        && (first + 4) / 5 == y);
    assert(a5[first] == chi(u)[first] && a5[first + 1] == chi(u)[first + 1] && a5[first + 2]
        == chi(u)[first + 2] && a5[first + 3] == chi(u)[first + 3] && a5[first + 4] == chi(
        u,
    )[first + 4]);
}

/// §3.3, Algorithm 7 step 2: rounds `0 .. n + 1` are rounds `0 .. n` followed by `Rnd(·, n)`.
proof fn lemma_rounds_step(s: Seq<u64>, n: nat)
    ensures
        keccak_rounds(s, n + 1) == keccak_round(keccak_rounds(s, n), n as int),
{
}

} // verus!

/// A lane rotated left by `n` bits, `0 < n < 64`, written as the specification writes it.
#[cfg_attr(verus_keep_ghost, verus_spec(r => requires 0 < n < 64 ensures r == rotl64(v, n as nat)))]
#[expect(
    clippy::manual_rotate,
    reason = "the form `spec::rotl64` states and vstd reads; compiles to `rol`"
)]
#[inline(always)]
const fn rotl(v: u64, n: u64) -> u64 {
    (v << n) | (v >> (64 - n))
}

/// Whether the target's pointers are 32 bits wide.
// A function without a contract, so that Verus checks `wipe_where_narrow` for either answer and
// not only for its host's.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[inline(always)]
const fn narrow() -> bool {
    cfg!(target_pointer_width = "32")
}

/// Wipes `lanes` where pointers are 32 bits wide, and does nothing elsewhere. Where a register
/// holds a lane, a wipe would make the compiler store the array, and would not reach the spill
/// slots.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(lanes)@.len() == old(lanes)@.len(),
))]
#[inline(always)]
fn wipe_where_narrow(lanes: &mut [u64]) {
    if narrow() {
        crate::secret::wipe_lanes(lanes);
    }
}

/// One round `Rnd(A, i_r) = ι(χ(π(ρ(θ(A)))), i_r)` (§3.3, Algorithm 7 step 2) on the lanes in
/// place. The last round wipes its array `b`, where [`wipe_where_narrow`] wipes.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        ir < ROUNDS,
    ensures
        final(a)@ == keccak_round(old(a)@, ir as int),
))]
#[expect(
    clippy::many_single_char_names,
    reason = "`a`, `b`, `c`, `d` are §3.2's names"
)]
#[expect(
    clippy::too_many_lines,
    reason = "the length is proof; the code is four short steps"
)]
#[inline(always)]
fn round(a: &mut [u64; LANES], ir: usize) {
    // θ (§3.2.1).
    let c = [
        a[0] ^ a[5] ^ a[10] ^ a[15] ^ a[20],
        a[1] ^ a[6] ^ a[11] ^ a[16] ^ a[21],
        a[2] ^ a[7] ^ a[12] ^ a[17] ^ a[22],
        a[3] ^ a[8] ^ a[13] ^ a[18] ^ a[23],
        a[4] ^ a[9] ^ a[14] ^ a[19] ^ a[24],
    ];
    let d = [
        c[4] ^ rotl(c[1], 1),
        c[0] ^ rotl(c[2], 1),
        c[1] ^ rotl(c[3], 1),
        c[2] ^ rotl(c[4], 1),
        c[3] ^ rotl(c[0], 1),
    ];
    proof! {
        assert forall|x: int| 0 <= x < 5 implies #[trigger] c@[x] == theta_c(old(a)@, x) by {}
        assert forall|x: int| 0 <= x < 5 implies #[trigger] d@[x] == theta_d(old(a)@, x) by {}
    }
    let mut y = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            y <= 5,
            forall|x: int| 0 <= x < 5 ==> #[trigger] d@[x] == theta_d(old(a)@, x),
            forall|j: int| 0 <= j < 5 * y ==> #[trigger] a@[j] == theta(old(a)@)[j],
            forall|j: int| 5 * y <= j < LANES ==> #[trigger] a@[j] == old(a)@[j],
        decreases 5 - y,
    ))]
    while y < 5 {
        proof_decl! {
            let ghost a0 = a@;
        }
        let r = 5 * y;
        a[r] ^= d[0];
        a[r + 1] ^= d[1];
        a[r + 2] ^= d[2];
        a[r + 3] ^= d[3];
        a[r + 4] ^= d[4];
        proof! {
            lemma_theta_row(old(a)@, d@, a0, a@, y as int);
        }
        y += 1;
    }
    proof! {
        assert(a@ =~= theta(old(a)@));
    }
    // ρ then π (§3.2.2, §3.2.3); lane 0 stays where it is, with offset 0.
    proof_decl! {
        let ghost t = a@;
    }
    let mut b = [0u64; LANES];
    b[0] = a[0];
    proof! {
        assert(pi_source(0) == 0 && rho_offset(0) == 0) by {
            lemma_tables();
        }
    }
    let mut i = 1usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i <= LANES,
            a@ == t,
            t.len() == LANES,
            forall|j: int| 0 <= j < i ==> #[trigger] b@[j] == pi(rho(t))[j],
        decreases LANES - i,
    ))]
    while i < LANES {
        proof! {
            lemma_rho_pi_lane(t, i as int);
        }
        let src = PI[i];
        b[i] = rotl(a[src], RHO[src]);
        i += 1;
    }
    proof! {
        assert(b@ =~= pi(rho(t)));
    }
    // χ (§3.2.4), a row at a time.
    proof_decl! {
        let ghost u = b@;
    }
    let mut y = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            y <= 5,
            b@ == u,
            u.len() == LANES,
            forall|j: int| 0 <= j < 5 * y ==> #[trigger] a@[j] == chi(u)[j],
        decreases 5 - y,
    ))]
    while y < 5 {
        proof_decl! {
            let ghost a0 = a@;
        }
        let r = 5 * y;
        let (b0, b1, b2, b3, b4) = (b[r], b[r + 1], b[r + 2], b[r + 3], b[r + 4]);
        a[r] = b0 ^ (!b1 & b2);
        a[r + 1] = b1 ^ (!b2 & b3);
        a[r + 2] = b2 ^ (!b3 & b4);
        a[r + 3] = b3 ^ (!b4 & b0);
        a[r + 4] = b4 ^ (!b0 & b1);
        proof! {
            lemma_chi_row(u, a0, a@, y as int);
        }
        y += 1;
    }
    proof! {
        assert(a@ =~= chi(u));
    }
    // ι (§3.2.5).
    a[0] ^= RC[ir];
    proof! {
        assert(RC@[ir as int] == round_constant(ir as int)) by {
            lemma_tables();
        }
        assert(a@ =~= iota(chi(u), ir as int));
    }
    // After the last round only: the inlined rounds can share one `b`, which each writes over.
    if ir + 1 == ROUNDS {
        wipe_where_narrow(&mut b);
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// The contract of the routines for two states can be met.
proof fn lemma_pair_has_a_result(a: Seq<u64>) -> (b: Seq<u64>)
    ensures
        b.len() == 50,
        super::group(b, 0) == keccak_p(super::group(a, 0)),
        super::group(b, 1) == keccak_p(super::group(a, 1)),
{
    let (first, second) = (keccak_p(super::group(a, 0)), keccak_p(super::group(a, 1)));
    assert(super::group(first + second, 0) =~= first && super::group(first + second, 1) =~= second);
    first + second
}

} // verus!

/// KECCAK-p\[1600, 24\] on the twenty-five lanes `a[x + 5y]`, in place.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(a)@ == keccak_p(old(a)@),
))]
#[inline]
pub(crate) fn keccak_f1600(a: &mut [u64; LANES]) {
    let mut ir = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ir <= ROUNDS,
            a@ == keccak_rounds(old(a)@, ir as nat),
        decreases ROUNDS - ir,
    ))]
    while ir < ROUNDS {
        proof! {
            lemma_rounds_step(old(a)@, ir as nat);
        }
        round(a, ir);
        ir += 1;
    }
    proof! {
        reveal(keccak_p_lane);
        assert(a@ =~= keccak_p(old(a)@));
    }
}


//! The relation that a score must meet on dealt masks, its entries, its rows and its folding.
//!
//! The 405 entries stand in the order of at. A proof is the 405 masked entries x - r(0) (10 bytes each), the 96 sums
//! (30 bits each) and 19 elements of K (30 bytes each). Its 462 masks are those of the entries, in order, and then three
//! for each of the 18 values of the levels and for the last place. The first call has the label pingo/dealt-rows and the
//! parts name, o and chi (2 bytes each) and the first 309 masked entries. The call pingo/dealt-sums gives 125 weights in
//! the order of rule, and the chain of the folding has the label pingo/dealt-fold. The 437 places are the direction,
//! kappa, the pad, the 27 roots, e_0 to e_15, both wraps, the carry, r_1, r_2, the radius, psi_1 and the last place.
pub(crate) mod rows;

use super::attempt::Fixed;
use super::attempt::LIMB_BITS;
use super::attempt::LIMITS;
use super::fold;
use super::fold::Claim;
use super::fp;
use super::fp::Ext;
use super::fp::Fp;
use super::gf::Big;
use crate::Abort;
use core::hint::black_box;
use glaze::draw::Draw;
use glaze::fixed;
use glaze::ring;
use mldsa::keccak::Stream;
use mldsa::keccak::Xof;
use pingo::hash::Digest;
use pingo::params::DIM;
use pingo::params::Derived;
use pingo::params::ENDS;
use pingo::params::KAPPA;
use pingo::params::LN2_WIDE;
use pingo::params::SCORE_BITS;
use pingo::params::SHELLS;
use pingo::relation::NORM;
use pingo::relation::put;
use pingo::relation::within;
use pingo::squares;
use pingo::squares::Scan;
use pingo::wire::Reader;
use rows::Drawn;
use rows::ROWS;
use rows::Scale;
use zeroize::Zeroizing;

/// Entries of a leaf: the direction and both limbs.
pub const LEAF: usize = 259;
/// All entries of a proof.
pub const ENTRIES: usize = 405;
/// Elements of K in a folding.
pub const FOLD: usize = 19;
/// Sharings that a proof takes.
pub const MASKS: usize = ENTRIES + 3 * FOLD;
/// Bytes of a proof, without salt and path.
pub const BODY: usize = fp::BYTES * ENTRIES + SCALE.len() + fp::EXT_BYTES * FOLD;
/// What a sent score adds, so that the carry is a bit.
pub const LIFT: i64 = 1 << 12;
const SCALE: Scale = Scale { b0: 1 << 24, bits: 30 };
const LEVELS: usize = 9;
const EQUATIONS: usize = rule::ROWS + ROWS;
const FOLDING: &str = "pingo/dealt-fold";
/// Bits below the top part psi of the product, and below its middle part.
const CUT: u32 = 36;
const LOW: u32 = 19;
/// The scale of the gap.
const GAP: u32 = 25;
const LIMB_SCAN: Scan = Scan { bits: 34, tries: 51 };
const GAP_SCAN: Scan = Scan { bits: 30, tries: 71 };

/// Places of the entries.
pub mod at {
    /// u_1 and u_2.
    pub const U: usize = 257;
    /// The radius.
    pub const RADIUS: usize = 259;
    /// The pad.
    pub const PAD: usize = 260;
    /// psi.
    pub const PRODUCT: usize = 261;
    /// psi_1.
    pub const HIGH: usize = 262;
    /// psi_2.
    pub const LOW: usize = 263;
    /// Three roots for each of (R1), (R3) twice, (R4), (R5), (R6), the range in (R7), (R8) and (R9).
    pub const ROOTS: usize = 264;
    /// The wraps w_1 and w_2. All entries before them are tested by the rows.
    pub const WRAP: usize = 291;
    /// The shell bits e_1 to e_15.
    pub const SHELL: usize = 293;
    /// The carry w'.
    pub const CARRY: usize = 308;
    /// The row masks.
    pub const ROWS: usize = 309;
}

/// The equations, by the places of their weights.
pub mod rule {
    /// (R1).
    pub const NORM: usize = 0;
    /// (R3), for the first limb and then the second.
    pub const LIMB: usize = 1;
    /// (R4).
    pub const RADIUS: usize = 3;
    /// (R5).
    pub const PAD_LONG: usize = 4;
    /// (R6).
    pub const PAD_SHORT: usize = 5;
    /// (R7), the parts of the product.
    pub const SPLIT: usize = 6;
    /// (R7), the range of psi_1.
    pub const HIGH: usize = 7;
    /// (R8).
    pub const UP: usize = 8;
    /// (R9).
    pub const DOWN: usize = 9;
    /// (R2), for e_0 to e_15, both wraps and the carry.
    pub const BIT: usize = 10;
    /// (R11).
    pub const ROWS: usize = 29;
}

/// What the rows take off an entry.
const fn centre(i: usize) -> i64 {
    if i == at::U || i == at::U + 1 || i == at::RADIUS || i == at::HIGH {
        1 << 16
    } else if i == at::LOW {
        1 << 18
    } else {
        0
    }
}

/// The integers that a row of the table fixes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Numbers {
    /// B on the scale of kappa.
    pub b: i64,
    /// b^2 delta / 16, rounded to nearest.
    pub half: i64,
    /// 2^25 (1 + 0.0232 b / 2^14 + 1.2 10^-5 / delta), rounded down.
    pub theta: i64,
}

impl Numbers {
    /// From the numbers of the base.
    pub fn new(d: &Derived) -> Numbers {
        let b = d.b as i128;
        let wide = (1i128 << 65)
            + fixed::mul_div(232 * b, 1 << 51, 10_000)
            + fixed::mul_div(12 << 73, 1 << 100, 1_000_000 * (LN2_WIDE >> 26));
        Numbers {
            b: d.b,
            half: fixed::mul_shift(b * b, LN2_WIDE >> 20, 118) as i64,
            theta: (wide >> 40) as i64,
        }
    }
}

/// What prover and checkers know of one proof.
#[derive(Clone, Copy)]
pub struct Statement<'a> {
    /// The name of the proof: pid, block, prover, content, attempt and commitment hash, as bytes.
    pub name: &'a [u8],
    /// The challenge, with coefficients in {-1, 0, 1}.
    pub c: &'a [i64; 256],
    /// The rotation times 2^22, rounded, row by row.
    pub rotation: &'a [i32],
    /// The shifts of both limbs.
    pub shifts: [u32; 2],
    /// The score that the prover sent, o = n + 2^12 - rho mod 2^13.
    pub sent: u16,
    /// The bits chi, below 2^13.
    pub chi: u16,
}

/// What the prover knows.
#[cfg_attr(any(test, feature = "lab"), derive(Clone, Copy))]
pub struct Witness<'a> {
    /// The rounded direction.
    pub a: &'a [i64; DIM],
    /// Both limbs.
    pub u: [u32; 2],
    /// The shell.
    pub shell: usize,
    /// The radius times 2^12, rounded.
    pub radius: i64,
    /// The coefficients 0 to 127 of kappa.
    pub kappa: &'a [i64; KAPPA],
    /// The rounded score n.
    pub score: i64,
    /// The mask rho of the attempt.
    pub mask: u16,
    /// The twin bits of the block.
    pub twins: u16,
}

/// The masked entries of a leaf, from the first 259 values of zero.
pub fn masked_leaf(f: &Fixed, zero: &[Fp]) -> Zeroizing<Vec<Fp>> {
    let mut out = Zeroizing::new(Vec::with_capacity(LEAF));
    for i in 0..DIM {
        out.push(Fp::signed(f.base.a[i] as i128) - zero[i]);
    }
    out.push(Fp::small(f.u[0] as u64) - zero[at::U]);
    out.push(Fp::small(f.u[1] as u64) - zero[at::U + 1]);
    out
}

/// Writes the roots number g, for 4 x + 1. A range that fails takes the roots of 1.
fn roots(out: &mut [i128], g: usize, x: i128, scan: Scan, bad: &mut u128) {
    let n = (within(x, scan.bits - 2, bad) << 2) | 1;
    put(out, at::ROOTS + 3 * g, &squares::three(n as u64, scan), n, bad);
}

/// kappa c, and its squared norm.
fn turned(c: &[i64; 256], kappa: &[i64; KAPPA]) -> (Zeroizing<[i64; 256]>, i128) {
    let mut full = Zeroizing::new([0i64; 256]);
    full[0] = kappa[0];
    for t in 1..KAPPA {
        full[t] = kappa[t];
        full[256 - t] = kappa[t].wrapping_neg();
    }
    let (kc, mut long) = (Zeroizing::new(ring::mul_sparse(c, &full)), 0i128);
    for i in 0..256 {
        long = long.wrapping_add((kc[i] as i128).wrapping_mul(kc[i] as i128));
    }
    (kc, long)
}

/// <(kappa c, pad), rotation a>.
fn product(rotation: &[i32], kc: &[i64; 256], pad: i64, a: &[i64; DIM]) -> i128 {
    let mut out = 0i128;
    for i in 0..DIM {
        let (row, mut sum) = (&rotation[i * DIM..(i + 1) * DIM], 0i64);
        for j in 0..DIM {
            sum = sum.wrapping_add((row[j] as i64).wrapping_mul(a[j]));
        }
        let k = if i < 256 { kc[i] } else { pad };
        out = out.wrapping_add((sum as i128).wrapping_mul(k as i128));
    }
    out
}

/// Writes the shell bits, and gives the largest limbs and the end of the shell.
fn shell(out: &mut [i128], shell: usize, bad: &mut u128) -> [i64; 3] {
    let (mut most, mut named) = ([0i64; 3], 0i64);
    for l in 0..SHELLS {
        let other = (shell ^ l) as i64;
        let here = black_box(!((other | other.wrapping_neg()) >> 63));
        most[0] |= here & (LIMITS[0][l] as i64 - 1);
        most[1] |= here & (LIMITS[1][l] as i64 - 1);
        most[2] |= here & ENDS[l];
        named |= here;
        if l > 0 {
            out[at::SHELL + l - 1] = (here & 1) as i128;
        }
    }
    *bad |= !named as u128;
    most
}

/// Writes the direction, and gives its squared norm.
fn direction(out: &mut [i128], a: &[i64; DIM]) -> i64 {
    let mut norm = 0i64;
    for i in 0..DIM {
        out[i] = a[i] as i128;
        norm = norm.wrapping_add(a[i].wrapping_mul(a[i]));
    }
    norm
}

/// Writes both limbs with their wraps and roots.
fn limbs(out: &mut [i128], u: &[u32; 2], shifts: &[u32; 2], most: &[i64; 3], bad: &mut u128) {
    for t in 0..2 {
        let sum = u[t].wrapping_add(shifts[t]) as i128;
        let rank = sum & ((1 << LIMB_BITS) - 1);
        out[at::U + t] = u[t] as i128;
        out[at::WRAP + t] = sum >> LIMB_BITS;
        roots(out, 1 + t, rank.wrapping_mul((most[t] as i128).wrapping_sub(rank)), LIMB_SCAN, bad);
    }
}

/// The entries before the row masks, and whether they meet all equations. The verdict is opened. Coefficients of the
/// direction and of kappa, the radius and the score lie below 2^20 in size, and entries of the rotation below 2^25.
fn entries(n: &Numbers, st: Statement, w: &Witness) -> (Zeroizing<Vec<i128>>, bool) {
    let (mut out, mut bad) = (Zeroizing::new(vec![0i128; at::ROWS]), 0u128);
    let ((kc, long), norm) = (turned(st.c, w.kappa), direction(&mut out, w.a));
    let room = within((n.b as i128 * n.b as i128).wrapping_sub(long), 62, &mut bad) as i128;
    let pad = fixed::isqrt(room as u128) as i128;
    let y = product(st.rotation, &kc, pad as i64, w.a).wrapping_add(1 << (CUT - 1));
    let (psi, high) = (y >> CUT, (y >> LOW) & ((1 << LIMB_BITS) - 1));
    let gap = ((w.score as i128) << GAP)
        .wrapping_add(n.half as i128)
        .wrapping_add(psi.wrapping_mul(w.radius as i128));
    let carry = (st.sent as i64).wrapping_add(w.mask as i64).wrapping_sub(w.score).wrapping_sub(LIFT);
    bad |= (carry & !(1 << SCORE_BITS)) as u128 | (w.mask ^ w.twins ^ st.chi) as u128;
    let most = shell(&mut out, w.shell, &mut bad);
    limbs(&mut out, &w.u, &st.shifts, &most, &mut bad);
    out[at::RADIUS] = w.radius as i128;
    out[at::PAD] = pad;
    out[at::PRODUCT] = psi;
    out[at::HIGH] = high;
    out[at::LOW] = y & ((1 << LOW) - 1);
    out[at::CARRY] = (carry >> SCORE_BITS) as i128;
    let (inside, left) =
        (w.radius.wrapping_mul(most[2].wrapping_sub(w.radius)), room.wrapping_sub(pad.wrapping_mul(pad)));
    roots(&mut out, 0, (NORM * NORM).wrapping_sub(norm) as i128, squares::NORM, &mut bad);
    roots(&mut out, 3, inside as i128, squares::RADIUS, &mut bad);
    roots(&mut out, 4, left, squares::PAD, &mut bad);
    roots(&mut out, 5, pad.wrapping_add(pad).wrapping_sub(left), squares::PAD, &mut bad);
    roots(&mut out, 6, high.wrapping_mul(((1 << LIMB_BITS) - 1i128).wrapping_sub(high)), LIMB_SCAN, &mut bad);
    roots(&mut out, 7, (n.theta as i128).wrapping_sub(gap), GAP_SCAN, &mut bad);
    roots(&mut out, 8, (n.theta as i128).wrapping_add(gap), GAP_SCAN, &mut bad);
    (out, ct::open(black_box(bad) == 0))
}

/// The first count coefficients of x c, for a public c with coefficients in {-1, 0, 1}.
fn spin(x: &[Fp], c: &[i64; 256], count: usize) -> Zeroizing<Vec<Fp>> {
    let mut sums = Zeroizing::new(vec![0i128; count]);
    for e in 0..256 {
        if c[e] != 0 {
            for i in 0..count {
                let term = x[(i + 256 - e) % 256].value() as i128;
                let up = (c[e] > 0) == (i >= e);
                sums[i] = if up { sums[i].wrapping_add(term) } else { sums[i].wrapping_sub(term) };
            }
        }
    }
    // Room for one more value, so that no block with secrets is moved.
    let mut out = Zeroizing::new(Vec::with_capacity(count + 1));
    for i in 0..count {
        out.push(Fp::signed(sums[i]));
    }
    out
}

/// The row vector k times the rotation, on limbs of 27 bits: 257 products with entries below 2^25 sum to less than 2^63.
fn turn(k: &[Fp], rotation: &[i32]) -> Zeroizing<Vec<Fp>> {
    let mut sums = Zeroizing::new([[0i64; DIM]; 3]);
    for i in 0..DIM {
        let row = &rotation[i * DIM..(i + 1) * DIM];
        for l in 0..3 {
            let limb = ((k[i].value() >> (27 * l)) as i32 & ((1 << 27) - 1)) as i64;
            for p in 0..DIM {
                sums[l][p] = sums[l][p].wrapping_add(limb.wrapping_mul(row[p] as i64));
            }
        }
    }
    let mut out = Zeroizing::new(Vec::with_capacity(DIM));
    for p in 0..DIM {
        let low = ((sums[1][p] as i128) << 27).wrapping_add(sums[0][p] as i128);
        out.push(Fp::signed(low.wrapping_add((sums[2][p] as i128) << 54)));
    }
    out
}

/// The places of direction, kappa, pad and roots.
fn squares(st: Statement, b: &[Ext], x: &[Fp], kappa: &[Fp], c: &mut Claim) {
    let (four, mut full) = (Fp::small(4), Zeroizing::new(vec![Fp::ZERO; 256]));
    full[0] = kappa[0];
    for t in 1..KAPPA {
        full[t] = kappa[t];
        full[256 - t] = -kappa[t];
    }
    let mut k = spin(&full, st.c, 256);
    // <kappa, form> is the squared norm of kappa c, once the coefficients from 1 on count twice.
    let form = spin(&k, &ring::adjoint_int(st.c), KAPPA);
    k.push(x[at::PAD]);
    let (turned, norm) = (turn(&k, st.rotation), b[rule::NORM].scale(four));
    for i in 0..DIM {
        c.push(x[i], norm.scale(x[i]) + b[rule::SPLIT].scale(turned[i]));
    }
    let pads = (b[rule::PAD_LONG] + b[rule::PAD_SHORT]).scale(four);
    for t in 0..KAPPA {
        c.push(kappa[t], pads.scale(if t == 0 { form[t] } else { form[t] + form[t] }));
    }
    c.push(x[at::PAD], pads.scale(x[at::PAD]));
    for g in 0..9 {
        let weight = b[if g < rule::SPLIT { g } else { g + 1 }];
        let signed = if g == rule::NORM || g == rule::PAD_LONG { weight } else { -weight };
        for i in at::ROOTS + 3 * g..at::ROOTS + 3 * g + 3 {
            c.push(x[i], signed.scale(x[i]));
        }
    }
}

/// The places of the bits. It gives the largest limbs and the end that the shell bits name.
fn bits(b: &[Ext], x: &[Fp], c: &mut Claim) -> Zeroizing<[Fp; 3]> {
    let (mut first, mut most) = (Fp::ONE, Zeroizing::new([Fp::ZERO; 3]));
    for l in 1..SHELLS {
        first = first - x[at::SHELL + l - 1];
    }
    for l in 0..SHELLS {
        let e = if l == 0 { first } else { x[at::SHELL + l - 1] };
        bit(b[rule::BIT + l], e, c);
        most[0] = most[0] + Fp::small(LIMITS[0][l] as u64 - 1) * e;
        most[1] = most[1] + Fp::small(LIMITS[1][l] as u64 - 1) * e;
        most[2] = most[2] + Fp::small(ENDS[l] as u64) * e;
    }
    bit(b[rule::BIT + SHELLS], x[at::WRAP], c);
    bit(b[rule::BIT + SHELLS + 1], x[at::WRAP + 1], c);
    bit(b[rule::BIT + SHELLS + 2], x[at::CARRY], c);
    most
}

/// The equation e^2 = e.
pub(crate) fn bit(weight: Ext, e: Fp, c: &mut Claim) {
    let weighed = weight.scale(e);
    c.push(e, weighed);
    c.z = c.z + weighed;
}

/// 2^25 n + half, from the sent score, the twins, chi and the carry.
fn known(n: &Numbers, st: Statement, x: &[Fp], twins: &[Fp]) -> Fp {
    let mut score = Fp::signed(st.sent as i128 - LIFT as i128) - Fp::small(1 << SCORE_BITS) * x[at::CARRY];
    for l in 0..SCORE_BITS {
        let beta = if (st.chi >> l) & 1 == 1 { Fp::ONE - twins[l] } else { twins[l] };
        score = score + Fp::small(1 << l) * beta;
    }
    Fp::small(1 << GAP) * score + Fp::signed(n.half as i128)
}

/// The claim on all equations but the rows, for the weights b.
fn claim(n: &Numbers, st: Statement, b: &[Ext], x: &[Fp], kappa: &[Fp], twins: &[Fp], last: Ext) -> Claim {
    let (mut c, four) = (Claim::new(LEVELS), Fp::small(4));
    let (radius, pad, psi, high) = (x[at::RADIUS], x[at::PAD], x[at::PRODUCT], x[at::HIGH]);
    squares(st, b, x, kappa, &mut c);
    let most = bits(b, x, &mut c);
    for t in 0..2 {
        let rank =
            x[at::U + t] + Fp::small(st.shifts[t] as u64) - Fp::small(1 << LIMB_BITS) * x[at::WRAP + t];
        c.push(rank, b[rule::LIMB + t].scale(four * (most[t] - rank)));
    }
    let both = (b[rule::DOWN] - b[rule::UP]).scale(four * psi);
    c.push(radius, b[rule::RADIUS].scale(four * (most[2] - radius)) + both);
    c.push(high, b[rule::HIGH].scale(four * (Fp::small((1 << LIMB_BITS) - 1) - high)));
    c.close(last);
    let (b2, theta) = (4 * n.b as i128 * n.b as i128, Fp::signed(4 * n.theta as i128 + 1));
    let parts =
        Fp::small(1 << CUT) * psi + Fp::small(1 << LOW) * high + x[at::LOW] - Fp::small(1 << (CUT - 1));
    let known = four * known(n, st, x, twins);
    c.z = c.z + b[rule::NORM].scale(Fp::small((4 * NORM * NORM + 1) as u64))
        - (b[rule::LIMB] + b[rule::LIMB + 1] + b[rule::RADIUS] + b[rule::HIGH])
        + b[rule::PAD_LONG].scale(Fp::signed(b2 + 1))
        + b[rule::PAD_SHORT].scale(Fp::signed(b2 - 1) - Fp::small(8) * pad)
        + b[rule::SPLIT].scale(parts)
        + b[rule::UP].scale(known - theta)
        - b[rule::DOWN].scale(known + theta);
    c
}

/// The first call, up to the row masks.
fn opening(st: Statement, masked: &[u8]) -> Xof {
    let mut x = Xof::labelled(b"pingo/dealt-rows");
    x.absorb_string(st.name);
    x.absorb_string(&st.sent.to_le_bytes());
    x.absorb_string(&st.chi.to_le_bytes());
    x.absorb_string(masked);
    x
}

fn weights(h: &Digest, sums: &[u8]) -> (Digest, Vec<Ext>) {
    rows::weights("pingo/dealt-sums", h, sums, EQUATIONS)
}

/// Appends values less their masks.
pub(crate) fn mask(x: &[Fp], zero: &[Fp], out: &mut Vec<u8>) {
    for i in 0..x.len() {
        (x[i] - zero[i]).encode(out);
    }
}

/// Integers as residues.
pub(crate) fn lift(v: &[i64]) -> Zeroizing<Vec<Fp>> {
    let mut out = Zeroizing::new(Vec::with_capacity(v.len()));
    for i in 0..v.len() {
        out.push(Fp::signed(v[i] as i128));
    }
    out
}

/// Bits as residues.
fn spread(bits: u16) -> Zeroizing<Vec<Fp>> {
    let mut out = Zeroizing::new(Vec::with_capacity(SCORE_BITS));
    for l in 0..SCORE_BITS {
        out.push(Fp::small((bits >> l) as u64 & 1));
    }
    out
}

/// Appends row masks, sums and folding to the masked entries.
fn close(c: Claim, h: Digest, drawn: &Drawn, zero: &[Fp], out: &mut Vec<u8>) {
    out.extend_from_slice(&drawn.masked);
    out.extend_from_slice(&drawn.sums);
    fold::put(&fold::prove(FOLDING, LEVELS, c, h, &zero[ENTRIES..]), out);
}

/// The proof, under the 462 values r(0) of the block's deal. It gives Own if the entries fail their test or the rows
/// run out.
pub fn prove(n: &Numbers, st: Statement, w: Witness, zero: &[Fp], d: &mut Draw) -> Result<Vec<u8>, Abort> {
    let (entries, holds) = entries(n, st, &w);
    if !holds {
        return Err(Abort::Own);
    }
    let mut x = Zeroizing::new(Vec::with_capacity(at::ROWS));
    let mut short = Zeroizing::new(Vec::with_capacity(at::WRAP));
    for i in 0..at::ROWS {
        x.push(Fp::signed(entries[i]));
    }
    for i in 0..at::WRAP {
        short.push((entries[i] as i64).wrapping_sub(centre(i)));
    }
    let mut out = Zeroizing::new(Vec::with_capacity(BODY));
    mask(&x, zero, &mut out);
    let drawn = rows::draw(SCALE, &opening(st, &out), &short, &zero[at::ROWS..], d)?;
    ct::open_slice(&out);
    let (h, b) = weights(&drawn.h, &drawn.sums);
    let c = claim(n, st, &b, &x, &lift(w.kappa), &spread(w.twins), Ext::at(zero, MASKS - 3));
    close(c, h, &drawn, zero, &mut out);
    Ok(out.to_vec())
}

/// A proof that has passed the tests on its form.
pub struct Body {
    bytes: Vec<u8>,
    masked: Vec<Fp>,
    sums: Vec<i64>,
    folding: Vec<Ext>,
}

/// Reads count residues.
pub fn residues(r: &mut Reader, count: usize) -> Result<Vec<Fp>, Abort> {
    let bytes = r.take(fp::BYTES * count)?;
    let (mut out, mut fine) = (Vec::with_capacity(count), true);
    for i in 0..count {
        let mut b = [0u8; fp::BYTES];
        b.copy_from_slice(&bytes[fp::BYTES * i..fp::BYTES * (i + 1)]);
        match Fp::decode(&b) {
            Some(x) => out.push(x),
            None => fine = false,
        }
    }
    if fine { Ok(out) } else { Err(Abort::Malformed) }
}

/// Reads count elements of K.
pub fn elements(r: &mut Reader, count: usize) -> Result<Vec<Ext>, Abort> {
    let (all, mut out) = (residues(r, 3 * count)?, Vec::with_capacity(count));
    for i in 0..count {
        out.push(Ext::at(&all, 3 * i));
    }
    Ok(out)
}

/// Reads a proof, and tests lengths, residues and the bound on the sums.
pub fn read(bytes: &[u8]) -> Result<Body, Abort> {
    let mut r = Reader::new(bytes);
    let masked = residues(&mut r, ENTRIES)?;
    let sums = r.take(SCALE.len())?;
    let folding = elements(&mut r, FOLD)?;
    r.done()?;
    Ok(Body { bytes: bytes.to_vec(), masked, sums: SCALE.read(sums)?, folding })
}

impl Body {
    /// The masked entries of the leaf.
    pub fn leaf(&self) -> &[Fp] {
        &self.masked[..LEAF]
    }

    /// The points of the entries, h_0 and the points of the gaps of the rows.
    fn points(&self, st: Statement, masks: &[Fp]) -> (Zeroizing<Vec<Fp>>, Digest, Zeroizing<Vec<Fp>>) {
        let mut x = Zeroizing::new(Vec::with_capacity(ENTRIES));
        let mut short = Zeroizing::new(Vec::with_capacity(at::WRAP));
        for i in 0..ENTRIES {
            x.push(self.masked[i] + masks[i]);
        }
        for i in 0..at::WRAP {
            short.push(x[i] - Fp::small(centre(i) as u64));
        }
        let (cut, end) = (fp::BYTES * at::ROWS, fp::BYTES * ENTRIES);
        let fixed = opening(st, &self.bytes[..cut]);
        let (h, gaps) = rows::gaps(&fixed, &self.bytes[cut..end], &short, &x[at::ROWS..], &self.sums);
        (x, h, gaps)
    }

    fn sums(&self) -> &[u8] {
        &self.bytes[fp::BYTES * ENTRIES..fp::BYTES * ENTRIES + SCALE.len()]
    }
}

/// Takes weighted gaps, each of which should be zero, from Z.
pub(crate) fn less(c: &mut Claim, b: &[Ext], gaps: &[Fp]) {
    for t in 0..gaps.len() {
        c.z = c.z - b[t].scale(gaps[t]);
    }
}

/// A checker's point of the check value, from its 462 points r(j), 128 points of kappa and 13 points of the twins.
pub fn point(n: &Numbers, st: Statement, body: &Body, masks: &[Fp], kappa: &[Fp], twins: &[Fp]) -> Ext {
    let (x, h, gaps) = body.points(st, masks);
    let (h, b) = weights(&h, body.sums());
    let mut c = claim(n, st, &b, &x, kappa, twins, Ext::at(masks, MASKS - 3));
    less(&mut c, &b[rule::ROWS..], &gaps);
    fold::point(FOLDING, LEVELS, &c, h, &body.folding, &masks[ENTRIES..])
}

/// A checker's point of one prover's part of the check value in L, from its 13 points in B of the mask of the attempt
/// and of the twins of the block. It reads 13 weights from the stream in turn.
pub fn small(chi: u16, mask: &[u8], twins: &[u8], weights: &mut Stream) -> Big {
    let mut out = Big::ZERO;
    for l in 0..SCORE_BITS {
        let gap = mask[l] ^ twins[l] ^ ((chi >> l) as u8 & 1);
        out = out.plus(&Big::draw(weights).times_small(gap));
    }
    out
}

/// Prover and checker with rules left out, on entries of any size, for tests of soundness.
#[cfg(any(test, feature = "lab"))]
pub mod lab {
    use super::*;

    /// The rules that are left out.
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
    pub struct Dropped {
        /// One bit for each equation, by its place in rule. The bit at rule::ROWS stands for all rows.
        pub equations: u32,
    }

    fn weights(h: &Digest, sums: &[u8], off: Dropped) -> (Digest, Vec<Ext>) {
        let (h, mut b) = super::weights(h, sums);
        let out = |i: &usize| (off.equations >> (*i).min(rule::ROWS)) & 1 == 1;
        (0..EQUATIONS).filter(out).for_each(|i| b[i] = Ext::ZERO);
        (h, b)
    }

    /// The entries as the program gives them, whether they hold or not.
    pub fn entries(n: &Numbers, st: Statement, w: Witness) -> Vec<Fp> {
        super::entries(n, st, &w).0.iter().map(|&x| Fp::signed(x)).collect()
    }

    /// The proof for any 309 entries. An entry past 2^50 fails the rows at once, unless they are left out.
    pub fn prove(
        n: &Numbers,
        st: Statement,
        w: Witness,
        x: &[Fp],
        zero: &[Fp],
        d: &mut Draw,
        off: Dropped,
    ) -> Result<Vec<u8>, Abort> {
        let mut out = Vec::new();
        mask(x, zero, &mut out);
        let short: Vec<i128> = (0..at::WRAP).map(|i| x[i].centred() - centre(i) as i128).collect();
        let drawn = if (off.equations >> rule::ROWS) & 1 == 1 {
            rows::none(SCALE, &opening(st, &out), &zero[at::ROWS..])
        } else if short.iter().any(|x| x.abs() >> 50 != 0) {
            return Err(Abort::Own);
        } else {
            let short: Vec<i64> = short.iter().map(|&x| x as i64).collect();
            rows::draw(SCALE, &opening(st, &out), &short, &zero[at::ROWS..], d)?
        };
        let (h, b) = weights(&drawn.h, &drawn.sums, off);
        let c = claim(n, st, &b, x, &lift(w.kappa), &spread(w.twins), Ext::at(zero, MASKS - 3));
        close(c, h, &drawn, zero, &mut out);
        Ok(out)
    }

    /// A checker's point of the check value.
    pub fn point(
        n: &Numbers,
        st: Statement,
        body: &Body,
        masks: &[Fp],
        kappa: &[Fp],
        twins: &[Fp],
        off: Dropped,
    ) -> Ext {
        let (x, h, gaps) = body.points(st, masks);
        let (h, b) = weights(&h, body.sums(), off);
        let mut c = claim(n, st, &b, &x, kappa, twins, Ext::at(masks, MASKS - 3));
        less(&mut c, &b[rule::ROWS..], &gaps);
        fold::point(FOLDING, LEVELS, &c, h, &body.folding, &masks[ENTRIES..])
    }
}

#[cfg(test)]
pub(crate) mod tests;

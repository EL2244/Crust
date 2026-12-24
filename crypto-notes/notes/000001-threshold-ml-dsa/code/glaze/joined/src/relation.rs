//! The relation of a score and its proof. A block commits to masks, to kappa at 128 roots and to the mask nu of the
//! tie. A proof sends its entries less their masks and its bits under committed bits, runs the test of shortness on
//! the direction, and then the argument.
pub use crate::argument::Short;
use crate::argument::{self, Committed, Setup, Sum, Writer};
use crate::form::Layout;
use crate::range;
use crate::short::{self, DIM};
use core::hint::black_box;
use glaze::draw::Draw;
use glaze::fixed;
use glaze::normal::Rounder;
use glaze::ring;
use glaze::tables::{HIGH, LOW};
use glaze_proof::Fp;
use glaze_proof::hash::{Digest, Hasher, Transcript, absorb_elements, sample_fp};
use glaze_proof::pack::Reader;
use glaze_proof::poly::{dot, ntt};
use mldsa::keccak::{Stream, Xof};
use zeroize::{Zeroize, Zeroizing};

/// The name of a block: sid, party and block.
pub type Context = [u8; 70];
/// Entries of a leaf.
pub const LEAF: usize = 267;
/// The bound on the length of the direction.
pub const NORM: i64 = 4101;
/// Bits of the cut.
pub const CUT_BITS: u32 = 20;
/// The largest b and N1 that both sides take. Up to them no fraction of denominator 6 or less wraps the cut.
pub const MOST_B: i64 = 45_200;
const MOST_N1: i64 = 1_120_700;
/// Bytes of the stack that a call on secrets overwrites when it ends.
pub(crate) const WIPE: usize = 1 << 16;

/// The places: place i lies in row i / 17 and column i mod 17. Factors of a product lie 136 places apart.
pub mod at {
    /// kappa at the roots (128) and nu (4), which the block holds.
    pub const KAPPA: usize = 0;
    /// nu.
    pub const NU: usize = 128;
    /// The pad varsigma.
    pub const PAD: usize = 132;
    /// The radius.
    pub const RADIUS: usize = 133;
    /// The second index.
    pub const SECOND: usize = 134;
    /// phi at the roots (128).
    pub const PHI: usize = 136;
    /// The four shares of E.
    pub const E: usize = 264;
    /// The last entry f' of the rotated direction.
    pub const LAST: usize = 268;
    /// n1.
    pub const N1: usize = 269;
    /// 1 in the top interval, else 0.
    pub const TOP: usize = 270;
    /// The first index.
    pub const FIRST: usize = 271;
    /// The direction (257).
    pub const A: usize = 272;
    /// The four shares of mu.
    pub const MU: usize = 529;
    /// The mask of the test, one place for each row of its matrix. The bits (215) follow.
    pub const Y: usize = 533;
}

/// The place of the first bit.
pub fn bits_at(l: &Layout) -> usize {
    at::Y + l.test.rows
}

/// Places in all.
pub fn end(l: &Layout) -> usize {
    l.block.rows * l.block.width
}

/// The groups of bits in their order, and their lengths: the gap of the norm, the shell, the radius over its lower
/// and under its upper end, x, 2 varsigma - x, n1, n0 and the slack.
pub const GROUPS: [usize; 9] = [17, 63, 13, 13, 17, 17, 22, 20, 33];
/// Bits in all.
pub const BITS: usize = 215;
const SHELL: usize = 1;
/// Entries sent after the test.
const LATER: usize = 133;
/// The first constraint of each kind, after those of the bits.
const NORMED: usize = BITS;
const ROOTS: usize = NORMED + 9;
const LAST_ROW: usize = ROOTS + 128;
const LINKS: usize = LAST_ROW + 4;
const TIES: usize = LINKS + 4;
const TESTS: usize = TIES + 4;

/// Constraints in all.
pub fn constraints(l: &Layout) -> usize {
    TESTS + l.test.rows
}

/// The numbers of a row that the relation reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Numbers {
    /// m0.
    pub m0: i64,
    /// m1.
    pub m1: i64,
    /// b.
    pub b: i64,
    /// C_t in units.
    pub constant: i64,
    /// The slack S in units.
    pub slack: i64,
    /// The bound N1 on n1.
    pub n1: i64,
    /// The layout of the argument, from the form.
    pub layout: Layout,
}

/// A block as its prover knows it. It is wiped when it is dropped.
pub struct Block {
    /// The layout of the argument.
    pub layout: Layout,
    /// The block's context.
    pub context: Context,
    /// The block's seed.
    pub seed: [u8; 32],
    /// kappa_0..kappa_127.
    pub kappa: [i32; 128],
    /// The mask of the tie.
    pub nu: [Fp; 4],
}

impl Drop for Block {
    fn drop(&mut self) {
        self.seed.zeroize();
        self.kappa.zeroize();
        self.nu.zeroize();
    }
}

/// What a leaf holds. It is wiped when it is dropped.
pub struct Pre {
    /// The rounded direction.
    pub a: [i32; 257],
    /// The two indices.
    pub j: [u8; 2],
    /// The shares of the quartet's four E.
    pub e: [Fp; 4],
    /// The shares of mu.
    pub mu: [Fp; 4],
}

impl Drop for Pre {
    fn drop(&mut self) {
        self.a.zeroize();
        self.j.zeroize();
        self.e.zeroize();
        self.mu.zeroize();
    }
}

/// What prover and verifier share.
pub struct Statement {
    /// The block's context.
    pub context: Context,
    /// The hash that binds content, party, attempt, challenge, score, link share, tie and row.
    pub binding: [u8; 64],
    /// The attempt's number in the pool.
    pub attempt: u64,
    /// The row.
    pub numbers: Numbers,
    /// The challenge.
    pub c: [i64; 256],
    /// The rotation rounded at 13 bits, by rows.
    pub rotation: Vec<i16>,
    /// The two shifts.
    pub shifts: [u8; 2],
    /// lambda', by place in the quartet.
    pub lambda: [[Fp; 4]; 4],
    /// Upsilon, four rows of 128.
    pub upsilon: [[Fp; 128]; 4],
    /// The tie.
    pub tie: [Fp; 4],
    /// The sent score.
    pub score: Fp,
    /// The share of the link.
    pub link: [Fp; 4],
}

/// Why no proof is made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fail {
    /// The witness misses a range or an equation.
    Witness,
    /// The trials or the work ran out.
    Tries,
    /// An input has another length, or a public number lies outside its range.
    Form,
}

/// What an accepted proof opens to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Opened {
    /// The block's digest.
    pub block: Short,
    /// The leaf's digest.
    pub leaf: Short,
}

/// The layout of a block. The pairs are rows 0 to 7 with themselves, rows 0 to 7 with rows 8 to 15, and the rows of
/// the direction and of the bits with themselves.
pub fn setup(l: &Layout) -> Setup {
    let mut pairs = Vec::with_capacity(46);
    for r in 0..8 {
        pairs.push((r, r));
    }
    for r in 0..8 {
        pairs.push((r, r + 8));
    }
    for r in 16..l.block.rows {
        if r <= (at::MU - 1) / l.block.width || r >= bits_at(l) / l.block.width {
            pairs.push((r, r));
        }
    }
    Setup::new(&l.block, pairs)
}

/// The place among the weights of products of the square of a place. It is the place itself before those of mu.
fn square(l: &Layout, place: usize) -> usize {
    let skipped = bits_at(l) / l.block.width - (at::MU - 1) / l.block.width - 1;
    if place < at::MU { place } else { place - skipped * l.block.width }
}

/// The same for the product of a place of rows 0 to 7 with the place 136 further.
fn product(place: usize) -> usize {
    at::PHI + place
}

/// The place of entry i of a leaf.
fn leaf_place(i: usize) -> usize {
    match i {
        0..DIM => at::A + i,
        DIM => at::FIRST,
        258 => at::SECOND,
        259..263 => at::E + i - 259,
        _ => at::MU + i - 263,
    }
}

/// The place of entry i among those sent after the test.
fn later_place(i: usize) -> usize {
    if i < 128 { at::PHI + i } else { [at::PAD, at::RADIUS, at::LAST, at::N1, at::TOP][i - 128] }
}

/// The first bit of a group.
fn first_bit(group: usize) -> usize {
    let mut first = 0;
    for g in 0..group {
        first += GROUPS[g];
    }
    first
}

/// The range of a group of bits other than the shell.
fn reach(numbers: &Numbers, group: usize) -> u64 {
    match group {
        6 => 2 * numbers.n1 as u64,
        8 => 2 * numbers.slack as u64,
        _ => (1 << GROUPS[group]) - 1,
    }
}

/// The values of a polynomial at the roots zeta_j = psi^(2 j + 1) of X^256 + 1, where psi has order 512.
fn at_roots(mut v: Vec<Fp>) -> Vec<Fp> {
    let psi = Fp::root_of_unity(512);
    let mut x = Fp::ONE;
    for t in 0..256 {
        v[t] *= x;
        x *= psi;
    }
    ntt(&mut v, psi * psi);
    v
}

/// The transpose: entry t is the sum over j of h_j zeta_j^t.
pub(crate) fn back_from_roots(mut h: Vec<Fp>) -> Vec<Fp> {
    let psi = Fp::root_of_unity(512);
    ntt(&mut h, psi * psi);
    let mut x = Fp::ONE;
    for t in 0..256 {
        h[t] *= x;
        x *= psi;
    }
    h
}

fn residues(x: &[i64]) -> Vec<Fp> {
    let mut out = Vec::with_capacity(x.len());
    for i in 0..x.len() {
        out.push(Fp::from_i64(x[i]));
    }
    out
}

/// The self-adjoint element with these coefficients.
fn whole(kappa: &[i32; 128]) -> Zeroizing<[i64; 256]> {
    let mut out = Zeroizing::new([0i64; 256]);
    out[0] = kappa[0] as i64;
    for t in 1..128 {
        out[t] = kappa[t] as i64;
        out[256 - t] = (kappa[t] as i64).wrapping_neg();
    }
    out
}

/// kappa at the roots zeta_0 to zeta_127, whose inverses are zeta_255 to zeta_128. More values follow them.
pub(crate) fn kappa_hat(kappa: &[i32; 128]) -> Zeroizing<Vec<Fp>> {
    Zeroizing::new(at_roots(residues(&whole(kappa)[..])))
}

/// The values that a block commits to: 27 bytes of its coins give the bits, each other place but those of kappa and
/// nu takes a uniform value, in the order of the places.
fn committed(block: &Block, coins: &mut Stream) -> Zeroizing<Vec<Fp>> {
    let (mut v, bits) = (Zeroizing::new(vec![Fp::ZERO; end(&block.layout)]), bits_at(&block.layout));
    let mut bytes = Zeroizing::new([0u8; BITS.div_ceil(8)]);
    coins.squeeze(&mut bytes[..]);
    v[..128].copy_from_slice(&kappa_hat(&block.kappa)[..128]);
    v[at::NU..at::PAD].copy_from_slice(&block.nu);
    for place in at::PAD..v.len() {
        if place >= bits && place < bits + BITS {
            let i = place - bits;
            v[place] = Fp::new((bytes[i / 8] >> (i % 8) & 1) as u64);
        } else {
            v[place] = sample_fp(coins);
        }
    }
    v
}

/// The mask that a block holds for the radius, which is the second value after the bits.
pub fn radius_mask(context: &[u8], seed: &[u8; 32]) -> Fp {
    let (mut coins, mut bytes) = (argument::coins(context, seed), Zeroizing::new([0u8; BITS.div_ceil(8)]));
    coins.squeeze(&mut bytes[..]);
    let mut mask = Fp::ZERO;
    for _ in at::PAD..=at::RADIUS {
        mask = sample_fp(&mut coins);
    }
    mask
}

/// The digest of a block and its cap.
pub fn commit(block: &Block) -> (Short, Vec<u8>) {
    ct::wiped!(WIPE, {
        let mut coins = argument::coins(&block.context, &block.seed);
        let v = committed(block, &mut coins);
        argument::commit(&setup(&block.layout), &block.context, &v, &mut coins)
    })
}

fn entries(pre: &Pre) -> Zeroizing<Vec<Fp>> {
    let mut out = Zeroizing::new(Vec::with_capacity(LEAF));
    for i in 0..DIM {
        out.push(Fp::from_i64(pre.a[i] as i64));
    }
    out.push(Fp::new(pre.j[0] as u64));
    out.push(Fp::new(pre.j[1] as u64));
    out.extend_from_slice(&pre.e);
    out.extend_from_slice(&pre.mu);
    out
}

/// The salt of an attempt's leaf.
fn salt(block: &Block, attempt: u64) -> Zeroizing<[u8; 32]> {
    let mut x = Xof::labelled(b"glaze-joined/leaf-salt");
    x.absorb_string(&block.context);
    x.absorb_string(&block.seed);
    x.absorb_string(&attempt.to_le_bytes());
    Zeroizing::new(x.digest32())
}

fn leaf_digest(l: &Layout, context: &[u8], attempt: u64, salt: &[u8; 32], values: &[Fp]) -> Short {
    let h = Hasher::with_context(b"glaze-joined/leaf", context, l.block.digest);
    let mut x = h.start();
    x.absorb(&attempt.to_le_bytes());
    x.absorb(salt);
    absorb_elements(&mut x, values);
    h.end(x)
}

/// The digests of the leaves of a block, for attempts first, first + 1, ..., each under a salt from the block's seed.
pub fn leaves(block: &Block, first: u64, pre: &[Pre]) -> Vec<Short> {
    ct::wiped!(WIPE, {
        let mask = committed(block, &mut argument::coins(&block.context, &block.seed));
        let mut out = Vec::with_capacity(pre.len());
        for k in 0..pre.len() {
            let mut values = entries(&pre[k]);
            for i in 0..LEAF {
                values[i] -= mask[leaf_place(i)];
            }
            let attempt = first + k as u64;
            out.push(leaf_digest(&block.layout, &block.context, attempt, &salt(block, attempt), &values));
        }
        out
    })
}

/// Whether the public input has its lengths and ranges.
fn well_formed(st: &Statement) -> bool {
    let n = &st.numbers;
    let mut ok = st.rotation.len() == DIM * DIM && st.shifts[0] < 32 && st.shifts[1] < 32;
    ok &= 0 < n.m0 && n.m0 < 1 << 7 && 0 <= n.m1 && n.m1 < 1 << 11 && 0 < n.b && n.b <= MOST_B;
    ok &= -(1 << 40) < n.constant && n.constant < 1 << 40;
    ok &= 0 < n.slack && n.slack < 1 << 32 && 0 < n.n1 && n.n1 <= MOST_N1;
    for i in 0..256 {
        ok &= -1 <= st.c[i] && st.c[i] <= 1;
    }
    ok
}

/// 1 if x = y, else 0.
fn equal(x: i64, y: i64) -> i64 {
    let d = x ^ y;
    !black_box((d | d.wrapping_neg()) >> 63) & 1
}

/// The rotated direction, for entries of a under 2^13 in size.
fn rotate(rotation: &[i16], a: &[i32; DIM]) -> Zeroizing<Vec<i64>> {
    let mut f = Zeroizing::new(Vec::with_capacity(DIM));
    for t in 0..DIM {
        let mut acc = 0i64;
        for i in 0..DIM {
            acc = acc.wrapping_add((rotation[t * DIM + i] as i64).wrapping_mul(a[i] as i64));
        }
        f.push(acc);
    }
    f
}

/// Writes the one-hot bits of the shell and the entry top, and gives the ends of the shell.
fn shell(st: &Statement, pre: &Pre, w: &mut [Fp]) -> (i64, i64) {
    let first = (pre.j[0] as i64 + st.shifts[0] as i64) & 31;
    let second = (pre.j[1] as i64 + st.shifts[1] as i64) & 31;
    let top = equal(first, 31);
    let named = first.wrapping_add(top.wrapping_mul(second));
    let (mut low, mut high, bits) = (0i64, 0i64, bits_at(&st.numbers.layout));
    for s in 0..GROUPS[SHELL] {
        let here = equal(s as i64, named);
        w[bits + first_bit(SHELL) + s] = Fp::new(here as u64);
        low = low.wrapping_add(here.wrapping_mul(LOW[s] as i64));
        high = high.wrapping_add(here.wrapping_mul(HIGH[s] as i64));
    }
    w[at::TOP] = Fp::new(top as u64);
    (low, high)
}

/// 0 if the link and the tie are true of the entries.
fn linked(st: &Statement, w: &[Fp]) -> u64 {
    let mut off = 0;
    for j in 0..4 {
        let mut link = w[at::MU + j] - st.link[j];
        for p in 0..4 {
            link += st.lambda[p][j] * w[at::E + p];
        }
        off |= link.to_u64() | (w[at::NU + j] + dot(&st.upsilon[j], w, 128) - st.tie[j]).to_u64();
    }
    off
}

/// The entries at all places but those of y, with each bit at its place, and 0 if all ranges and equations hold.
fn witness(st: &Statement, block: &Block, pre: &Pre, radius: i64) -> (Zeroizing<Vec<Fp>>, u64) {
    let (n, mut w) = (&st.numbers, Zeroizing::new(vec![Fp::ZERO; end(&st.numbers.layout)]));
    w[..128].copy_from_slice(&kappa_hat(&block.kappa)[..128]);
    w[at::NU..at::PAD].copy_from_slice(&block.nu);
    let leaf = entries(pre);
    for i in 0..LEAF {
        w[leaf_place(i)] = leaf[i];
    }
    // Each test below reads sizes that the earlier ones bound, and a sum may wrap only where one of them has failed.
    let mut off = ((pre.j[0] | pre.j[1]) >> 5) as u64 | (radius >> 15) as u64 | linked(st, &w);
    let mut norm = 0i64;
    for i in 0..DIM {
        off |= ((pre.a[i] as i64 + (1 << 13)) >> 14) as u64;
        norm = norm.wrapping_add((pre.a[i] as i64).wrapping_mul(pre.a[i] as i64));
    }
    for t in 0..128 {
        off |= ((block.kappa[t] as i64 + (1 << 15)) >> 16) as u64;
    }
    let (low, high) = shell(st, pre, &mut w);
    let kc = Zeroizing::new(ring::mul_sparse(&st.c, &whole(&block.kappa)));
    let f = rotate(&st.rotation, &pre.a);
    let (mut room, mut inner) = (n.b * n.b, 0i64);
    for t in 0..256 {
        room = room.wrapping_sub(kc[t].wrapping_mul(kc[t]));
        inner = inner.wrapping_add(kc[t].wrapping_mul(f[t]));
    }
    let pad = fixed::isqrt((room & !black_box(room >> 63)) as u128) as i64;
    let x = room.wrapping_sub(pad.wrapping_mul(pad));
    inner = inner.wrapping_add(pad.wrapping_mul(f[256]));
    let n1 = inner.wrapping_add(1 << (CUT_BITS - 1)) >> CUT_BITS;
    let (c, phi) = (at_roots(residues(&st.c)), Zeroizing::new(at_roots(residues(&f[..256]))));
    let part = Fp::new(256).inverse();
    for j in 0..128 {
        w[at::PHI + j] = (c[j] * phi[255 - j] + c[255 - j] * phi[j]) * part;
    }
    let r = Fp::from_i64(radius & 0x7fff);
    (w[at::PAD], w[at::RADIUS], w[at::LAST], w[at::N1]) =
        (Fp::from_i64(pad), r, Fp::from_i64(f[256]), Fp::from_i64(n1));
    let proved = Fp::from_i64(n.constant) - r * (Fp::from_i64(n.m0) * w[at::N1] + Fp::from_i64(n.m1) * r);
    let slack = (st.score - w[at::E + (st.attempt % 4) as usize] - proved).centered();
    let values = Zeroizing::new([
        (NORM * NORM).wrapping_sub(norm),
        0,
        radius.wrapping_sub(low),
        high.wrapping_sub(radius),
        x,
        pad.wrapping_add(pad).wrapping_sub(x),
        n1.wrapping_add(n.n1),
        inner.wrapping_sub(n1 << CUT_BITS).wrapping_add(1 << (CUT_BITS - 1)),
        slack.wrapping_add(n.slack),
    ]);
    let mut bits = Zeroizing::new([0u8; 33]);
    for g in 0..GROUPS.len() {
        if g != SHELL {
            off |= range::split(values[g], reach(n, g), &mut bits[..GROUPS[g]]);
            for i in 0..GROUPS[g] {
                w[bits_at(&n.layout) + first_bit(g) + i] = Fp::new(bits[i] as u64);
            }
        }
    }
    (w, off)
}

/// What a proof sends before its polynomials. A prover opens root and test alone, and the rest is wiped when dropped.
struct Sent {
    root: Digest,
    test: Vec<Fp>,
    /// The digest of root and test, which is not sent.
    block: Short,
    leaf: Vec<Fp>,
    salt: [u8; 32],
    /// y less its mask.
    masked: Vec<Fp>,
    z: Vec<i64>,
    later: Vec<Fp>,
    /// Each bit under its committed bit.
    flips: Vec<u8>,
}

impl Drop for Sent {
    fn drop(&mut self) {
        self.leaf.zeroize();
        self.salt.zeroize();
        self.masked.zeroize();
        self.z.zeroize();
        self.later.zeroize();
        self.flips.zeroize();
    }
}

/// The transcript up to the test: the block's digest, the whole statement and the opened leaf.
fn opening(st: &Statement, m: &Sent) -> Transcript {
    let (n, mut t) = (&st.numbers, Transcript::new(b"glaze-joined/proof"));
    t.absorb(b"context", &st.context);
    t.absorb(b"block", &m.block[..n.layout.block.digest]);
    t.absorb(b"binding", &st.binding);
    t.absorb_number(b"attempt", st.attempt);
    t.absorb_fps(b"row", &residues(&[n.m0, n.m1, n.b, n.constant, n.slack, n.n1]));
    let mut bytes = Vec::with_capacity(2 * DIM * DIM);
    for i in 0..256 {
        bytes.push(st.c[i] as u8);
    }
    t.absorb(b"challenge", &bytes);
    bytes.clear();
    for i in 0..DIM * DIM {
        bytes.extend_from_slice(&(st.rotation[i] as u16).to_le_bytes());
    }
    t.absorb(b"rotation", &bytes);
    t.absorb(b"shifts", &st.shifts);
    for j in 0..4 {
        t.absorb_fps(b"lambda", &st.lambda[j]);
        t.absorb_fps(b"upsilon", &st.upsilon[j]);
    }
    t.absorb_fps(b"tie", &st.tie);
    t.absorb_fps(b"score", &[st.score]);
    t.absorb_fps(b"link", &st.link);
    t.absorb_fps(b"leaf", &m.leaf);
    t.absorb(b"salt", &m.salt);
    t
}

/// The transcript with the masked y, and the stream of the matrix G.
fn with_mask(t: &Transcript, masked: &[Fp]) -> (Transcript, Stream) {
    let mut t = t.clone();
    t.absorb_fps(b"masked y", masked);
    let s = t.stream(b"matrix");
    (t, s)
}

fn absorb_later(t: &mut Transcript, m: &Sent) {
    t.absorb_fps(b"z", &Zeroizing::new(residues(&m.z)));
    t.absorb_fps(b"later", &m.later);
    t.absorb(b"bits", &m.flips);
}

/// For each column i of a matrix of small integers, the sum over rows t of w_t times the entry, added to out[i] with
/// the given sign. Each weight is cut in halves of 22 bits, so that the sums stay under 2^46.
fn add_columns(matrix: &[i16], w: &[Fp], sign: Fp, out: &mut [Fp]) {
    let (mut low, mut high) = ([0i64; DIM], [0i64; DIM]);
    for t in 0..w.len() {
        let x = w[t].to_u64();
        let (a, b, row) = ((x & 0x3f_ffff) as i32, (x >> 22) as i32, &matrix[t * DIM..(t + 1) * DIM]);
        for i in 0..DIM {
            low[i] = low[i].wrapping_add(a as i64 * row[i] as i64);
            high[i] = high[i].wrapping_add(b as i64 * row[i] as i64);
        }
    }
    let up = Fp::new(1 << 22);
    for i in 0..DIM {
        out[i] += sign * (Fp::from_i64(low[i]) + Fp::from_i64(high[i]) * up);
    }
}

/// Adds g times the weights of a range to the weights of its bits.
fn add_range(on_bits: &mut [Fp], numbers: &Numbers, group: usize, g: Fp) {
    for i in 0..GROUPS[group] {
        on_bits[first_bit(group) + i] += g * Fp::new(range::weight(reach(numbers, group), i));
    }
}

/// The index before its shift.
fn back(s: usize, shift: u8) -> Fp {
    Fp::new(((s + 32 - shift as usize) % 32) as u64)
}

/// The constraints on the norm, the shell and the radius.
fn sum_shell(st: &Statement, g: &[Fp], out: &mut Sum, on_bits: &mut [Fp]) {
    for i in 0..DIM {
        out.quad[at::A + i] += g[0];
    }
    add_range(on_bits, &st.numbers, 0, g[0]);
    out.target += g[0] * Fp::from_i64(NORM * NORM) + g[1];
    for s in 0..GROUPS[SHELL] {
        let index =
            if s < 31 { g[3] * back(s, st.shifts[0]) } else { g[4] * back(s - 31, st.shifts[1]) - g[2] };
        let ends = g[6] * Fp::new(HIGH[s] as u64) - g[5] * Fp::new(LOW[s] as u64);
        on_bits[first_bit(SHELL) + s] += g[1] + index + ends;
    }
    out.lin[at::TOP] += g[2] + g[3] * back(31, st.shifts[0]);
    out.lin[at::FIRST] -= g[3];
    out.quad[product(at::SECOND)] -= g[4];
    out.lin[at::RADIUS] += g[5] - g[6];
    add_range(on_bits, &st.numbers, 2, -g[5]);
    add_range(on_bits, &st.numbers, 3, -g[6]);
}

/// The constraints on the pad, on phi and on f'. The values c are those of the challenge at the roots.
fn sum_roots(st: &Statement, c: &[Fp], gamma: &[Fp], out: &mut Sum, on_bits: &mut [Fp]) {
    let (length, root) = (gamma[ROOTS - 2], gamma[ROOTS - 1]);
    let part = Fp::new(256).inverse();
    let mut h = vec![Fp::ZERO; 256];
    for j in 0..128 {
        out.quad[at::KAPPA + j] += length * c[j] * c[255 - j] * (part + part);
        out.lin[at::PHI + j] += gamma[ROOTS + j];
        h[255 - j] = gamma[ROOTS + j] * c[j] * part;
        h[j] = gamma[ROOTS + j] * c[255 - j] * part;
    }
    out.quad[at::PAD] += length;
    out.target += length * Fp::from_i64(st.numbers.b * st.numbers.b);
    out.lin[at::PAD] += root + root;
    add_range(on_bits, &st.numbers, 4, length - root);
    add_range(on_bits, &st.numbers, 5, -root);
    let mut w = back_from_roots(h);
    w.push(gamma[LAST_ROW]);
    out.lin[at::LAST] += gamma[LAST_ROW];
    add_columns(&st.rotation, &w, -Fp::ONE, &mut out.lin[at::A..at::MU]);
}

/// The constraints on the cut, on n1 and on the score.
fn sum_score(st: &Statement, g: &[Fp], out: &mut Sum, on_bits: &mut [Fp]) {
    let n = &st.numbers;
    for j in 0..128 {
        out.quad[product(at::KAPPA + j)] += g[0];
    }
    out.quad[product(at::PAD)] += g[0];
    out.lin[at::N1] += g[1] - g[0] * Fp::new(1 << CUT_BITS);
    add_range(on_bits, n, 7, -g[0]);
    add_range(on_bits, n, 6, -g[1]);
    out.target -= g[0] * Fp::new(1 << (CUT_BITS - 1)) + g[1] * Fp::from_i64(n.n1);
    out.lin[at::E + (st.attempt % 4) as usize] -= g[2];
    out.quad[product(at::RADIUS)] += g[2] * Fp::from_i64(n.m0);
    out.quad[at::RADIUS] += g[2] * Fp::from_i64(n.m1);
    add_range(on_bits, n, 8, -g[2]);
    out.target += g[2] * (Fp::from_i64(n.constant - n.slack) - st.score);
}

/// One combination of all constraints. At the place of a bit the entry is the committed bit u, and the bit itself is
/// d + (1 - 2 d) u for the sent d.
fn sum(su: &Setup, st: &Statement, c: &[Fp], g: &[i16], m: &Sent, gamma: &[Fp]) -> Sum {
    let (mut out, mut on_bits) = (Sum::new(su), [Fp::ZERO; BITS]);
    sum_shell(st, &gamma[NORMED..], &mut out, &mut on_bits);
    sum_roots(st, c, gamma, &mut out, &mut on_bits);
    sum_score(st, &gamma[LAST_ROW + 1..], &mut out, &mut on_bits);
    for j in 0..4 {
        let (link, tie) = (gamma[LINKS + j], gamma[TIES + j]);
        out.lin[at::MU + j] += link;
        out.lin[at::NU + j] += tie;
        out.target += link * st.link[j] + tie * st.tie[j];
        for p in 0..4 {
            out.lin[at::E + p] += link * st.lambda[p][j];
        }
        for i in 0..128 {
            out.lin[at::KAPPA + i] += tie * st.upsilon[j][i];
        }
    }
    for j in 0..m.z.len() {
        out.lin[at::Y + j] += gamma[TESTS + j];
        out.target += gamma[TESTS + j] * Fp::from_i64(m.z[j]);
    }
    add_columns(g, &gamma[TESTS..], Fp::ONE, &mut out.lin[at::A..at::MU]);
    for i in 0..BITS {
        let place = bits_at(&st.numbers.layout) + i;
        out.quad[square(&st.numbers.layout, place)] += gamma[i];
        let flipped = on_bits[i] * Fp::new(m.flips[i] as u64);
        out.lin[place] += on_bits[i] - flipped - flipped - gamma[i];
        out.target -= flipped;
    }
    out
}

fn sums(su: &Setup, st: &Statement, g: &[i16], m: &Sent, t: &Transcript) -> Vec<Sum> {
    let gamma = argument::combinations(su, t, constraints(&st.numbers.layout));
    let c = at_roots(residues(&st.c));
    let mut out = Vec::with_capacity(gamma.len());
    for k in 0..gamma.len() {
        out.push(sum(su, st, &c, g, m, &gamma[k]));
    }
    out
}

/// What the witness adds to the committed values: the sent entries at their places, and zero elsewhere.
fn offsets(l: &Layout, m: &Sent) -> Zeroizing<Vec<Fp>> {
    let mut d = Zeroizing::new(vec![Fp::ZERO; end(l)]);
    for i in 0..LEAF {
        d[leaf_place(i)] = m.leaf[i];
    }
    for j in 0..m.masked.len() {
        d[at::Y + j] = m.masked[j];
    }
    for i in 0..LATER {
        d[later_place(i)] = m.later[i];
    }
    d
}

fn write(l: &Layout, m: &Sent) -> Writer {
    let mut w = Writer::new(l.most_proof());
    w.bytes(&m.root[..l.block.digest]);
    w.fps(&m.test);
    write_entries(l, m, &mut w);
    w
}

fn write_entries(l: &Layout, m: &Sent, w: &mut Writer) {
    w.fps(&m.leaf);
    w.bytes(&m.salt);
    w.fps(&m.masked);
    for j in 0..m.z.len() {
        let moved = m.z[j].wrapping_add(1 << (l.test.z_bits - 1)) as u64;
        w.bits(moved & ((1 << l.test.z_bits) - 1), l.test.z_bits);
    }
    w.fps(&m.later);
    for i in 0..BITS {
        w.bits(m.flips[i] as u64, 1);
    }
}

fn read(l: &Layout, context: &[u8], r: &mut Reader) -> Sent {
    let root = r.digest(l.block.digest);
    let test = r.fps(l.block.tests * l.block.test_length());
    read_entries(l, context, root, test, r)
}

fn read_entries(l: &Layout, context: &[u8], root: Digest, test: Vec<Fp>, r: &mut Reader) -> Sent {
    let block = argument::digest(&l.block, context, &root, &test);
    let leaf = r.fps(LEAF);
    let mut salt = [0u8; 32];
    salt.copy_from_slice(&r.bytes(32));
    let masked = r.fps(l.test.rows);
    let mut z = vec![0i64; l.test.rows];
    for j in 0..z.len() {
        let moved = r.bits(l.test.z_bits) as i64 - (1 << (l.test.z_bits - 1));
        z[j] = moved;
    }
    let later = r.fps(LATER);
    let mut flips = Vec::with_capacity(BITS);
    for _ in 0..BITS {
        flips.push(r.bits(1) as u8);
    }
    Sent { root, test, block, leaf, salt, masked, z, later, flips }
}

/// The start of a proof: the root and the degree test, which are opened, and the leaf.
fn open_leaf(b: &Block, c: &Committed, mask: &[Fp], w: &[Fp], salt: &[u8; 32]) -> Sent {
    let mut leaf = Vec::with_capacity(LEAF);
    for i in 0..LEAF {
        leaf.push(w[leaf_place(i)] - mask[leaf_place(i)]);
    }
    let (root, test, salt) = (ct::open(*c.root()), c.test().to_vec(), *salt);
    ct::open_slice(&test);
    let (block, z) = (argument::digest(&b.layout.block, &b.context, &root, &test), Vec::new());
    let (later, flips) = (Vec::with_capacity(LATER), Vec::with_capacity(BITS));
    Sent { root, test, block, leaf, salt, masked: Vec::new(), z, later, flips }
}

/// A kept trial of the test.
struct Trial {
    g: Vec<i16>,
    masked: Vec<Fp>,
    z: Vec<i64>,
}

/// Runs trials until one is kept, whose matrix is opened. A dropped trial is wiped.
fn trials(l: &Layout, t: &Transcript, mask: &[Fp], a: &[i32; DIM], d: &mut Draw) -> Option<Trial> {
    let (rounder, rows) = (Rounder::new(), l.test.rows);
    for _ in 0..short::TRIALS {
        let (mut y, mut z) = (Zeroizing::new(vec![0i64; rows]), Zeroizing::new(vec![0i64; rows]));
        short::mask(&l.test, d, &rounder, &mut y);
        let mut masked = Zeroizing::new(Vec::with_capacity(rows));
        for j in 0..rows {
            masked.push(Fp::from_i64(y[j]) - mask[at::Y + j]);
        }
        let g = Zeroizing::new(short::matrix(&l.test, &mut with_mask(t, &masked).1));
        short::respond(&g, a, &y, &mut z);
        if short::keep(&l.test, d, &y, &z) {
            ct::open_slice(&g);
            return Some(Trial { g: g.to_vec(), masked: masked.to_vec(), z: z.to_vec() });
        }
    }
    None
}

/// The entries that follow a kept trial, and the transcript with them.
fn after_test(l: &Layout, mask: &[Fp], w: &[Fp], m: &mut Sent, t: &Transcript) -> Transcript {
    let bits = bits_at(l);
    for i in 0..LATER {
        m.later.push(w[later_place(i)] - mask[later_place(i)]);
    }
    for i in 0..BITS {
        m.flips.push(((w[bits + i].to_u64() ^ mask[bits + i].to_u64()) & 1) as u8);
    }
    let mut t = with_mask(t, &m.masked).0;
    absorb_later(&mut t, m);
    t
}

/// The steps after the test.
#[allow(clippy::too_many_arguments)]
fn conclude(
    su: &Setup,
    st: &Statement,
    c: &Committed,
    mask: &[Fp],
    w: &[Fp],
    mut m: Sent,
    t: &Transcript,
    kept: Trial,
) -> Result<Vec<u8>, Fail> {
    let l = &st.numbers.layout;
    (m.masked, m.z) = (kept.masked, kept.z);
    let t = after_test(l, mask, w, &mut m, t);
    let mut out = write(l, &m);
    if !argument::finish(su, &st.context, c, &offsets(l, &m), &sums(su, st, &kept.g, &m, &t), t, &mut out) {
        return Err(Fail::Tries);
    }
    Ok(out.finish())
}

/// The draws of the trials.
fn draws(st: &Statement, block: &Block, fresh: &[u8]) -> Draw {
    Draw::new("glaze-joined/trials", &[&block.context, &st.attempt.to_le_bytes(), &block.seed, fresh])
}

/// The proof, with the opened leaf and its salt. The radius has 10 bits after the point. A block proves once. The
/// proof is not opened here.
pub fn prove(
    st: &Statement,
    block: &Block,
    cap: &[u8],
    pre: &Pre,
    radius: i64,
    fresh: &[u8],
) -> Result<Vec<u8>, Fail> {
    ct::wiped!(WIPE, {
        let (l, same) = (&block.layout, st.context == block.context && st.numbers.layout == block.layout);
        if !well_formed(st) || !same || cap.len() != l.block.cap_bytes() {
            return Err(Fail::Form);
        }
        let (w, off) = witness(st, block, pre, radius);
        if ct::open(off != 0) {
            return Err(Fail::Witness);
        }
        let (su, mut coins) = (setup(l), argument::coins(&block.context, &block.seed));
        let mask = committed(block, &mut coins);
        let c = argument::reopen(&su, &block.context, &mask, &mut coins, cap).ok_or(Fail::Form)?;
        let m = open_leaf(block, &c, &mask, &w, &salt(block, st.attempt));
        let t = opening(st, &m);
        let kept = trials(l, &t, &mask, &pre.a, &mut draws(st, block, fresh)).ok_or(Fail::Tries)?;
        conclude(&su, st, &c, &mask, &w, m, &t, kept)
    })
}

/// The checks after the test.
fn accept(st: &Statement, m: &Sent, mut t: Transcript, g: &[i16], r: &mut Reader) -> Option<Opened> {
    let (l, su) = (&st.numbers.layout, setup(&st.numbers.layout));
    absorb_later(&mut t, m);
    let sums = sums(&su, st, g, m, &t);
    argument::check(&su, &st.context, &m.root, &m.test, &offsets(l, m), &sums, t, r)?;
    if !r.end() {
        return None;
    }
    Some(Opened { block: m.block, leaf: leaf_digest(l, &st.context, st.attempt, &m.salt, &m.leaf) })
}

/// The digests that the proof opens to, or None. The caller tests them against the node that it holds.
pub fn verify(st: &Statement, proof: &[u8]) -> Option<Opened> {
    let l = &st.numbers.layout;
    if !well_formed(st) || proof.len() > l.most_proof() {
        return None;
    }
    let mut r = Reader::new(proof);
    let m = read(l, &st.context, &mut r);
    if !short::bounded(&l.test, &m.z) {
        return None;
    }
    let (t, mut s) = with_mask(&opening(st, &m), &m.masked);
    accept(st, &m, t, &short::matrix(&l.test, &mut s), &mut r)
}

/// The masked radius that an accepted proof sends.
pub fn sent_radius(l: &Layout, proof: &[u8]) -> Fp {
    read(l, &[], &mut Reader::new(proof)).later[129]
}

#[cfg(feature = "lab")]
pub mod lab;
pub mod tossed;

#[cfg(test)]
mod tests {
    use super::*;

    /// The masks of entries are separate draws, and each mask of a bit takes both values apart from its neighbour.
    #[test]
    fn masks_are_draws_of_their_own() {
        for layout in [&crate::form::NARROW, &crate::form::WIDE] {
            let (mut ones, mut equal, bits) = ([0; BITS], [0; BITS], bits_at(layout));
            for seed in 0..64 {
                let (context, nu) = ([1; 70], [Fp::ZERO; 4]);
                let block = Block { layout: *layout, context, seed: [seed; 32], kappa: [0; 128], nu };
                let v = committed(&block, &mut argument::coins(&block.context, &block.seed));
                let masks = v[at::PAD..bits].iter().chain(&v[bits + BITS..]);
                let apart: std::collections::HashSet<u64> = masks.map(|x| x.to_u64()).collect();
                assert_eq!(apart.len(), end(layout) - at::PAD - BITS);
                for i in 0..BITS {
                    ones[i] += v[bits + i].to_u64();
                    equal[i] += (v[bits + i] == v[bits + (i + 1) % BITS]) as u64;
                }
            }
            assert!(ones.iter().chain(&equal).all(|x| (12..=52).contains(x)));
        }
    }
}

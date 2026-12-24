//! The relation of a score on a merged block in the late form. A block holds kappa at 128 roots and the bits of its
//! coefficients, and masks for all other entries. A leaf holds one share of u and four of mu. Entries have numbers of
//! their own, which a layout turns into places.
pub use crate::argument::Short;
use crate::argument::{self, Committed, Setup, Sum, Writer};
use crate::form::{NARROW, Params, Test};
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
use glaze_proof::poly::ntt;
use mldsa::keccak::{Stream, Xof};
use zeroize::{Zeroize, Zeroizing};

/// The name of a block: sid, party and block.
pub type Context = [u8; 70];
/// The layout under hashed challenges.
pub const PLAIN: Params = Params { width: 25, rows: 84, layers: 3, ..NARROW.block };
/// The layout under tosses.
pub const TOSSED: Params =
    Params { width: 26, rows: 81, log_leaves: 13, positions: 11, tests: 12, work: [8, 0], ..PLAIN };
/// The test of shortness.
const TEST: Test = NARROW.test;
/// Entries of a leaf.
pub const LEAF: usize = 264;
/// The bound on the length of the direction.
pub const NORM: i64 = 4101;
/// Bits of the cut.
const CUT_BITS: u32 = 20;
/// The largest b and N1 that both sides take. Up to them no fraction of denominator 6 or less wraps the cut.
pub const MOST_B: i64 = 45_200;
const MOST_N1: i64 = 1_120_700;
/// The bounds on kappa_0 and on the other coefficients.
pub const BOUNDS: [i64; 2] = [29_524, 364];
/// Bytes of the stack that a call on secrets overwrites when it ends.
const WIPE: usize = 1 << 16;

/// The numbers of the entries. Entry i below 131 multiplies entry 131 + i.
pub mod at {
    /// kappa at the roots (128), which the block holds.
    pub const KAPPA: usize = 0;
    /// The pad varsigma.
    pub const PAD: usize = 128;
    /// The radius.
    pub const RADIUS: usize = 129;
    /// The second index.
    pub const SECOND: usize = 130;
    /// phi at the roots (128).
    pub const PHI: usize = 131;
    /// The last entry f' of the rotated direction.
    pub const LAST: usize = 259;
    /// n1.
    pub const N1: usize = 260;
    /// 1 in the top interval, else 0.
    pub const TOP: usize = 261;
    /// The first index.
    pub const FIRST: usize = 262;
    /// The share of u.
    pub const E: usize = 263;
    /// The four shares of mu.
    pub const MU: usize = 264;
    /// The mask of the test (70).
    pub const Y: usize = 268;
    /// The direction (257).
    pub const A: usize = 338;
    /// The bits under committed bits (215).
    pub const BITS: usize = 595;
    /// The bits of kappa (1,286), which the block holds.
    pub const HELD: usize = 810;
    /// The count of entries. Spare places follow.
    pub const END: usize = 2096;
}

/// The groups of bits in their order, and their lengths: the gap of the norm, the shell, the radius over its lower
/// and under its upper end, x, 2 varsigma - x, n1, n0 and the slack.
pub const GROUPS: [usize; 9] = [17, 63, 13, 13, 17, 17, 22, 20, 33];
/// Bits under committed bits.
pub const BITS: usize = at::HELD - at::BITS;
const SHELL: usize = 1;
/// Entries sent after the test.
const LATER: usize = 133;
/// Pairs of factors, the rows that hold them on each side, and the first row with an entry of the direction.
const FACTORS: usize = 131;
const PAIRED: usize = 6;
const SQUARED: usize = 13;
/// The first constraint of each kind, after those of the committed bits.
const NORMED: usize = BITS;
const ROOTS: usize = NORMED + 9;
const LAST_ROW: usize = ROOTS + 128;
const LINKS: usize = LAST_ROW + 4;
const TESTS: usize = LINKS + 4;
const HATS: usize = TESTS + TEST.rows;
const DIGITS: usize = HATS + 128;
/// Constraints in all.
pub const CONSTRAINTS: usize = DIGITS + at::END - at::HELD;

/// The numbers of a row that the relation reads, as in the joined form.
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
}

/// A block as its prover knows it. It is wiped when it is dropped.
pub struct Block {
    /// The context.
    pub context: Context,
    /// The seed.
    pub seed: [u8; 32],
    /// kappa_0..kappa_127.
    pub kappa: [i32; 128],
}

impl Drop for Block {
    fn drop(&mut self) {
        self.seed.zeroize();
        self.kappa.zeroize();
    }
}

/// What a leaf holds. It is wiped when it is dropped.
pub struct Pre {
    /// The rounded direction.
    pub a: [i32; 257],
    /// The two indices.
    pub j: [u8; 2],
    /// The padded share of u_k.
    pub e: Fp,
    /// The padded shares of mu_b.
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
    /// The context.
    pub context: Context,
    /// The hash that binds content, digest, party, attempt, challenge, score, link share and row.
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
    /// lambda'_k.
    pub lambda: [Fp; 4],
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

/// Bits of the entries that a proof sends: leaf, salt, masked y, z, later entries and bits.
const SENT: usize = 44 * (LEAF + TEST.rows + LATER) + 256 + TEST.z_bits as usize * TEST.rows + BITS;
/// Bytes of a plain proof before its nodes.
pub const FRONT: usize = (PLAIN.fixed_bits() + SENT).div_ceil(8);

/// The longest proof on a layout.
pub const fn most(p: &Params) -> usize {
    let front = if p.width == PLAIN.width { FRONT } else { tossed::FIRST + tossed::SECOND };
    front + p.most_nodes() * p.digest
}

/// The layout of a block. The pairs are rows 0 to 5 with themselves, rows 0 to 5 with rows 6 to 11, and each row from
/// 13 on with itself.
pub fn setup(p: &Params) -> Setup {
    let mut pairs = Vec::with_capacity(p.rows);
    for r in 0..PAIRED {
        pairs.push((r, r));
    }
    for r in 0..PAIRED {
        pairs.push((r, r + PAIRED));
    }
    for r in SQUARED..p.rows {
        pairs.push((r, r));
    }
    Setup::new(p, pairs)
}

/// The place of an entry. Second factors start in row 6, and the entries after them fill the rest of row 5.
pub fn place(p: &Params, entry: usize) -> usize {
    let gap = PAIRED * p.width - FACTORS;
    if entry < FACTORS || entry >= 2 * FACTORS + gap {
        entry
    } else if entry < 2 * FACTORS {
        entry + gap
    } else {
        entry - FACTORS
    }
}

/// Values by entry, with those of the spare places after them, as values by place.
fn placed(p: &Params, v: &[Fp]) -> Zeroizing<Vec<Fp>> {
    let mut out = Zeroizing::new(vec![Fp::ZERO; p.rows * p.width]);
    for i in 0..v.len() {
        out[place(p, i)] = v[i];
    }
    out
}

/// The number of entry i of a leaf.
fn leaf_entry(i: usize) -> usize {
    match i {
        0..DIM => at::A + i,
        DIM => at::FIRST,
        258 => at::SECOND,
        _ => at::E + i - 259,
    }
}

/// The number of entry i among those sent after the test.
fn later_entry(i: usize) -> usize {
    if i < 128 { at::PHI + i } else { [at::PAD, at::RADIUS, at::LAST, at::N1, at::TOP][i - 128] }
}

/// The first entry, the count of bits and the bound of coefficient t of kappa.
fn digits(t: usize) -> (usize, usize, i64) {
    if t == 0 { (at::HELD, 16, BOUNDS[0]) } else { (at::HELD + 16 + 10 * (t - 1), 10, BOUNDS[1]) }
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
fn back_from_roots(mut h: Vec<Fp>) -> Vec<Fp> {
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

/// Writes the entries that a block holds: kappa at the roots zeta_0 to zeta_127, whose inverses are zeta_255 to
/// zeta_128, and its bits. It gives 0 if kappa lies in its range.
fn hold(kappa: &[i32; 128], v: &mut [Fp]) -> u64 {
    let hat = Zeroizing::new(at_roots(residues(&whole(kappa)[..])));
    v[..128].copy_from_slice(&hat[..128]);
    let (mut bits, mut left) = (Zeroizing::new([0u8; 16]), 0);
    for t in 0..128 {
        let (first, n, bound) = digits(t);
        left |= range::split(kappa[t] as i64 + bound, 2 * bound as u64, &mut bits[..n]);
        for i in 0..n {
            v[first + i] = Fp::new(bits[i] as u64);
        }
    }
    left
}

/// Whether kappa lies in its range. The verdict is opened.
pub fn in_range(kappa: &[i32; 128]) -> bool {
    ct::wiped!(WIPE, { ct::open(hold(kappa, &mut Zeroizing::new(vec![Fp::ZERO; at::END])) == 0) })
}

/// The values that a block commits to, by entry: 27 bytes of its coins give the committed bits, and each masked entry
/// and then each spare place takes a uniform value.
fn committed(p: &Params, block: &Block, coins: &mut Stream) -> Zeroizing<Vec<Fp>> {
    let mut v = Zeroizing::new(vec![Fp::ZERO; p.rows * p.width]);
    let mut bytes = Zeroizing::new([0u8; BITS.div_ceil(8)]);
    coins.squeeze(&mut bytes[..]);
    hold(&block.kappa, &mut v);
    for i in 0..BITS {
        v[at::BITS + i] = Fp::new((bytes[i / 8] >> (i % 8) & 1) as u64);
    }
    for i in at::PAD..at::BITS {
        v[i] = sample_fp(coins);
    }
    for i in at::END..v.len() {
        v[i] = sample_fp(coins);
    }
    v
}

/// The digest of a plain block and its cap.
pub fn commit(block: &Block) -> (Short, Vec<u8>) {
    ct::wiped!(WIPE, {
        let mut coins = argument::coins(&block.context, &block.seed);
        let v = placed(&PLAIN, &committed(&PLAIN, block, &mut coins));
        argument::commit(&setup(&PLAIN), &block.context, &v, &mut coins)
    })
}

fn entries(pre: &Pre) -> Zeroizing<Vec<Fp>> {
    let mut out = Zeroizing::new(Vec::with_capacity(LEAF));
    for i in 0..DIM {
        out.push(Fp::from_i64(pre.a[i] as i64));
    }
    out.push(Fp::new(pre.j[0] as u64));
    out.push(Fp::new(pre.j[1] as u64));
    out.push(pre.e);
    out.extend_from_slice(&pre.mu);
    out
}

/// The salt of an attempt's leaf.
fn salt(block: &Block, attempt: u64) -> Zeroizing<[u8; 32]> {
    let mut x = Xof::labelled(b"glaze-lasting/leaf-salt");
    x.absorb_string(&block.context);
    x.absorb_string(&block.seed);
    x.absorb_string(&attempt.to_le_bytes());
    Zeroizing::new(x.digest32())
}

fn leaf_digest(p: &Params, context: &[u8], attempt: u64, salt: &[u8; 32], values: &[Fp]) -> Short {
    let h = Hasher::with_context(b"glaze-lasting/leaf", context, p.digest);
    let mut x = h.start();
    x.absorb(&attempt.to_le_bytes());
    x.absorb(salt);
    absorb_elements(&mut x, values);
    h.end(x)
}

/// The digests of the leaves on a layout, for attempts first, first + 1, ..., each under a salt from the block's seed.
pub fn leaves(p: &Params, block: &Block, first: u64, pre: &[Pre]) -> Vec<Short> {
    ct::wiped!(WIPE, {
        let mask = committed(p, block, &mut argument::coins(&block.context, &block.seed));
        let mut out = Vec::with_capacity(pre.len());
        for k in 0..pre.len() {
            let mut values = entries(&pre[k]);
            for i in 0..LEAF {
                values[i] -= mask[leaf_entry(i)];
            }
            let attempt = first.wrapping_add(k as u64);
            out.push(leaf_digest(p, &block.context, attempt, &salt(block, attempt), &values));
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
    let (mut low, mut high) = (0i64, 0i64);
    for s in 0..GROUPS[SHELL] {
        let here = equal(s as i64, named);
        w[at::BITS + first_bit(SHELL) + s] = Fp::new(here as u64);
        low = low.wrapping_add(here.wrapping_mul(LOW[s] as i64));
        high = high.wrapping_add(here.wrapping_mul(HIGH[s] as i64));
    }
    w[at::TOP] = Fp::new(top as u64);
    (low, high)
}

/// 0 if the link is true of the entries.
fn linked(st: &Statement, w: &[Fp]) -> u64 {
    let mut off = 0;
    for j in 0..4 {
        off |= (w[at::MU + j] + st.lambda[j] * w[at::E] - st.link[j]).to_u64();
    }
    off
}

/// All entries but those of y, with each bit itself, and 0 if all ranges and equations hold.
fn witness(st: &Statement, block: &Block, pre: &Pre, radius: i64) -> (Zeroizing<Vec<Fp>>, u64) {
    let (n, mut w) = (&st.numbers, Zeroizing::new(vec![Fp::ZERO; at::END]));
    let (held, leaf) = (hold(&block.kappa, &mut w), entries(pre));
    for i in 0..LEAF {
        w[leaf_entry(i)] = leaf[i];
    }
    // Each test below reads sizes that the earlier ones bound, and a sum may wrap only where one of them has failed.
    let mut off = ((pre.j[0] | pre.j[1]) >> 5) as u64 | (radius >> 15) as u64 | linked(st, &w) | held;
    let mut norm = 0i64;
    for i in 0..DIM {
        off |= ((pre.a[i] as i64 + (1 << 13)) >> 14) as u64;
        norm = norm.wrapping_add((pre.a[i] as i64).wrapping_mul(pre.a[i] as i64));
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
    let slack = (st.score - w[at::E] - proved).centered();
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
                w[at::BITS + first_bit(g) + i] = Fp::new(bits[i] as u64);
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
    let (n, mut t) = (&st.numbers, Transcript::new(b"glaze-lasting/proof"));
    t.absorb(b"context", &st.context);
    t.absorb(b"block", &m.block[..PLAIN.digest]);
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
    t.absorb_fps(b"lambda", &st.lambda);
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

/// The place among the weights of products of the square of an entry of rows 0 to 5, or of row 13 and later.
fn square(p: &Params, entry: usize) -> usize {
    if entry < FACTORS { entry } else { entry - (SQUARED - 2 * PAIRED) * p.width }
}

/// The same for the product of entry i with entry 131 + i.
fn product(p: &Params, entry: usize) -> usize {
    PAIRED * p.width + entry
}

/// The constraints on the norm, the shell and the radius.
fn sum_shell(p: &Params, st: &Statement, g: &[Fp], out: &mut Sum, on_bits: &mut [Fp]) {
    for i in 0..DIM {
        out.quad[square(p, at::A + i)] += g[0];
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
    out.quad[product(p, at::SECOND)] -= g[4];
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
    add_columns(&st.rotation, &w, -Fp::ONE, &mut out.lin[at::A..at::BITS]);
}

/// The constraints on the cut, on n1 and on the score.
fn sum_score(p: &Params, st: &Statement, g: &[Fp], out: &mut Sum, on_bits: &mut [Fp]) {
    let n = &st.numbers;
    for j in 0..128 {
        out.quad[product(p, at::KAPPA + j)] += g[0];
    }
    out.quad[product(p, at::PAD)] += g[0];
    out.lin[at::N1] += g[1] - g[0] * Fp::new(1 << CUT_BITS);
    add_range(on_bits, n, 7, -g[0]);
    add_range(on_bits, n, 6, -g[1]);
    out.target -= g[0] * Fp::new(1 << (CUT_BITS - 1)) + g[1] * Fp::from_i64(n.n1);
    out.lin[at::E] -= g[2];
    out.quad[product(p, at::RADIUS)] += g[2] * Fp::from_i64(n.m0);
    out.quad[at::RADIUS] += g[2] * Fp::from_i64(n.m1);
    add_range(on_bits, n, 8, -g[2]);
    out.target += g[2] * (Fp::from_i64(n.constant - n.slack) - st.score);
}

/// The 128 equations for kappa at the roots, and the constraints on its bits.
fn sum_kappa(p: &Params, gamma: &[Fp], out: &mut Sum) {
    let mut h = vec![Fp::ZERO; 256];
    for j in 0..128 {
        out.lin[at::KAPPA + j] += gamma[HATS + j];
        h[j] = gamma[HATS + j];
    }
    // The coefficient kappa_t stands at X^t, and its negative at X^(256 - t).
    let w = back_from_roots(h);
    for t in 0..128 {
        let weight = if t == 0 { w[0] } else { w[t] - w[256 - t] };
        let (first, n, bound) = digits(t);
        for i in 0..n {
            out.lin[first + i] -= weight * Fp::new(range::weight(2 * bound as u64, i));
        }
        out.target -= weight * Fp::from_i64(bound);
    }
    for i in at::HELD..at::END {
        out.quad[square(p, i)] += gamma[DIGITS + i - at::HELD];
        out.lin[i] -= gamma[DIGITS + i - at::HELD];
    }
}

/// One combination of all constraints. At a committed bit u the bit itself is d + (1 - 2 d) u for the sent d.
fn sum(su: &Setup, st: &Statement, c: &[Fp], g: &[i16], m: &Sent, gamma: &[Fp]) -> Sum {
    let (p, mut out, mut on_bits) = (&su.p, Sum::new(su), [Fp::ZERO; BITS]);
    sum_shell(p, st, &gamma[NORMED..], &mut out, &mut on_bits);
    sum_roots(st, c, gamma, &mut out, &mut on_bits);
    sum_score(p, st, &gamma[LAST_ROW + 1..], &mut out, &mut on_bits);
    sum_kappa(p, gamma, &mut out);
    for j in 0..4 {
        out.lin[at::MU + j] += gamma[LINKS + j];
        out.lin[at::E] += gamma[LINKS + j] * st.lambda[j];
        out.target += gamma[LINKS + j] * st.link[j];
    }
    for j in 0..m.z.len() {
        out.lin[at::Y + j] += gamma[TESTS + j];
        out.target += gamma[TESTS + j] * Fp::from_i64(m.z[j]);
    }
    add_columns(g, &gamma[TESTS..HATS], Fp::ONE, &mut out.lin[at::A..at::BITS]);
    for i in 0..BITS {
        out.quad[square(p, at::BITS + i)] += gamma[i];
        let flipped = on_bits[i] * Fp::new(m.flips[i] as u64);
        out.lin[at::BITS + i] += on_bits[i] - flipped - flipped - gamma[i];
        out.target -= flipped;
    }
    let lin = placed(p, &out.lin);
    out.lin.copy_from_slice(&lin);
    out
}

fn sums(su: &Setup, st: &Statement, g: &[i16], m: &Sent, t: &Transcript) -> Vec<Sum> {
    let gamma = argument::combinations(su, t, CONSTRAINTS);
    let c = at_roots(residues(&st.c));
    let mut out = Vec::with_capacity(gamma.len());
    for k in 0..gamma.len() {
        out.push(sum(su, st, &c, g, m, &gamma[k]));
    }
    out
}

/// What the witness adds to the committed values, by place: the sent entries, and zero elsewhere.
fn offsets(p: &Params, m: &Sent) -> Zeroizing<Vec<Fp>> {
    let mut d = Zeroizing::new(vec![Fp::ZERO; p.rows * p.width]);
    for i in 0..LEAF {
        d[place(p, leaf_entry(i))] = m.leaf[i];
    }
    for j in 0..m.masked.len() {
        d[place(p, at::Y + j)] = m.masked[j];
    }
    for i in 0..LATER {
        d[place(p, later_entry(i))] = m.later[i];
    }
    d
}

fn write_entries(m: &Sent, w: &mut Writer) {
    w.fps(&m.leaf);
    w.bytes(&m.salt);
    w.fps(&m.masked);
    for j in 0..m.z.len() {
        let moved = m.z[j].wrapping_add(1 << (TEST.z_bits - 1)) as u64;
        w.bits(moved & ((1 << TEST.z_bits) - 1), TEST.z_bits);
    }
    w.fps(&m.later);
    for i in 0..BITS {
        w.bits(m.flips[i] as u64, 1);
    }
}

fn read_entries(p: &Params, context: &[u8], root: Digest, test: Vec<Fp>, r: &mut Reader) -> Sent {
    let block = argument::digest(p, context, &root, &test);
    let leaf = r.fps(LEAF);
    let mut salt = [0u8; 32];
    salt.copy_from_slice(&r.bytes(32));
    let masked = r.fps(TEST.rows);
    let mut z = vec![0i64; TEST.rows];
    for j in 0..z.len() {
        let moved = r.bits(TEST.z_bits) as i64 - (1 << (TEST.z_bits - 1));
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
fn open_leaf(p: &Params, b: &Block, c: &Committed, mask: &[Fp], w: &[Fp], salt: &[u8; 32]) -> Sent {
    let mut leaf = Vec::with_capacity(LEAF);
    for i in 0..LEAF {
        leaf.push(w[leaf_entry(i)] - mask[leaf_entry(i)]);
    }
    let (root, test, salt) = (ct::open(*c.root()), c.test().to_vec(), *salt);
    ct::open_slice(&test);
    let (block, z) = (argument::digest(p, &b.context, &root, &test), Vec::new());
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
fn trials(t: &Transcript, mask: &[Fp], a: &[i32; DIM], d: &mut Draw) -> Option<Trial> {
    let (rounder, rows) = (Rounder::new(), TEST.rows);
    for _ in 0..short::TRIALS {
        let (mut y, mut z) = (Zeroizing::new(vec![0i64; rows]), Zeroizing::new(vec![0i64; rows]));
        short::mask(&TEST, d, &rounder, &mut y);
        let mut masked = Zeroizing::new(Vec::with_capacity(rows));
        for j in 0..rows {
            masked.push(Fp::from_i64(y[j]) - mask[at::Y + j]);
        }
        let g = Zeroizing::new(short::matrix(&TEST, &mut with_mask(t, &masked).1));
        short::respond(&g, a, &y, &mut z);
        if short::keep(&TEST, d, &y, &z) {
            ct::open_slice(&g);
            return Some(Trial { g: g.to_vec(), masked: masked.to_vec(), z: z.to_vec() });
        }
    }
    None
}

/// The entries that follow a kept trial, and the transcript with them.
fn after_test(mask: &[Fp], w: &[Fp], m: &mut Sent, t: &Transcript) -> Transcript {
    for i in 0..LATER {
        m.later.push(w[later_entry(i)] - mask[later_entry(i)]);
    }
    for i in at::BITS..at::HELD {
        m.flips.push(((w[i].to_u64() ^ mask[i].to_u64()) & 1) as u8);
    }
    let mut t = with_mask(t, &m.masked).0;
    absorb_later(&mut t, m);
    t
}

/// The steps of a plain proof after the test.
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
    (m.masked, m.z) = (kept.masked, kept.z);
    let (t, mut out) = (after_test(mask, w, &mut m, t), Writer::new(most(&PLAIN)));
    out.bytes(&m.root[..su.p.digest]);
    out.fps(&m.test);
    write_entries(&m, &mut out);
    let sums = sums(su, st, &kept.g, &m, &t);
    if !argument::finish(su, &st.context, c, &offsets(&su.p, &m), &sums, t, &mut out) {
        return Err(Fail::Tries);
    }
    Ok(out.finish())
}

/// The draws of the trials.
fn draws(st: &Statement, block: &Block, fresh: &[u8]) -> Draw {
    Draw::new("glaze-lasting/trials", &[&block.context, &st.attempt.to_le_bytes(), &block.seed, fresh])
}

/// The witness, once form and ranges have passed.
fn tested(
    p: &Params,
    st: &Statement,
    block: &Block,
    cap: &[u8],
    pre: &Pre,
    radius: i64,
) -> Result<Zeroizing<Vec<Fp>>, Fail> {
    if !well_formed(st) || st.context != block.context || cap.len() != p.cap_bytes() {
        return Err(Fail::Form);
    }
    let (w, off) = witness(st, block, pre, radius);
    if ct::open(off != 0) {
        return Err(Fail::Witness);
    }
    Ok(w)
}

/// The plain proof, with the opened leaf and its salt. The radius has 10 bits after the point. A block proves once.
/// The proof is not opened here.
pub fn prove(
    st: &Statement,
    block: &Block,
    cap: &[u8],
    pre: &Pre,
    radius: i64,
    fresh: &[u8],
) -> Result<Vec<u8>, Fail> {
    ct::wiped!(WIPE, {
        let w = tested(&PLAIN, st, block, cap, pre, radius)?;
        let (su, mut coins) = (setup(&PLAIN), argument::coins(&block.context, &block.seed));
        let mask = committed(&PLAIN, block, &mut coins);
        let c = argument::reopen(&su, &block.context, &placed(&PLAIN, &mask), &mut coins, cap);
        let c = c.ok_or(Fail::Form)?;
        let m = open_leaf(&PLAIN, block, &c, &mask, &w, &salt(block, st.attempt));
        let t = opening(st, &m);
        let kept = trials(&t, &mask, &pre.a, &mut draws(st, block, fresh)).ok_or(Fail::Tries)?;
        conclude(&su, st, &c, &mask, &w, m, &t, kept)
    })
}

fn read(context: &[u8], r: &mut Reader) -> Sent {
    let root = r.digest(PLAIN.digest);
    let test = r.fps(PLAIN.tests * PLAIN.test_length());
    read_entries(&PLAIN, context, root, test, r)
}

/// The checks after the test.
fn accept(
    su: &Setup,
    st: &Statement,
    m: &Sent,
    mut t: Transcript,
    g: &[i16],
    r: &mut Reader,
) -> Option<Opened> {
    absorb_later(&mut t, m);
    let sums = sums(su, st, g, m, &t);
    argument::check(su, &st.context, &m.root, &m.test, &offsets(&su.p, m), &sums, t, r)?;
    if !r.end() {
        return None;
    }
    Some(Opened { block: m.block, leaf: leaf_digest(&su.p, &st.context, st.attempt, &m.salt, &m.leaf) })
}

/// The digests that the proof opens to, or None. The caller tests them against the node that it holds.
pub fn verify(st: &Statement, proof: &[u8]) -> Option<Opened> {
    if !well_formed(st) || proof.len() > most(&PLAIN) {
        return None;
    }
    let mut r = Reader::new(proof);
    let m = read(&st.context, &mut r);
    if !short::bounded(&TEST, &m.z) {
        return None;
    }
    let (t, mut s) = with_mask(&opening(st, &m), &m.masked);
    accept(&setup(&PLAIN), st, &m, t, &short::matrix(&TEST, &mut s), &mut r)
}

#[cfg(feature = "lab")]
pub mod lab;
pub mod tossed;

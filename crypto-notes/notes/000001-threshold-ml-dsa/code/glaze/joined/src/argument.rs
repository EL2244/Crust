//! The argument under both relations, after SmallWood [Feneuil and Rivain, ePrint 2025/1085], on the commitment of
//! [glaze_proof::pcs]. Rows of entries are committed as polynomials before the toss. Every constraint is a sum over
//! places of a public weight times an entry, or times two entries of one column, so one polynomial serves each of the
//! random combinations. The leaves of the tree have no salt: a polynomial of uniform coefficients, the blind,
//! stands in the first column and enters no constraint.
use crate::form::Params;
use crate::tree::{self, hashers};
use glaze_proof::Fp;
use glaze_proof::field::batch_inverse;
use glaze_proof::hash::{Digest, Hasher, Transcript, Tree, absorb_elements, nodes_needed};
use glaze_proof::hash::{sample_fp, sample_fps, sample_index, sample_rows};
use glaze_proof::pack::Reader;
use glaze_proof::pcs::{self, Batch, Shape, View};
use glaze_proof::poly::{Interp, dot, eval, intt, ntt, small_points};
use mldsa::keccak::{Stream, Xof};
use zeroize::{Zeroize, Zeroizing};

/// A working copy that is wiped when it is dropped.
#[cfg(not(lean))]
macro_rules! held {
    ($value:expr) => {
        Zeroizing::new($value)
    };
}

/// The translation to Lean reads the value alone.
#[cfg(lean)]
macro_rules! held {
    ($value:expr) => {
        $value
    };
}

/// A digest of the argument: as many bytes as its parameters say, and then zeros.
pub type Short = Digest;
/// A prover gives up at this counter of work.
const COUNTER_END: u32 = 1 << 24;

/// The layout of one kind of block.
pub struct Setup {
    /// Its lengths and counts.
    pub p: Params,
    /// The pairs of rows whose entries multiply.
    pub pairs: Vec<(usize, usize)>,
    /// The commitment: the blind, the rows, and the masks.
    pub shape: Shape,
    row: Interp,
    places: Interp,
}

impl Setup {
    /// The layout for these parameters and products.
    pub fn new(p: &Params, pairs: Vec<(usize, usize)>) -> Setup {
        let mut degrees = vec![p.layer() - 1; p.rows + 1];
        degrees.resize(p.rows + 1 + p.combinations, p.degree());
        let shape = Shape::new(&degrees, p.width, p.layers, p.points, p.positions, p.tests, p.log_leaves);
        let (row, places) = (Interp::new(small_points(0, p.layer())), Interp::new(small_points(0, p.width)));
        Setup { p: *p, pairs, shape, row, places }
    }

    /// The subgroup on which a prover forms its polynomials.
    fn domain(&self) -> usize {
        (self.p.degree() + 1).next_power_of_two()
    }

    /// The rows by which the last column of a mask lies lower.
    fn down(&self) -> usize {
        self.p.mask_columns() * self.p.width + self.p.points - self.p.degree() - 1
    }

    /// The place in the list of values at point i of the first column of mask k, which is not sent.
    fn solved(&self, i: usize, k: usize) -> usize {
        i * self.shape.nu + self.shape.first[1 + self.p.rows + k]
    }
}

/// The bit stream of a proof as glaze_proof::pack reads it, in room that never moves and is wiped when dropped.
pub struct Writer {
    out: Zeroizing<Vec<u8>>,
    acc: u128,
    held: u32,
}

impl Drop for Writer {
    fn drop(&mut self) {
        self.acc.zeroize();
    }
}

impl Writer {
    /// An empty stream with room for so many bytes.
    pub fn new(room: usize) -> Writer {
        Writer { out: Zeroizing::new(Vec::with_capacity(room)), acc: 0, held: 0 }
    }

    /// Appends v, which lies below 2^n for n up to 64.
    pub fn bits(&mut self, v: u64, n: u32) {
        self.acc |= (v as u128) << self.held;
        self.held += n;
        while self.held >= 8 {
            self.out.push(self.acc as u8);
            self.acc >>= 8;
            self.held -= 8;
        }
    }

    /// Appends field elements.
    pub fn fps(&mut self, v: &[Fp]) {
        for i in 0..v.len() {
            self.bits(v[i].to_u64(), glaze_proof::field::BITS);
        }
    }

    /// Appends bytes.
    pub fn bytes(&mut self, b: &[u8]) {
        for i in 0..b.len() {
            self.bits(b[i] as u64, 8);
        }
    }

    /// The stream, with its last byte filled by zero bits.
    pub fn finish(mut self) -> Vec<u8> {
        if self.held > 0 {
            self.out.push(self.acc as u8);
        }
        core::mem::take(&mut self.out)
    }
}

/// The coins of a block, from its context and its secret seed.
pub fn coins(context: &[u8], seed: &[u8; 32]) -> Stream {
    let mut x = Xof::labelled(b"glaze-joined/block-coins");
    x.absorb_string(context);
    x.absorb_string(seed);
    x.finish()
}

/// The digest of a block.
pub fn digest(p: &Params, context: &[u8], root: &Digest, test: &[Fp]) -> Short {
    let h = Hasher::with_context(b"glaze-joined/block-digest", context, p.digest);
    let mut x = h.start();
    x.absorb(&root[..p.digest]);
    absorb_elements(&mut x, test);
    h.end(x)
}

fn test_challenge(su: &Setup, context: &[u8], root: &Digest) -> Vec<Vec<Fp>> {
    let mut x = Xof::labelled(b"glaze-joined/degree-test");
    x.absorb_string(context);
    x.absorb_string(&root[..su.p.digest]);
    pcs::test_challenge(&su.shape, &mut x.finish())
}

/// A block as its prover holds it.
pub struct Committed {
    polys: Zeroizing<Vec<Vec<Fp>>>,
    batch: Batch,
}

impl Committed {
    /// The root of the tree.
    pub fn root(&self) -> &Digest {
        &self.batch.root
    }

    /// The polynomials of the degree test.
    pub fn test(&self) -> &[Fp] {
        &self.batch.test
    }
}

/// The nodes of a cap, or None if the length is another.
fn read_cap(p: &Params, bytes: &[u8]) -> Option<Vec<Digest>> {
    if bytes.len() != p.cap_bytes() {
        return None;
    }
    let mut out = vec![[0u8; 64]; bytes.len() / p.digest];
    for i in 0..out.len() {
        out[i][..p.digest].copy_from_slice(&bytes[i * p.digest..(i + 1) * p.digest]);
    }
    Some(out)
}

/// A uniform polynomial of the masks' degree whose values on the places sum to zero.
fn mask(su: &Setup, coins: &mut Stream) -> Vec<Fp> {
    let mut m = sample_fps(coins, su.p.degree() + 1);
    let mut sum = Fp::ZERO;
    for c in 0..su.p.width {
        sum += eval(&m, su.places.points[c]);
    }
    m[0] -= sum * Fp::new(su.p.width as u64).inverse();
    m
}

/// The polynomials of a block with these values at all places, row by row.
fn polynomials(su: &Setup, values: &[Fp], coins: &mut Stream) -> Zeroizing<Vec<Vec<Fp>>> {
    let (p, mut polys) = (&su.p, Zeroizing::new(Vec::with_capacity(su.shape.degs.len())));
    polys.push(sample_fps(coins, p.layer()));
    for r in 0..p.rows {
        let mut v = Zeroizing::new(Vec::with_capacity(p.layer()));
        v.extend_from_slice(&values[r * p.width..(r + 1) * p.width]);
        for _ in 0..p.points {
            v.push(sample_fp(coins));
        }
        polys.push(su.row.coeffs(&v));
    }
    for _ in 0..p.combinations {
        polys.push(mask(su, coins));
    }
    polys
}

/// The columns of the commitment's matrix in a row, each of one layer's values, with the draws of pcs::commit.
fn columns(su: &Setup, polys: &[Vec<Fp>], coins: &mut Stream) -> Zeroizing<Vec<Fp>> {
    let (p, layer, last, down) = (&su.p, su.p.layer(), su.p.mask_columns() - 1, su.down());
    let mut m = Zeroizing::new(vec![Fp::ZERO; su.shape.beta * su.shape.nc * layer]);
    for j in 0..=p.rows {
        m[j * layer..(j + 1) * layer].copy_from_slice(&polys[j]);
    }
    for j in p.rows + 1..polys.len() {
        let first = su.shape.first[j] * layer;
        for i in 0..=p.degree() {
            let c = (i / p.width).min(last);
            m[first + c * layer + i - c * p.width + if c == last { down } else { 0 }] = polys[j][i];
        }
        for c in 1..=last {
            for i in 0..p.points {
                let x = sample_fp(coins);
                m[first + (c - 1) * layer + p.width + i] += x;
                m[first + c * layer + i + if c == last { down } else { 0 }] -= x;
            }
        }
    }
    m
}

/// The polynomials whose values fill the leaves: the rows of the matrix, then the masks of the degree test.
fn leaf_polys(su: &Setup, polys: &[Vec<Fp>], coins: &mut Stream) -> Zeroizing<Vec<Vec<Fp>>> {
    let (sh, m, layer) = (&su.shape, columns(su, polys, coins), su.p.layer());
    let mut out = Zeroizing::new(Vec::with_capacity(sh.nr + sh.eta));
    for i in 0..sh.nr {
        let mut values = Zeroizing::new(Vec::with_capacity(sh.nc + sh.queries));
        for c in 0..sh.nc {
            values.push(m[(i / layer * sh.nc + c) * layer + i % layer]);
        }
        for _ in 0..sh.queries {
            values.push(sample_fp(coins));
        }
        out.push(sh.lvcs.coeffs(&values));
    }
    for _ in 0..sh.eta {
        out.push(sample_fps(coins, sh.nc + sh.queries));
    }
    out
}

/// The root and the cap of the tree over these polynomials.
fn planted(su: &Setup, context: &[u8], rows: &[Vec<Fp>]) -> (Digest, Vec<u8>) {
    let p = &su.p;
    let nodes = tree::cap(p, context, rows);
    let mut cap = Vec::with_capacity(p.cap_bytes());
    for i in 0..nodes.len() {
        cap.extend_from_slice(&nodes[i][..p.digest]);
    }
    (Tree::build(nodes, &hashers(p, context).node).root(), cap)
}

/// The polynomials of the degree test under these coefficients.
fn tested(su: &Setup, rows: &[Vec<Fp>], gamma: &[Vec<Fp>]) -> Zeroizing<Vec<Fp>> {
    let (p, nr, len) = (&su.p, su.shape.nr, su.p.test_length());
    let mut test = Zeroizing::new(Vec::with_capacity(p.tests * len));
    for k in 0..p.tests {
        test.extend_from_slice(&rows[nr + k]);
        for i in 0..nr {
            for t in 0..len {
                test[k * len + t] += gamma[k][i] * rows[i][t];
            }
        }
    }
    test
}

/// Commits to the values at all places: the digest of the block and the cap of its tree, as pcs::commit gives them.
pub fn commit(su: &Setup, context: &[u8], values: &[Fp], coins: &mut Stream) -> (Short, Vec<u8>) {
    let rows = leaf_polys(su, &polynomials(su, values, coins), coins);
    let (root, cap) = planted(su, context, &rows);
    (digest(&su.p, context, &root, &tested(su, &rows, &test_challenge(su, context, &root))), cap)
}

/// The root and the cap alone, for a block whose test waits for a toss.
pub fn root(su: &Setup, context: &[u8], values: &[Fp], coins: &mut Stream) -> (Digest, Vec<u8>) {
    planted(su, context, &leaf_polys(su, &polynomials(su, values, coins), coins))
}

/// The digest of this block, on the same values and coins, under tossed coefficients.
pub fn digest_under(
    su: &Setup,
    context: &[u8],
    values: &[Fp],
    coins: &mut Stream,
    root: &Digest,
    gamma: &[Vec<Fp>],
) -> Short {
    let rows = leaf_polys(su, &polynomials(su, values, coins), coins);
    digest(&su.p, context, root, &tested(su, &rows, gamma))
}

/// The block again, on the same values and coins, from its cap. A cap of another length gives None.
pub fn reopen(
    su: &Setup,
    context: &[u8],
    values: &[Fp],
    coins: &mut Stream,
    cap: &[u8],
) -> Option<Committed> {
    let mut c = untested(su, context, values, coins, cap)?;
    let gamma = test_challenge(su, context, &c.batch.root);
    c.batch.set_test(&su.shape, &gamma);
    Some(c)
}

/// The same under tossed coefficients.
pub fn reopen_under(
    su: &Setup,
    context: &[u8],
    values: &[Fp],
    coins: &mut Stream,
    cap: &[u8],
    gamma: &[Vec<Fp>],
) -> Option<Committed> {
    let mut c = untested(su, context, values, coins, cap)?;
    c.batch.set_test(&su.shape, gamma);
    Some(c)
}

fn untested(su: &Setup, context: &[u8], values: &[Fp], coins: &mut Stream, cap: &[u8]) -> Option<Committed> {
    let polys = polynomials(su, values, coins);
    let (h, cap) = (hashers(&su.p, context), read_cap(&su.p, cap)?);
    let batch = pcs::commit_from_cap(&su.shape, &polys, coins, &h, cap)?;
    Some(Committed { polys, batch })
}

/// One combination of all constraints: the sum of lin times the entry over all places, and of quad times the two
/// entries over all pairs of rows and columns, is the target.
pub struct Sum {
    /// A weight for each place.
    pub lin: Vec<Fp>,
    /// A weight for each pair of rows and column.
    pub quad: Vec<Fp>,
    /// The right side.
    pub target: Fp,
}

impl Drop for Sum {
    fn drop(&mut self) {
        self.lin.zeroize();
        self.target.zeroize();
    }
}

impl Sum {
    /// The empty combination.
    pub fn new(su: &Setup) -> Sum {
        Sum {
            lin: vec![Fp::ZERO; su.p.rows * su.p.width],
            quad: vec![Fp::ZERO; su.pairs.len() * su.p.width],
            target: Fp::ZERO,
        }
    }

    /// The left side less the right side, on these entries.
    #[cfg(feature = "lab")]
    pub fn miss(&self, su: &Setup, entries: &[Fp]) -> Fp {
        let (mut acc, width) = (dot(&self.lin, entries, self.lin.len()) - self.target, su.p.width);
        for p in 0..su.pairs.len() {
            let (a, b) = su.pairs[p];
            for c in 0..width {
                acc += self.quad[p * width + c] * entries[a * width + c] * entries[b * width + c];
            }
        }
        acc
    }
}

/// The coefficients of the combinations of so many constraints.
pub fn combinations(su: &Setup, t: &Transcript, constraints: usize) -> Vec<Vec<Fp>> {
    sample_rows(&mut t.stream(b"combinations"), su.p.combinations, constraints)
}

/// The values of a polynomial on the prover's subgroup.
fn spread(su: &Setup, c: &[Fp], w: Fp) -> Vec<Fp> {
    let mut a = vec![Fp::ZERO; su.domain()];
    a[..c.len()].copy_from_slice(c);
    ntt(&mut a, w);
    a
}

/// The rows of the witness on the subgroup: each committed polynomial plus the one that takes the offsets on the
/// places and zero on the other points.
fn witness_rows(su: &Setup, c: &Committed, offsets: &[Fp], w: Fp) -> Zeroizing<Vec<Vec<Fp>>> {
    let (mut out, width) = (Zeroizing::new(Vec::with_capacity(su.p.rows)), su.p.width);
    for r in 0..su.p.rows {
        let mut p = Zeroizing::new(su.row.coeffs(&offsets[r * width..(r + 1) * width]));
        for i in 0..p.len() {
            p[i] += c.polys[1 + r][i];
        }
        out.push(spread(su, &p, w));
    }
    out
}

/// The sent polynomial of one combination, less its constant coefficient.
fn sent_poly(su: &Setup, rows: &[Vec<Fp>], products: &[Vec<Fp>], sum: &Sum, mask: &[Fp], w: Fp) -> Vec<Fp> {
    let (mut acc, width) = (Zeroizing::new(vec![Fp::ZERO; su.domain()]), su.p.width);
    for r in 0..su.p.rows {
        let weight = held!(spread(su, &held!(su.places.coeffs(&sum.lin[r * width..(r + 1) * width])), w));
        for x in 0..acc.len() {
            acc[x] += weight[x] * rows[r][x];
        }
    }
    for p in 0..su.pairs.len() {
        let weight = held!(spread(su, &held!(su.places.coeffs(&sum.quad[p * width..(p + 1) * width])), w));
        for x in 0..acc.len() {
            acc[x] += weight[x] * products[p][x];
        }
    }
    intt(&mut acc, w);
    let mut q = Vec::with_capacity(su.p.degree());
    for i in 1..=su.p.degree() {
        q.push(acc[i] + mask[i]);
    }
    q
}

/// The labels of the two steps that ask for work.
const POINTS: &[u8] = b"glaze-joined/points";
const POSITIONS: &[u8] = b"glaze-joined/positions";

/// The digest behind a step of work. It and all that it gives are opened.
fn work_digest(t: &Transcript) -> Digest {
    let mut d = [0u8; 64];
    t.stream(b"work").squeeze(&mut d);
    ct::open(d)
}

/// The stream of a counter, if its first four bytes have the bits of work zero. Its next bytes give the challenge.
fn worked(label: &[u8], bits: u32, d: &Digest, counter: u32) -> Option<Stream> {
    let mut s = Xof::labelled(label).with(d).with(&(counter as u64).to_le_bytes()).finish();
    let mut b = [0u8; 4];
    s.squeeze(&mut b);
    if u32::from_le_bytes(b) & ((1 << bits) - 1) == 0 { Some(s) } else { None }
}

/// The least counter that does the work.
fn work(label: &[u8], bits: u32, t: &Transcript) -> Option<(u32, Stream)> {
    let d = work_digest(t);
    let counter = tree::work(label, &d, bits, COUNTER_END)?;
    Some((counter, worked(label, bits, &d, counter)?))
}

/// The distinct points, at or above 2^20.
fn draw_points(p: &Params, s: &mut Stream) -> Vec<Fp> {
    let mut v: Vec<Fp> = Vec::with_capacity(p.points);
    while v.len() < p.points {
        let x = sample_fp(s);
        if x.to_u64() >= 1 << 20 && !v.contains(&x) {
            v.push(x);
        }
    }
    v
}

/// The distinct positions, rising.
fn draw_positions(p: &Params, s: &mut Stream) -> Vec<usize> {
    let mut v: Vec<usize> = Vec::with_capacity(p.positions);
    while v.len() < p.positions {
        let x = sample_index(s, 1 << p.log_leaves);
        if !v.contains(&x) {
            v.push(x);
        }
    }
    v.sort_unstable();
    v
}

fn absorb_polys(t: &mut Transcript, q: &[Vec<Fp>]) {
    for k in 0..q.len() {
        t.absorb_fps(b"polynomial", &q[k]);
    }
}

fn absorb_values(t: &mut Transcript, counter: u32, v: &[Fp], masked: &[Fp]) {
    t.absorb_number(b"counter", counter as u64);
    t.absorb_fps(b"values", v);
    t.absorb_fps(b"masked values", masked);
}

/// Whether the value at this place of the list is one that the verifier solves.
fn is_solved(su: &Setup, at: usize) -> bool {
    let mut found = false;
    for k in 0..su.p.combinations {
        found |= at == su.solved(at / su.shape.nu, k);
    }
    found
}

/// Writes the values that the verifier does not solve.
fn write_values(su: &Setup, v: &[Fp], out: &mut Writer) {
    for at in 0..v.len() {
        if !is_solved(su, at) {
            out.fps(&v[at..at + 1]);
        }
    }
}

/// Writes digests of size bytes.
fn write_nodes(nodes: &[Digest], size: usize, out: &mut Writer) {
    for i in 0..nodes.len() {
        out.bytes(&nodes[i][..size]);
    }
}

/// The sent values at their places, with zero at those that the verifier solves.
fn with_gaps(su: &Setup, sent: &[Fp]) -> Vec<Fp> {
    let (mut v, mut next) = (vec![Fp::ZERO; su.p.points * su.shape.nu], 0);
    for at in 0..v.len() {
        if !is_solved(su, at) {
            v[at] = sent[next];
            next += 1;
        }
    }
    v
}

/// The prover's steps from the combinations to the values at the points. Each entry of the witness is the committed
/// value plus its offset. It gives false if the work ran out. It opens the digest of the work, the counter and the points, and nothing else.
pub fn front(
    su: &Setup,
    c: &Committed,
    offsets: &[Fp],
    sums: &[Sum],
    t: &mut Transcript,
    out: &mut Writer,
) -> bool {
    let (p, w) = (&su.p, Fp::root_of_unity(su.domain()));
    let rows = witness_rows(su, c, offsets, w);
    let mut products = Zeroizing::new(Vec::with_capacity(su.pairs.len()));
    for i in 0..su.pairs.len() {
        let (a, b) = su.pairs[i];
        let mut v = Vec::with_capacity(su.domain());
        for x in 0..su.domain() {
            v.push(rows[a][x] * rows[b][x]);
        }
        products.push(v);
    }
    let mut q = Zeroizing::new(Vec::with_capacity(p.combinations));
    for k in 0..p.combinations {
        q.push(sent_poly(su, &rows, &products, &sums[k], &c.polys[1 + p.rows + k], w));
        out.fps(&q[k]);
    }
    absorb_polys(t, &q);
    let Some((first, mut s)) = work(POINTS, p.work[0], t) else { return false };
    let points = draw_points(p, &mut s);
    let (v, masked) = c.batch.evals(&su.shape, &points);
    let (v, masked) = (Zeroizing::new(v), Zeroizing::new(masked));
    out.bits(first as u64, 32);
    write_values(su, &v, out);
    out.fps(&masked);
    absorb_values(t, first, &v, &masked);
    true
}

/// The opening of the tree at rising positions.
pub fn back(su: &Setup, context: &[u8], c: &Committed, positions: &[usize], out: &mut Writer) {
    let (columns, _, nodes) = c.batch.open(&su.shape, positions, &hashers(&su.p, context));
    out.fps(&Zeroizing::new(columns));
    write_nodes(&held!(nodes), su.p.digest, out);
}

/// Both, with positions from the transcript.
pub fn finish(
    su: &Setup,
    context: &[u8],
    c: &Committed,
    offsets: &[Fp],
    sums: &[Sum],
    mut t: Transcript,
    out: &mut Writer,
) -> bool {
    if !front(su, c, offsets, sums, &mut t, out) {
        return false;
    }
    let Some((second, mut s)) = work(POSITIONS, su.p.work[1], &t) else { return false };
    out.bits(second as u64, 32);
    back(su, context, c, &draw_positions(&su.p, &mut s), out);
    true
}

/// The whole polynomial of a combination: its values on the places sum to the target.
fn with_constant(su: &Setup, q: &[Fp], target: Fp) -> Vec<Fp> {
    let mut whole = Vec::with_capacity(q.len() + 1);
    whole.push(Fp::ZERO);
    whole.extend_from_slice(q);
    let mut sum = Fp::ZERO;
    for c in 0..su.p.width {
        sum += eval(&whole, su.places.points[c]);
    }
    whole[0] = (target - sum) * Fp::new(su.p.width as u64).inverse();
    whole
}

/// The whole polynomials of all combinations.
fn with_constants(su: &Setup, sent: &[Vec<Fp>], sums: &[Sum]) -> Vec<Vec<Fp>> {
    let mut q = Vec::with_capacity(su.p.combinations);
    for k in 0..su.p.combinations {
        q.push(with_constant(su, &sent[k], sums[k].target));
    }
    q
}

/// The left side of a combination at a point, from the weights of the places there and the values of the rows.
fn at_point(su: &Setup, sum: &Sum, weights: &[Fp], rows: &[Fp]) -> Fp {
    let (mut acc, width) = (Fp::ZERO, su.p.width);
    for r in 0..su.p.rows {
        acc += dot(&sum.lin[r * width..], weights, width) * rows[r];
    }
    for p in 0..su.pairs.len() {
        let (a, b) = su.pairs[p];
        acc += dot(&sum.quad[p * width..], weights, width) * rows[a] * rows[b];
    }
    acc
}

/// Sets the value of each mask's first column at each point, so that the mask takes the value that the sent
/// polynomial asks of it. The opening of the commitment then tests these values.
fn solve(su: &Setup, offsets: &[Fp], sums: &[Sum], q: &[Vec<Fp>], points: &[Fp], v: &mut [Fp]) {
    let (sh, p, last) = (&su.shape, &su.p, su.p.mask_columns() - 1);
    let mut inverses = points.to_vec();
    batch_inverse(&mut inverses);
    for i in 0..p.points {
        let e = points[i];
        let (wide, narrow) = (su.row.weights(e), su.places.weights(e));
        let mut rows = Vec::with_capacity(p.rows);
        for r in 0..p.rows {
            rows.push(v[i * sh.nu + 1 + r] + dot(&offsets[r * p.width..], &wide, p.width));
        }
        let step = e.pow(p.width as u64);
        let end = step.pow(last as u64) * inverses[i].pow(su.down() as u64);
        for k in 0..p.combinations {
            let at = su.solved(i, k);
            let rest = eval(&v[at + 1..at + last], step) * step + v[at + last] * end;
            v[at] = eval(&q[k], e) - at_point(su, &sums[k], &narrow, &rows) - rest;
        }
    }
}

/// The points, and the values that a proof claims there.
pub struct Claimed {
    points: Vec<Fp>,
    v: Vec<Fp>,
    masked: Vec<Fp>,
}

/// The verifier's steps from the combinations to the values at the points.
pub fn check_front(
    su: &Setup,
    offsets: &[Fp],
    sums: &[Sum],
    t: &mut Transcript,
    r: &mut Reader,
) -> Option<Claimed> {
    let (sh, p) = (&su.shape, &su.p);
    let sent = r.rows(p.combinations, p.degree());
    absorb_polys(t, &sent);
    let first = r.bits(32) as u32;
    let mut s = worked(POINTS, p.work[0], &work_digest(t), first)?;
    let points = draw_points(p, &mut s);
    let mut v = with_gaps(su, &r.fps(p.points * (sh.nu - p.combinations)));
    let masked = r.fps(p.points * sh.beta * p.positions);
    solve(su, offsets, sums, &with_constants(su, &sent, sums), &points, &mut v);
    absorb_values(t, first, &v, &masked);
    Some(Claimed { points, v, masked })
}

/// The test of the opening at rising positions. It reads up to the last node, and gives the count of nodes.
#[allow(clippy::too_many_arguments)]
pub fn check_back(
    su: &Setup,
    context: &[u8],
    root: &Digest,
    test: &[Fp],
    gamma: &[Vec<Fp>],
    claimed: &Claimed,
    positions: &[usize],
    r: &mut Reader,
) -> Option<usize> {
    let (sh, p) = (&su.shape, &su.p);
    let columns = r.fps(p.positions * sh.column_len());
    let nodes = r.digests(nodes_needed(positions, p.log_leaves), p.digest);
    let (v, vbar) = (&claimed.v[..], &claimed.masked[..]);
    let view = View { root, test, v, vbar, cols: &columns, salts: &[], nodes: &nodes };
    pcs::check(sh, &view, gamma, &claimed.points, positions, &hashers(p, context))?;
    Some(nodes.len())
}

/// Both, with coefficients from the root and positions from the transcript. The caller then tests the end of the
/// stream, which also shows a bad read.
#[allow(clippy::too_many_arguments)]
pub fn check(
    su: &Setup,
    context: &[u8],
    root: &Digest,
    test: &[Fp],
    offsets: &[Fp],
    sums: &[Sum],
    mut t: Transcript,
    r: &mut Reader,
) -> Option<usize> {
    let claimed = check_front(su, offsets, sums, &mut t, r)?;
    let second = r.bits(32) as u32;
    let positions = draw_positions(&su.p, &mut worked(POSITIONS, su.p.work[1], &work_digest(&t), second)?);
    check_back(su, context, root, test, &test_challenge(su, context, root), &claimed, &positions, r)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::form::{NARROW, WIDE};

    #[test]
    fn the_search_finds_the_least_counter() {
        let p = &NARROW.block;
        for x in 0..40u8 {
            let least = (0..).find(|&c| worked(POINTS, p.work[0], &[x; 64], c).is_some());
            assert_eq!(tree::work(POINTS, &[x; 64], p.work[0], COUNTER_END), least);
        }
        let found = tree::work(POSITIONS, &[1; 64], p.work[1], COUNTER_END).expect("a counter");
        let holds = |x: u8| worked(POSITIONS, p.work[1], &[x; 64], found).is_some();
        assert!(holds(1) && !holds(2));
        assert_eq!(tree::work(POSITIONS, &[1; 64], p.work[1], found & !3), None);
    }

    /// Five points show nothing of a row only if its five further values are separate draws. So are the blind, the
    /// masks and the further values of the matrix.
    #[test]
    fn each_hiding_value_is_a_draw_of_its_own() {
        for (p, count) in [
            (NARROW.block, 22 + 49 * 5 + 5 * 59 + 44 * 21 + 17 * 56),
            (crate::form::TOSSED_BLOCK, 20 + 55 * 5 + 5 * 53 + 80 * 10 + 9 * 29),
            (
                WIDE.block,
                23 + 49 * 6
                    + 6 * 61
                    + 46 * WIDE.block.positions
                    + WIDE.block.tests * WIDE.block.test_length(),
            ),
        ] {
            let su = Setup::new(&p, Vec::new());
            let (values, mut c) = (vec![Fp::ONE; p.rows * p.width], coins(b"c", &[1; 32]));
            let polys = polynomials(&su, &values, &mut c);
            let mut seen = polys[0].clone();
            for r in 1..=p.rows {
                let at = |x: usize| eval(&polys[r], su.row.points[x]);
                assert!((0..p.width).all(|x| at(x) == Fp::ONE));
                seen.extend((p.width..p.layer()).map(at));
            }
            seen.extend(polys[p.rows + 1..].concat());
            let leaves = leaf_polys(&su, &polys, &mut c);
            for row in &leaves[..su.shape.nr] {
                seen.extend(su.shape.lvcs.points[su.shape.nc..].iter().map(|&x| eval(row, x)));
            }
            seen.extend(leaves[su.shape.nr..].concat());
            let apart =
                |v: &[Fp]| v.iter().map(|x| x.to_u64()).collect::<std::collections::HashSet<_>>().len();
            assert_eq!((seen.len(), apart(&seen)), (count, seen.len()));
            // Control: a repeated value is seen.
            seen[30] = seen[31];
            assert_eq!(apart(&seen), seen.len() - 1);
        }
    }

    #[test]
    fn the_fast_cap_is_that_of_the_commitment() {
        let small = Params {
            width: 15,
            rows: 55,
            layers: 4,
            log_leaves: 13,
            positions: 10,
            tests: 9,
            ..NARROW.block
        };
        let long = Params { positions: 40, ..WIDE.block };
        let sets = [NARROW.block, NARROW.key, NARROW.block, WIDE.block, WIDE.key, small, long];
        for (p, context) in sets.iter().zip([&[7u8; 70][..], &[8u8; 136][..], &[][..]].iter().cycle()) {
            let su = Setup::new(p, Vec::new());
            let values = sample_fps(&mut coins(b"values", &[1; 32]), p.rows * p.width);
            let (block, cap) = commit(&su, context, &values, &mut coins(context, &[2; 32]));
            let mut c = coins(context, &[2; 32]);
            let polys = polynomials(&su, &values, &mut c);
            let mut slow = pcs::commit(&su.shape, &polys, &mut c, &hashers(p, context));
            assert!(read_cap(p, &cap) == Some(slow.cap()));
            slow.set_test(&su.shape, &test_challenge(&su, context, &slow.root));
            assert_eq!(block, digest(p, context, &slow.root, &slow.test));
            let again = reopen(&su, context, &values, &mut coins(context, &[2; 32]), &cap).expect("a block");
            assert_eq!(block, digest(p, context, again.root(), again.test()));
            // Control: other coins give another cap.
            assert!(commit(&su, context, &values, &mut coins(context, &[3; 32])).1 != cap);
        }
    }
}

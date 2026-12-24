//! The argument: block commitments, leaves, and the proof of the relation.
//!
//! A block commits, before the toss, to one polynomial for each row of the witness and to the masking polynomials of
//! the IOP. The rows of an attempt's leaf and the rows chosen after the toss hold random masks there; the rows of the
//! key hold kappa and its digits. A proof sends the entries chosen after the toss less their mask, so that every row
//! of the witness is a committed polynomial plus a public one, and then runs the IOP against the block's commitment.

use crate::field::Fp;
use crate::hash::{Digest, Hasher, Transcript, absorb_elements, nodes_needed};
use crate::hash::{sample_fp, sample_fps, sample_index, sample_rows};
use crate::lppc::{AtPoint, Frame, System};
use crate::pack::{Reader, Writer};
use crate::params::{Params, columns, degrees};
use crate::pcs::{self, Batch, Hashers, Shape, View};
use crate::poly::dot;
use crate::relation::{self, LEAF, Layout, NK, Pre, Rows, Statement, Unfit};
use mldsa::keccak::{Stream, Xof};
use zeroize::Zeroizing;

/// Why a proof is refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// A length, a range or an encoding is wrong, in the proof or in the public input, or the parameters are neither set.
    Malformed,
    /// The block's root and degree test do not match its commitment.
    Block,
    /// The proof of work is missing.
    Grind,
    /// An opened position does not lead to the root.
    Opening,
    /// A relation of the IOP fails at a point.
    Relation,
}

/// Why a proof or a block could not be made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fail {
    /// The witness is outside a range of the relation.
    Unfit(Unfit),
    /// The opened leaf, the block's commitment or a link does not match the block's seed, the key and the shares.
    Leaf,
    /// The public input is malformed, a kept cap has the wrong length, or the parameters are neither set.
    Malformed,
}

/// What every call derives from the parameters.
pub struct Setup {
    /// The parameters.
    pub p: Params,
    /// The witness layout.
    pub layout: Layout,
    /// The IOP's sets and degrees.
    pub frame: Frame,
    /// The commitment's layout.
    pub shape: Shape,
}

impl Setup {
    /// Derives the layout and shape.
    pub fn new(p: &Params) -> Setup {
        let layout = Layout::new(p.s, p.kappa_digits);
        let frame = Frame::new(p.s, p.lp);
        let shape = Shape::new(&degrees(p), p.mu, p.beta, p.lp, p.queries, p.eta, p.log_n);
        debug_assert_eq!(columns(p), shape.nc);
        Setup { p: *p, layout, frame, shape }
    }

    /// The hashes of the block's tree: its leaves take the block's context, which names party, pool and block.
    pub fn hashers(&self, block_context: &[u8]) -> Hashers {
        Hashers {
            leaf: Hasher::with_context(b"glaze-proof/leaf", block_context, self.p.hash_bytes),
            node: Hasher::new(b"glaze-proof/node", self.p.hash_bytes),
            salt: self.p.salt_bytes,
        }
    }
}

/// Bytes of the stack that a call on secrets overwrites when it ends.
const WIPE: usize = 1 << 15;

/// The setup of a prover's call, for one of the two sets.
fn setup(p: &Params) -> Result<Setup, Fail> {
    if p.known() { Ok(Setup::new(p)) } else { Err(Fail::Malformed) }
}

/// The prover's state of a block.
struct BlockState {
    /// The mask of each row: random on the places of the leaf and of the entries chosen after the toss, and
    /// zero elsewhere (the rows of the key are zero here).
    mask: Rows,
    /// The committed polynomials: one per row, then the masks of Q1 and of Q2.
    polys: Rows,
    batch: Batch,
    digest: Digest,
}

/// The coins of a block: the hash names the block's context (pool, party and block), so that no two blocks share
/// an input, and reads its secret seed.
fn coins(label: &[u8], context: &[u8], seed: &[u8; 32]) -> Stream {
    let mut x = Xof::labelled(label);
    x.absorb_string(context);
    x.absorb_string(seed);
    x.finish()
}

/// The mask of a block, from its seed: the first draws of the block's coins. It is random on the places of the leaf
/// and of the entries chosen after the toss, and zero elsewhere.
fn mask(su: &Setup, coins: &mut Stream) -> Rows {
    let l = &su.layout;
    let mut m = Zeroizing::new(vec![vec![Fp::ZERO; su.p.s]; l.rows]);
    draw_at(&mut m, &l.leaf_places(), coins);
    draw_at(&mut m, &l.post_places(), coins);
    m
}

/// Draws an element for each place.
fn draw_at(m: &mut [Vec<Fp>], places: &[(usize, usize)], coins: &mut Stream) {
    for i in 0..places.len() {
        let (r, c) = places[i];
        m[r][c] = sample_fp(coins);
    }
}

fn block_digest(su: &Setup, context: &[u8], root: &Digest, test: &[Fp]) -> Digest {
    let h = Hasher::new(b"glaze-proof/block-commitment", su.p.hash_bytes);
    let mut x = h.start();
    x.absorb_string(context);
    x.absorb(&root[..su.p.hash_bytes]);
    absorb_elements(&mut x, test);
    h.end(x)
}

fn block_gamma(su: &Setup, context: &[u8], root: &Digest) -> Vec<Vec<Fp>> {
    let mut t = Transcript::new(b"glaze-proof/block");
    t.absorb(b"context", context);
    t.absorb(b"root", &root[..su.p.hash_bytes]);
    pcs::test_challenge(&su.shape, &mut t.stream(b"degree test"))
}

/// The nodes of a cap, wiped on drop.
type Cap = Zeroizing<Vec<Digest>>;

/// The block of a seed and a key part, from the cap of its tree if the caller kept one.
fn block_state(
    su: &Setup,
    context: &[u8],
    seed: &[u8; 32],
    kappa: &[i32; NK],
    cap: Option<Cap>,
) -> Result<BlockState, Fail> {
    let key = relation::key_rows(&su.layout, kappa).map_err(Fail::Unfit)?;
    block_of_rows(su, context, seed, &key, cap)
}

/// The digests of a cap, from its bytes, or None if the length is wrong.
fn read_cap(su: &Setup, bytes: &[u8]) -> Option<Cap> {
    let hb = su.p.hash_bytes;
    let n = 1usize << su.p.log_n.checked_sub(pcs::CAP)?;
    if bytes.len() != n * hb {
        return None;
    }
    let mut cap = Cap::new(vec![[0u8; 64]; n]);
    for i in 0..n {
        cap[i][..hb].copy_from_slice(&bytes[i * hb..(i + 1) * hb]);
    }
    Some(cap)
}

/// The same, from the rows of the key.
fn block_of_rows(
    su: &Setup,
    context: &[u8],
    seed: &[u8; 32],
    key: &[Vec<Fp>],
    cap: Option<Cap>,
) -> Result<BlockState, Fail> {
    let (l, fr, p) = (&su.layout, &su.frame, &su.p);
    let mut c = coins(b"glaze-proof/block-coins", context, seed);
    let mask = mask(su, &mut c);
    let mut polys = Zeroizing::new(Vec::with_capacity(su.shape.degs.len()));
    let key_first = l.key_rows().start;
    let key_end = l.key_rows().end;
    for r in 0..l.rows {
        let values = if key_first <= r && r < key_end { &key[r - key_first] } else { &mask[r] };
        polys.push(fr.row_poly(values, &Zeroizing::new(sample_fps(&mut c, p.lp))));
    }
    for _ in 0..p.rho {
        polys.push(sample_fps(&mut c, fr.d1 + 1));
    }
    let s_inv = Fp::new(p.s as u64).inverse();
    for _ in 0..p.rho {
        let mut m = sample_fps(&mut c, fr.dgl + 1);
        let mut sum = Fp::ZERO;
        for h in 0..p.s {
            sum += crate::poly::eval(&m, fr.omega.points[h]);
        }
        m[0] -= sum * s_inv;
        polys.push(m);
    }
    let mut batch = match cap {
        None => pcs::commit(&su.shape, &polys, &mut c, &su.hashers(context)),
        Some(mut cap) => {
            let nodes = core::mem::take(&mut *cap);
            pcs::commit_from_cap(&su.shape, &polys, &mut c, &su.hashers(context), nodes)
                .ok_or(Fail::Malformed)?
        }
    };
    let gamma = Zeroizing::new(block_gamma(su, context, &batch.root));
    batch.set_test(&su.shape, &gamma);
    let digest = block_digest(su, context, &batch.root, &batch.test);
    Ok(BlockState { mask, polys, batch, digest })
}

/// The commitment to a block, which goes under the pool's root. The context names the party, the pool and the
/// block; the seed is the block's secret; kappa is the party's key part for the pool.
pub fn block_commit(p: &Params, context: &[u8], seed: &[u8; 32], kappa: &[i32; NK]) -> Result<Digest, Fail> {
    ct::wiped!(WIPE, { Ok(block_state(&setup(p)?, context, seed, kappa, None)?.digest) })
}

/// The commitment to a block, and the cap of its tree: the 2^(log_n - 5) nodes 5 levels above the leaves, which a
/// party may keep so that prove_with_cap does not evaluate the block's polynomials on the whole coset again. The
/// caller wipes the cap.
pub fn block_commit_with_cap(
    p: &Params,
    context: &[u8],
    seed: &[u8; 32],
    kappa: &[i32; NK],
) -> Result<(Digest, Vec<u8>), Fail> {
    ct::wiped!(WIPE, {
        let b = block_state(&setup(p)?, context, seed, kappa, None)?;
        let nodes = Zeroizing::new(b.batch.cap());
        let mut cap = Vec::with_capacity(nodes.len() * p.hash_bytes);
        for d in nodes.iter() {
            cap.extend_from_slice(&d[..p.hash_bytes]);
        }
        Ok((b.digest, cap))
    })
}

/// The values of an attempt's leaf: the digits of its direction, its indices and its shares, less the block's mask.
/// Fails if an entry of the direction needs more than four digits.
pub fn leaf(p: &Params, context: &[u8], block_seed: &[u8; 32], pre: &Pre) -> Result<Vec<Fp>, Fail> {
    ct::wiped!(WIPE, { leaf_at(&setup(p)?, context, block_seed, pre) })
}

fn leaf_at(su: &Setup, context: &[u8], block_seed: &[u8; 32], pre: &Pre) -> Result<Vec<Fp>, Fail> {
    let mut c = coins(b"glaze-proof/block-coins", context, block_seed);
    let m = mask(su, &mut c);
    let e = pre.entries().map_err(Fail::Unfit)?;
    let places = su.layout.leaf_places();
    let mut values = Vec::with_capacity(places.len());
    for i in 0..places.len() {
        let (r, col) = places[i];
        values.push(e[i] - m[r][col]);
    }
    Ok(values)
}

/// The digest of an attempt's leaf: the block's context (party, pool and block), the attempt's position in the
/// block, its values and its salt of at least lambda bits. It reads the length of a digest from p, with no test.
pub fn leaf_digest(p: &Params, block_context: &[u8], attempt: u64, values: &[Fp], salt: &[u8]) -> Digest {
    ct::wiped!(WIPE, {
        let h = Hasher::new(b"glaze-proof/attempt-leaf", p.hash_bytes);
        let mut x = h.start();
        x.absorb_string(block_context);
        x.absorb_number(attempt);
        x.absorb_number(values.len() as u64);
        absorb_elements(&mut x, values);
        x.absorb_string(salt);
        h.end(x)
    })
}

/// Whether each coefficient is -1, 0 or 1.
fn ternary(c: &[i8; 256]) -> bool {
    let mut ok = true;
    for i in 0..256 {
        ok &= -1 <= c[i] && c[i] <= 1;
    }
    ok
}

/// Checks the public input's lengths and ranges.
fn well_formed(st: &Statement) -> bool {
    st.opened.len() == LEAF
        && st.rotation.len() == relation::NA * relation::NA
        && st.shifts[0] < 32
        && st.shifts[1] < 32
        && ternary(st.challenge)
        && st.b_scaled < (1 << 16)
        && st.multiplier < (1 << 20)
}

fn challenge_bytes(c: &[i8; 256]) -> [u8; 256] {
    let mut out = [0u8; 256];
    for i in 0..256 {
        out[i] = c[i] as u8;
    }
    out
}

fn rotation_bytes(rotation: &[i16]) -> Vec<u8> {
    let mut out = Vec::with_capacity(2 * rotation.len());
    for i in 0..rotation.len() {
        out.extend_from_slice(&(rotation[i] as u16).to_le_bytes());
    }
    out
}

fn put_ends(out: &mut Vec<u8>, ends: &[u32; 63]) {
    for i in 0..63 {
        out.extend_from_slice(&ends[i].to_le_bytes());
    }
}

fn absorb_statement(t: &mut Transcript, p: &Params, st: &Statement) {
    t.absorb_number(b"lambda", p.lambda as u64);
    t.absorb(b"party", st.party);
    t.absorb(b"content", st.content);
    t.absorb_number(b"attempt", st.attempt);
    t.absorb(b"challenge", &challenge_bytes(st.challenge));
    t.absorb(b"rotation", &rotation_bytes(st.rotation));
    t.absorb(b"shifts", &st.shifts);
    let mut e = Vec::with_capacity(8 * 63);
    put_ends(&mut e, st.low);
    put_ends(&mut e, st.high);
    t.absorb(b"shells", &e);
    t.absorb_fps(b"link challenge", &st.link_challenge);
    t.absorb_fps(b"sent", &[st.sent]);
    t.absorb_fps(b"links", &st.links);
    t.absorb_number(b"b", st.b_scaled);
    t.absorb_fps(b"half b2", &[st.half_b2]);
    t.absorb_number(b"multiplier", st.multiplier);
    t.absorb(b"block context", st.block_context);
    t.absorb(b"block", &st.block[..p.hash_bytes]);
    t.absorb_fps(b"opened", st.opened);
}

/// The transcript up to the random combination: the statement, the block's root and degree test, and the later entries.
fn opening(p: &Params, st: &Statement, root: &Digest, test: &[Fp], post: &[Fp]) -> Transcript {
    let mut t = Transcript::new(b"glaze-proof/transcript");
    absorb_statement(&mut t, p, st);
    t.absorb(b"root", &root[..p.hash_bytes]);
    t.absorb_fps(b"test", test);
    t.absorb_fps(b"post", post);
    t
}

fn absorb_q(t: &mut Transcript, q: &[Vec<Fp>]) {
    for k in 0..q.len() {
        t.absorb_fps(b"q", &q[k]);
    }
}

/// lp distinct points at or above 2^20.
fn draw_points(s: &mut Stream, lp: usize) -> Vec<Fp> {
    let mut v: Vec<Fp> = Vec::with_capacity(lp);
    while v.len() < lp {
        let x = sample_fp(s);
        if x.to_u64() >= 1 << 20 && !v.contains(&x) {
            v.push(x);
        }
    }
    v
}

/// q distinct positions below 2^log_n, sorted.
fn draw_positions(s: &mut Stream, q: usize, log_n: u32) -> Vec<usize> {
    let mut v: Vec<usize> = Vec::with_capacity(q);
    while v.len() < q {
        let x = sample_index(s, 1 << log_n);
        if !v.contains(&x) {
            v.push(x);
        }
    }
    let mut sorted = Vec::with_capacity(q);
    for x in 0..1usize << log_n {
        if v.contains(&x) {
            sorted.push(x);
        }
    }
    sorted
}

/// True if the nonce's proof of work has its low bits zero.
fn grind_ok(t: &Transcript, nonce: u64, bits: u32) -> bool {
    let mut t = t.clone();
    t.absorb_number(b"nonce", nonce);
    let mut b = [0u8; 8];
    t.stream(b"grind").squeeze(&mut b);
    bits == 0 || u64::from_le_bytes(b) & ((1u64 << bits) - 1) == 0
}

/// Everything a proof sends, in order.
struct Message {
    root: Digest,
    test: Vec<Fp>,
    post: Vec<Fp>,
    q1: Vec<Vec<Fp>>,
    q2: Vec<Vec<Fp>>,
    v: Vec<Fp>,
    vbar: Vec<Fp>,
    nonce: u64,
    cols: Vec<Fp>,
    salts: Vec<u8>,
    nodes: Vec<Digest>,
}

fn encode(su: &Setup, m: &Message) -> Vec<u8> {
    let hb = su.p.hash_bytes;
    let mut w = Writer::new();
    w.bytes(&m.root[..hb]);
    w.fps(&m.test);
    w.fps(&m.post);
    w.rows(&m.q1);
    w.rows(&m.q2);
    w.fps(&m.v);
    w.fps(&m.vbar);
    w.bits(m.nonce, 64);
    w.fps(&m.cols);
    w.bytes(&m.salts);
    w.bits(m.nodes.len() as u64, 16);
    for n in 0..m.nodes.len() {
        w.bytes(&m.nodes[n][..hb]);
    }
    w.finish()
}

fn decode(su: &Setup, bytes: &[u8]) -> Option<Message> {
    let (p, fr, sh) = (&su.p, &su.frame, &su.shape);
    let hb = p.hash_bytes;
    let mut r = Reader::new(bytes);
    let root = r.digest(hb);
    let test = r.fps(sh.test_len());
    let post = r.fps(su.layout.post_places().len());
    let q1 = r.rows(p.rho, fr.d1 + 1);
    let q2 = r.rows(p.rho, fr.dgl);
    let v = r.fps(p.lp * sh.nu);
    let vbar = r.fps(p.lp * sh.beta * p.queries);
    let nonce = r.bits(64);
    let cols = r.fps(p.queries * sh.column_len());
    let salts = r.bytes(p.queries * p.salt_bytes);
    let n = r.bits(16) as usize;
    if n > p.queries * p.log_n as usize {
        return None;
    }
    let nodes = r.digests(n, hb);
    if !r.end() {
        return None;
    }
    Some(Message { root, test, post, q1, q2, v, vbar, nonce, cols, salts, nodes })
}

/// For each row, the public polynomial that the witness adds to the committed one: the opened leaf on the leaf's
/// rows, the sent entries on the rows chosen after the toss, and zero on the key's rows. Given as rows of entries.
fn offsets(su: &Setup, opened: &[Fp], post: &[Fp]) -> Vec<Vec<Fp>> {
    let (l, s) = (&su.layout, su.p.s);
    let mut d = vec![vec![Fp::ZERO; s]; l.rows];
    place(&mut d, &l.leaf_places(), opened);
    place(&mut d, &l.post_places(), post);
    d
}

/// Writes each value at its place.
fn place(d: &mut [Vec<Fp>], places: &[(usize, usize)], values: &[Fp]) {
    for i in 0..places.len() {
        let at = places[i];
        d[at.0][at.1] = values[i];
    }
}

/// Proves the relation for an attempt: the block's seed gives the masks, pre holds the entries fixed before the toss,
/// and radius the radius on the scale 2^10. The seed gives the proof's randomness (only the proof of work here).
pub fn prove(
    p: &Params,
    st: &Statement,
    pre: &Pre,
    radius: u32,
    block_seed: &[u8; 32],
    seed: &[u8; 32],
) -> Result<Vec<u8>, Fail> {
    proving(p, st, pre, &Zeroizing::new(radius), block_seed, seed, None)
}

/// As prove, with the cap that block_commit_with_cap gave for this block. A cap that does not lead to the block's
/// commitment gives Fail::Leaf, and one of the wrong length gives Fail::Malformed.
pub fn prove_with_cap(
    p: &Params,
    st: &Statement,
    pre: &Pre,
    radius: u32,
    block_seed: &[u8; 32],
    seed: &[u8; 32],
    cap: &[u8],
) -> Result<Vec<u8>, Fail> {
    proving(p, st, pre, &Zeroizing::new(radius), block_seed, seed, Some(cap))
}

/// The radius comes by reference, from a place that the caller wipes, so an optimized build keeps no copy in a frame.
fn proving(
    p: &Params,
    st: &Statement,
    pre: &Pre,
    radius: &u32,
    block_seed: &[u8; 32],
    seed: &[u8; 32],
    cap: Option<&[u8]>,
) -> Result<Vec<u8>, Fail> {
    ct::wiped!(WIPE, { prove_honest(&setup(p)?, st, pre, *radius, block_seed, seed, cap) })
}

fn prove_honest(
    su: &Setup,
    st: &Statement,
    pre: &Pre,
    radius: u32,
    block_seed: &[u8; 32],
    seed: &[u8; 32],
    cap: Option<&[u8]>,
) -> Result<Vec<u8>, Fail> {
    if !well_formed(st) {
        return Err(Fail::Malformed);
    }
    let cap = match cap {
        Some(b) => Some(read_cap(su, b).ok_or(Fail::Malformed)?),
        None => None,
    };
    let block = block_state(su, st.block_context, block_seed, &pre.kappa, cap)?;
    let entries = pre.entries().map_err(Fail::Unfit)?;
    // The three tests read every entry, and only their common verdict is opened.
    let differs = leaf_differs(&su.layout.leaf_places(), st.opened, &entries, &block.mask)
        | block_differs(st.block, &block.digest, su.p.hash_bytes)
        | links_differ(&st.links, &st.link_challenge, pre);
    if ct::open(differs != 0) {
        return Err(Fail::Leaf);
    }
    let w = relation::witness(&su.layout, st, pre, radius).map_err(Fail::Unfit)?;
    let sys = relation::system(&su.layout, st);
    Ok(argue(su, st, &sys, &w, &block, &block, seed))
}

/// Zero just if the opened leaf holds the entries less the mask.
fn leaf_differs(places: &[(usize, usize)], opened: &[Fp], entries: &[Fp], mask: &[Vec<Fp>]) -> u64 {
    let mut differs = 0;
    for i in 0..places.len() {
        let (r, c) = places[i];
        differs |= (opened[i] - entries[i] + mask[r][c]).to_u64();
    }
    differs
}

/// Zero just if the digests agree in their first n bytes.
fn block_differs(block: &Digest, digest: &Digest, n: usize) -> u64 {
    let mut differs = 0;
    for i in 0..n {
        differs |= (block[i] ^ digest[i]) as u64;
    }
    differs
}

/// Zero just if the links are those of the shares.
fn links_differ(links: &[Fp; 4], challenge: &[Fp; 4], pre: &Pre) -> u64 {
    let mut differs = 0;
    for j in 0..4 {
        differs |= (links[j] - pre.mu[j] - challenge[j] * pre.e).to_u64();
    }
    differs
}

/// The polynomial of each row of the witness: the committed one plus the public one with the entries offs.
fn witness_polys(fr: &Frame, committed: &[Vec<Fp>], offs: &[Vec<Fp>]) -> Rows {
    let mut polys = Zeroizing::new(Vec::with_capacity(offs.len()));
    for r in 0..offs.len() {
        polys.push(added(&committed[r], &fr.row_poly_public(&offs[r]), fr.dw + 1));
    }
    polys
}

/// The first nonce from this one on that does the work.
fn grind(t: &Transcript, mut nonce: u64, bits: u32) -> u64 {
    while !grind_ok(t, nonce, bits) {
        nonce = nonce.wrapping_add(1);
    }
    nonce
}

/// The entries of w at these places, less the mask.
fn masked(w: &[Vec<Fp>], mask: &[Vec<Fp>], places: &[(usize, usize)]) -> Vec<Fp> {
    let mut out = Vec::with_capacity(places.len());
    for i in 0..places.len() {
        let (r, c) = places[i];
        out.push(w[r][c] - mask[r][c]);
    }
    out
}

/// The sums of the first n entries of a and b.
fn added(a: &[Fp], b: &[Fp], n: usize) -> Vec<Fp> {
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        out.push(a[i] + b[i]);
    }
    out
}

/// Opens rows that a proof sends.
fn open_rows(rows: &[Vec<Fp>]) {
    for i in 0..rows.len() {
        ct::open_slice(&rows[i]);
    }
}

/// The proof for a witness, with the tree and the degree test of block, and the mask and polynomials of own. An
/// honest prover passes one block as both.
fn argue(
    su: &Setup,
    st: &Statement,
    sys: &System,
    w: &[Vec<Fp>],
    block: &BlockState,
    own: &BlockState,
    seed: &[u8; 32],
) -> Vec<u8> {
    let (p, fr, lay) = (&su.p, &su.frame, &su.layout);
    let post = masked(w, &own.mask, &lay.post_places());
    // Each value that the transcript takes from here on is sent, and so opened.
    ct::open_slice(&post);
    ct::open_slice(&block.batch.root);
    ct::open_slice(&block.batch.test);
    let offs = offsets(su, st.opened, &post);
    let polys = witness_polys(fr, &own.polys, &offs);
    let m1 = &own.polys[lay.rows..lay.rows + p.rho];
    let m2 = &own.polys[lay.rows + p.rho..];
    let mut t = opening(p, st, &block.batch.root, &block.batch.test, &post);
    let gamma = sample_rows(&mut t.stream(b"combination"), p.rho, sys.challenges());
    let (q1, q2) = crate::lppc::prove(sys, fr, &polys, m1, m2, &gamma);
    open_rows(&q1);
    open_rows(&q2);
    absorb_q(&mut t, &q1);
    absorb_q(&mut t, &q2);
    let points = draw_points(&mut t.stream(b"points"), p.lp);
    let (v, vbar) = own.batch.evals(&su.shape, &points);
    ct::open_slice(&v);
    ct::open_slice(&vbar);
    t.absorb_fps(b"evaluations", &v);
    t.absorb_fps(b"masked evaluations", &vbar);
    // The proof of work starts at a value drawn from the seed under its own label, with the block's context and the
    // attempt, so that neither the nonce nor the count of tries, both opened, shows the bytes of a seed that nobody can guess.
    let mut start = Xof::labelled(b"glaze-proof/nonce");
    start.absorb_string(st.block_context);
    start.absorb_string(&st.attempt.to_le_bytes());
    start.absorb_string(seed);
    let mut drawn = [0u8; 8];
    start.finish().squeeze(&mut drawn);
    let nonce = grind(&t, ct::open(u64::from_le_bytes(drawn) >> 1), p.grind);
    t.absorb_number(b"nonce", nonce);
    let positions = draw_positions(&mut t.stream(b"positions"), p.queries, p.log_n);
    let (cols, salts, nodes) = block.batch.open(&su.shape, &positions, &su.hashers(st.block_context));
    let m = Message {
        root: block.batch.root,
        test: block.batch.test.clone(),
        post,
        q1,
        q2,
        v,
        vbar,
        nonce,
        cols,
        salts,
        nodes,
    };
    encode(su, &m)
}

/// What the IOP reads at the point e, from the values there of the committed polynomials: each row of the witness is
/// its committed polynomial plus the public one with the entries offs.
fn at_point(su: &Setup, offs: &[Vec<Fp>], e: Fp, vals: &[Fp]) -> AtPoint {
    let (n, rho) = (su.layout.rows, su.p.rho);
    let wts = su.frame.rows.weights(e);
    let mut rows = Vec::with_capacity(n);
    for r in 0..n {
        rows.push(vals[r] + dot(&offs[r], &wts, su.p.s));
    }
    AtPoint { e, rows, m1: vals[n..n + rho].to_vec(), m2: vals[n + rho..].to_vec() }
}

/// The same at each point, from the values of all polynomials, point by point.
fn at_points(su: &Setup, offs: &[Vec<Fp>], points: &[Fp], at: &[Fp]) -> Vec<AtPoint> {
    let npolys = su.shape.degs.len();
    let mut out = Vec::with_capacity(points.len());
    for i in 0..points.len() {
        out.push(at_point(su, offs, points[i], &at[i * npolys..(i + 1) * npolys]));
    }
    out
}

/// The checks that follow the last challenge: the opening of the block's commitment, then the IOP.
#[allow(clippy::too_many_arguments)]
fn last_checks(
    su: &Setup,
    st: &Statement,
    sys: &System,
    m: &Message,
    gamma_test: &[Vec<Fp>],
    gamma: &[Vec<Fp>],
    points: &[Fp],
    positions: &[usize],
) -> Result<(), Refusal> {
    if m.nodes.len() != nodes_needed(positions, su.p.log_n) {
        return Err(Refusal::Opening);
    }
    let view = View {
        root: &m.root,
        test: &m.test,
        v: &m.v,
        vbar: &m.vbar,
        cols: &m.cols,
        salts: &m.salts,
        nodes: &m.nodes,
    };
    let at = pcs::check(&su.shape, &view, gamma_test, points, positions, &su.hashers(st.block_context))
        .ok_or(Refusal::Opening)?;
    let at = at_points(su, &offsets(su, st.opened, &m.post), points, &at);
    if !crate::lppc::check(sys, &su.frame, gamma, &m.q1, &m.q2, &at) {
        return Err(Refusal::Relation);
    }
    Ok(())
}

/// Checks a proof against its public input.
pub fn verify(p: &Params, st: &Statement, proof: &[u8]) -> Result<(), Refusal> {
    if !p.known() {
        return Err(Refusal::Malformed);
    }
    verify_at(p, st, proof)
}

fn verify_at(p: &Params, st: &Statement, proof: &[u8]) -> Result<(), Refusal> {
    if !well_formed(st) {
        return Err(Refusal::Malformed);
    }
    let su = Setup::new(p);
    let m = decode(&su, proof).ok_or(Refusal::Malformed)?;
    let digest = block_digest(&su, st.block_context, &m.root, &m.test);
    if digest[..p.hash_bytes] != st.block[..p.hash_bytes] {
        return Err(Refusal::Block);
    }
    let gamma_test = block_gamma(&su, st.block_context, &m.root);
    let sys = relation::system(&su.layout, st);
    let mut t = opening(p, st, &m.root, &m.test, &m.post);
    let gamma = sample_rows(&mut t.stream(b"combination"), p.rho, sys.challenges());
    absorb_q(&mut t, &m.q1);
    absorb_q(&mut t, &m.q2);
    let points = draw_points(&mut t.stream(b"points"), p.lp);
    t.absorb_fps(b"evaluations", &m.v);
    t.absorb_fps(b"masked evaluations", &m.vbar);
    if !grind_ok(&t, m.nonce, p.grind) {
        return Err(Refusal::Grind);
    }
    t.absorb_number(b"nonce", m.nonce);
    let positions = draw_positions(&mut t.stream(b"positions"), p.queries, p.log_n);
    last_checks(&su, st, &sys, &m, &gamma_test, &gamma, &points, &positions)
}

#[cfg(feature = "lab")]
pub use lab::{Cheat, Tamper, block_commit_hooked, block_commit_spliced, prove_cheating};

/// The honest calls at any parameters, for tests. They wipe no stack.
#[cfg(feature = "lab")]
pub mod any {
    use super::*;

    /// As [super::block_commit].
    pub fn block_commit(
        p: &Params,
        context: &[u8],
        seed: &[u8; 32],
        kappa: &[i32; NK],
    ) -> Result<Digest, Fail> {
        Ok(block_state(&Setup::new(p), context, seed, kappa, None)?.digest)
    }

    /// As [super::leaf].
    pub fn leaf(p: &Params, context: &[u8], block_seed: &[u8; 32], pre: &Pre) -> Result<Vec<Fp>, Fail> {
        leaf_at(&Setup::new(p), context, block_seed, pre)
    }

    /// As [super::prove].
    pub fn prove(
        p: &Params,
        st: &Statement,
        pre: &Pre,
        radius: u32,
        block_seed: &[u8; 32],
        seed: &[u8; 32],
    ) -> Result<Vec<u8>, Fail> {
        prove_honest(&Setup::new(p), st, pre, radius, block_seed, seed, None)
    }

    /// As [super::verify].
    pub fn verify(p: &Params, st: &Statement, proof: &[u8]) -> Result<(), Refusal> {
        verify_at(p, st, proof)
    }
}

/// Cheating provers for tests. The feature adds this module and changes no step of an honest call.
#[cfg(feature = "lab")]
mod lab {
    use super::*;

    /// A change to the witness matrix.
    pub type Tamper = fn(&Layout, &mut Vec<Vec<Fp>>);

    /// Hooks for cheating provers: each changes one step of an honest proof.
    #[derive(Clone, Default)]
    pub struct Cheat {
        /// Changes the witness after it is made.
        pub witness: Option<Tamper>,
        /// A second mask seed: the block's tree takes its leaves at odd positions from a block made with it, and
        /// the proof uses the second block's polynomials.
        pub second_mask: Option<[u8; 32]>,
        /// The sent score from which the witness is made, in place of the statement's.
        pub sent_for_witness: Option<Fp>,
        /// Changes the key's rows before the block is committed.
        pub key: Option<Tamper>,
    }

    /// A block whose key rows a hook changed.
    fn hooked(
        su: &Setup,
        context: &[u8],
        seed: &[u8; 32],
        kappa: &[i32; NK],
        hook: Tamper,
    ) -> Result<BlockState, Fail> {
        let l = &su.layout;
        let key = relation::key_rows(l, kappa).map_err(Fail::Unfit)?;
        let mut full = vec![vec![Fp::ZERO; l.s]; l.rows];
        full[l.key_rows()].clone_from_slice(&key);
        hook(l, &mut full);
        block_of_rows(su, context, seed, &full[l.key_rows()], None)
    }

    /// A block whose tree takes the first seed's leaves at even positions and the second's at odd positions, with
    /// the degree test answered for the first.
    fn spliced(
        su: &Setup,
        context: &[u8],
        seed: &[u8; 32],
        second: &[u8; 32],
        kappa: &[i32; NK],
    ) -> Result<BlockState, Fail> {
        let first = block_state(su, context, seed, kappa, None)?;
        let other = block_state(su, context, second, kappa, None)?;
        let mut batch = first.batch;
        batch.splice_odd(&su.shape, &other.batch, &su.hashers(context));
        let gamma = block_gamma(su, context, &batch.root);
        batch.set_test(&su.shape, &gamma);
        let digest = block_digest(su, context, &batch.root, &batch.test);
        Ok(BlockState { mask: first.mask, polys: first.polys, batch, digest })
    }

    /// The commitment of a spliced block.
    pub fn block_commit_spliced(
        p: &Params,
        context: &[u8],
        seed: &[u8; 32],
        second: &[u8; 32],
        kappa: &[i32; NK],
    ) -> Result<Digest, Fail> {
        Ok(spliced(&Setup::new(p), context, seed, second, kappa)?.digest)
    }

    /// The commitment of a block whose key rows a hook changed.
    pub fn block_commit_hooked(
        p: &Params,
        context: &[u8],
        seed: &[u8; 32],
        kappa: &[i32; NK],
        hook: Tamper,
    ) -> Result<Digest, Fail> {
        Ok(hooked(&Setup::new(p), context, seed, kappa, hook)?.digest)
    }

    /// As prove, with a cheat. The prover may send a leaf of its own.
    pub fn prove_cheating(
        p: &Params,
        st: &Statement,
        pre: &Pre,
        radius: u32,
        block_seed: &[u8; 32],
        seed: &[u8; 32],
        cheat: &Cheat,
    ) -> Result<Vec<u8>, Fail> {
        if !well_formed(st) {
            return Err(Fail::Malformed);
        }
        let su = Setup::new(p);
        let (context, kappa) = (st.block_context, &pre.kappa);
        let (block, second) = match (cheat.second_mask, cheat.key) {
            (Some(s2), _) => (
                spliced(&su, context, block_seed, &s2, kappa)?,
                Some(block_state(&su, context, &s2, kappa, None)?),
            ),
            (None, Some(hook)) => (hooked(&su, context, block_seed, kappa, hook)?, None),
            (None, None) => (block_state(&su, context, block_seed, kappa, None)?, None),
        };
        if st.block[..p.hash_bytes] != block.digest[..p.hash_bytes] {
            return Err(Fail::Leaf);
        }
        let from = Statement { sent: cheat.sent_for_witness.unwrap_or(st.sent), ..*st };
        let mut w = relation::witness(&su.layout, &from, pre, radius).map_err(Fail::Unfit)?;
        if let Some(f) = cheat.witness {
            f(&su.layout, &mut w);
        }
        let sys = relation::system(&su.layout, st);
        Ok(argue(&su, st, &sys, &w, &block, second.as_ref().unwrap_or(&block), seed))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn points_avoid_the_small_numbers() {
        // About one draw in 2^24 lies below 2^20, and a search found such a first draw under the second number.
        for (number, skipped) in [(0, 0), (194_674, 1)] {
            let mut t = Transcript::new(b"glaze-proof/test");
            t.absorb_number(b"number", number);
            let draws = sample_fps(&mut t.stream(b"points"), 2);
            assert_eq!(draws[0].to_u64() < 1 << 20, skipped == 1);
            assert_eq!(draw_points(&mut t.stream(b"points"), 1), [draws[skipped]]);
        }
    }

    #[test]
    fn points_are_distinct() {
        // A search found a stream whose draw 2583 repeats draw 2064. The twin stops one draw before the repeat.
        let mut t = Transcript::new(b"glaze-proof/test");
        t.absorb_number(b"number", 710_484);
        let mut draws = sample_fps(&mut t.stream(b"points"), 2585);
        assert_eq!(draw_points(&mut t.stream(b"points"), 2583), draws[..2583]);
        assert_eq!(draws.remove(2583), draws[2064]);
        assert_eq!(draw_points(&mut t.stream(b"points"), 2584), draws);
    }
}

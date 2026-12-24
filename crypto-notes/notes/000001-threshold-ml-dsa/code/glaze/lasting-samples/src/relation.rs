//! The proof of a score on samples: the relation of degree 4, the signed test of shortness and the check of
//! polynomials toward each verifier.
use crate::draws::Draws;
use crate::field::K;
use crate::inner::{Label, Part, Use, Vectors, inner};
use crate::pairs::{Digest, draw_p};
use crate::params::{ERROR, HASHED};
use crate::samples::{self, Counters, On, Sent, Toward};
use crate::short::{self, TRIALS};
use crate::wide::Modulus;
use glaze::draw::Draw;
use glaze::normal::Rounder;
use glaze_joined::wire::digest;
use glaze_proof::Fp as Gp;
use mldsa::keccak::{Stream, Xof};
use moulin_core::field::Fp;
use moulin_core::secret::Secret;
use moulin_mpc::ring::I192;
use moulin_mpc::wire::{Vector, fits, read_into};
use signed::TEST;
use values::{DIM, ROWS, TESTED, Witness, at, count, residue};
use weigh::{Maps, Weights};
use zeroize::{Zeroize, Zeroizing};

#[cfg(feature = "lab")]
pub mod lab;
#[cfg(feature = "lab")]
pub mod signed;
#[cfg(not(feature = "lab"))]
mod signed;
#[cfg(feature = "lab")]
pub mod values;
#[cfg(not(feature = "lab"))]
mod values;
#[cfg(feature = "lab")]
pub mod weigh;
#[cfg(not(feature = "lab"))]
mod weigh;

/// Masks toward a verifier: 15 for the check, and then five for the column test.
const MASKS: usize = 20;
/// The place of the first slice of masks, after the limbs of a row with 16 for its slack.
const SLICES: usize = at::LIMBS + 85;
/// Bytes of a leaf and of a salt.
const SHORT: usize = 48;
const SALT: usize = 32;
/// Bytes of z.
const Z_BYTES: usize = (ROWS * TEST.z_bits as usize).div_ceil(8);
/// Bytes of a handed part before its counters: the samples of the masks, and as many residues of 44 bits.
const FRONT: usize = (MASKS * <Fp as Modulus>::BITS as usize).div_ceil(8) + (MASKS * 44).div_ceil(8);
/// Bytes of the stack that a call on secrets overwrites when it ends.
const WIPE: usize = 1 << 16;

/// The name of a block: sid, party and block.
pub type Context = [u8; 70];
/// A digest of 48 bytes, in the first bytes of 64.
pub type Short = [u8; 64];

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
    /// tau.
    pub tau: i64,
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

/// What a leaf holds beside kappa, which it takes from the block. It is wiped when it is dropped.
pub struct Pre {
    /// The rounded direction.
    pub a: [i32; 257],
    /// The two indices.
    pub j: [u8; 2],
    /// The padded share of u_k.
    pub e: Gp,
    /// The padded shares of mu_b.
    pub mu: [Gp; 4],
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
    /// The toss seed, which gives the coins of the split.
    pub toss: Digest,
    /// The two shifts.
    pub shifts: [u8; 2],
    /// lambda'_k.
    pub lambda: [Gp; 4],
    /// The sent score.
    pub score: Gp,
    /// The share of the link.
    pub link: [Gp; 4],
}

/// Why no proof is made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fail {
    /// The witness misses a range or an equation.
    Witness,
    /// The trials ran out.
    Tries,
    /// An input has another length, or a public number lies outside its range.
    Form,
}

/// What names the places of a block: sid of the set-up and of the run, prover, block, and the rank of own secrets.
#[derive(Clone)]
pub struct Places {
    /// The sid of the set-up.
    pub setup: Digest,
    /// The sid of the run.
    pub run: Digest,
    /// The prover.
    pub prover: usize,
    /// The block.
    pub block: usize,
    /// The rank.
    pub rank: usize,
}

impl Places {
    /// The vectors for the places of the block below end.
    fn vectors(&self, end: usize) -> Vectors {
        let using = Use::Block(self.block);
        Vectors::new(
            &Label { setup: self.setup, prover: self.prover, run: self.run, using },
            self.rank,
            0,
            end,
        )
    }
}

/// Whether the numbers of a row are taken.
pub fn takes(n: &Numbers) -> bool {
    let scaled = 0 < n.m0 && n.m0 < 1 << 7 && 0 <= n.m1 && n.m1 < 1 << 11;
    let keyed = 0 < n.b && n.b <= 45_200 && (n.tau == 49 || n.tau == 60);
    scaled
        && keyed
        && -(1 << 40) < n.constant
        && n.constant < 1 << 40
        && 1 << 28 <= n.slack
        && n.slack < 1 << 32
}

/// Both parts of the rotation, on a coin of four bits for each entry.
fn split(st: &Statement) -> [Vec<i16>; 2] {
    let mut coins = vec![0u8; (DIM * DIM).div_ceil(2)];
    Draw::new("glaze-samples/split", &[&st.toss, &st.context[64..]]).fill(&mut coins);
    let mut out = [Vec::with_capacity(DIM * DIM), Vec::with_capacity(DIM * DIM)];
    for x in 0..DIM * DIM {
        let high = (st.rotation[x] as i32 + (coins[x / 2] >> (4 * (x % 2)) & 15) as i32) >> 4;
        out[0].push(high as i16);
        out[1].push((st.rotation[x] as i32 - 16 * high) as i16);
    }
    out
}

/// The draws under a label of their own, from a seed and the name of a block.
fn draws(label: &str, context: &Context, seed: &[u8], run: &Digest) -> Draws {
    Draws::new(&Zeroizing::new(digest(label, &[context, seed])), run)
}

fn packed(samples: &[I192]) -> Zeroizing<Vec<u8>> {
    let mut out = Zeroizing::new(Vec::with_capacity(samples::bytes::<Fp>(samples.len())));
    samples::pack::<Fp>(samples, &mut out);
    out
}

fn leaf_digest(context: &Context, attempt: u64, salt: &[u8], samples: &[u8]) -> Short {
    let (mut x, mut out) = (Xof::labelled(b"glaze-samples/leaf"), [0u8; 64]);
    x.absorb_string(context);
    x.absorb_string(&attempt.to_le_bytes());
    x.absorb_string(salt);
    x.absorb_string(samples);
    x.finish().squeeze(&mut out[..SHORT]);
    out
}

/// The samples and the salt of the leaf of an attempt, on [os] at its places.
fn leaf(d: &Draws, own: &[I192], values: &[Fp], attempt: u64) -> (Sent, Zeroizing<[u8; SALT]>) {
    let mut salt = Zeroizing::new([0u8; SALT]);
    d.bytes("salt", attempt as usize, &mut salt[..]);
    (samples::commit(own, values, &d.chain("leaf", attempt as usize, ERROR, at::Y)), salt)
}

/// The digests of the leaves of a block, whose first attempt has this number in the pool.
pub fn leaves(places: &Places, own: &[i32], block: &Block, first: u64, pre: &[Pre]) -> Vec<Short> {
    ct::wiped!(WIPE, {
        let public = places.vectors(at::Y);
        let held = inner(&public, &[public.all()], own);
        let d = draws("glaze-samples/block-draws", &block.context, &block.seed, &places.run);
        let (mut out, mut values) = (Vec::with_capacity(pre.len()), Secret::new(vec![Fp::ZERO; at::Y]));
        for k in 0..pre.len() {
            values::leaf(&block.kappa, &pre[k], &mut values);
            let (sent, salt) = leaf(&d, &held, &values, first + k as u64);
            out.push(leaf_digest(&block.context, first + k as u64, &salt[..], &packed(&sent.samples)));
        }
        out
    })
}

/// A hash that begins with the statement and the samples of the leaf.
fn opening(label: &[u8], st: &Statement, leaf: &[u8]) -> Xof {
    let mut x = Xof::labelled(label);
    x.absorb_string(&st.binding);
    x.absorb_string(leaf);
    x
}

/// The stream of G.
fn matrix_stream(opened: &Xof, first: &[u8]) -> Stream {
    let mut x = opened.clone();
    x.absorb_string(first);
    x.finish()
}

/// pd, and the weights of the constraints.
fn weights(st: &Statement, stages: [&[u8]; 3], z: &[u8]) -> (Digest, Vec<K>) {
    let mut x = opening(b"glaze-samples/weights", st, stages[0]);
    x.absorb_string(stages[1]);
    x.absorb_string(z);
    x.absorb_string(stages[2]);
    let (mut s, mut pd) = (x.finish(), [0u8; 64]);
    s.squeeze(&mut pd);
    (pd, weigh::draw(&mut s, count(&st.numbers)))
}

/// The lanes of the column test on so many places, the last five of which are its masks.
fn lanes(pd: &Digest, parties: [usize; 2], masks: &[u8], counters: &[u8], places: usize) -> Vec<Vec<Fp>> {
    let mut x = Xof::labelled(b"glaze-samples/columns");
    x.absorb_string(pd);
    x.absorb_string(&[parties[0] as u8, parties[1] as u8]);
    x.absorb_string(masks);
    x.absorb_string(counters);
    let (mut s, mut out) = (x.finish(), vec![vec![Fp::ZERO; places]; HASHED]);
    for l in 0..HASHED {
        for v in 0..places - HASHED {
            out[l][v] = draw_p(&mut s);
        }
        out[l][places - HASHED + l] = Fp::ONE;
    }
    out
}

/// The sums of the column test and U_0, packed as one list.
fn sums(columns: &[Fp], u: &K) -> Zeroizing<Vec<u8>> {
    let mut all = Secret::new(Vec::with_capacity(columns.len() + 5));
    all.extend_from_slice(columns);
    all.extend_from_slice(&u.0);
    let mut out = Zeroizing::new(Vec::with_capacity(6 * all.len()));
    <Fp as Modulus>::pack(&all, &mut out);
    out
}

/// A proof: the listed part (path, salt, samples and z), the context of its tags, and the handed part for each verifier
/// with no tag.
pub struct Proof {
    /// The listed part.
    pub listed: Vec<u8>,
    /// The context of the tags, which holds the statement and all listed fields.
    pub context: Digest,
    /// The handed parts.
    pub handed: Vec<Vec<u8>>,
    /// For tests, since noises and dithers move no byte that leaves: the number of the kept trial, and for each verifier
    /// the rests, and what the rounding leaves of the numbers [lt] + dt in column 0.
    #[cfg(feature = "lab")]
    pub seen: (usize, Vec<[Secret<Vec<I192>>; 2]>),
}

/// Bytes of the listed part after the path.
pub fn listed_bytes(numbers: &Numbers) -> usize {
    SALT + samples::bytes::<Fp>(count(numbers)) + Z_BYTES
}

/// Whether the public input has its lengths and ranges.
fn well_formed(st: &Statement) -> bool {
    let mut ok =
        st.rotation.len() == DIM * DIM && st.shifts[0] < 32 && st.shifts[1] < 32 && takes(&st.numbers);
    let mut weight = 0;
    for i in 0..256 {
        ok &= -1 <= st.c[i] && st.c[i] <= 1;
        weight += (st.c[i] != 0) as i64;
    }
    ok && weight == st.numbers.tau && count(&st.numbers) <= SLICES
}

/// A kept trial: the samples of the first stage, G and z.
struct Kept {
    sent: Sent,
    g: Vec<i16>,
    z: Vec<i64>,
    #[cfg(feature = "lab")]
    trial: usize,
}

/// One trial: its samples, and whether it is kept. It writes y and the sign among the values.
#[allow(clippy::too_many_arguments)]
fn trial(
    b: &mut Begun,
    w: &mut Witness,
    rounder: &Rounder,
    trial: usize,
    g: &mut [i16],
    z: &mut [i64],
    v: &mut [i64],
) -> (Sent, bool) {
    let d = &mut b.d;
    short::mask(&TEST, d, rounder, z);
    let sign = 1i64.wrapping_sub(((d.u64() & 1) << 1) as i64);
    for j in 0..ROWS {
        w.values[at::Y + j] = residue(z[j]);
    }
    w.values[at::SIGN] = residue(sign);
    let er = b.of_call.chain("first", trial, ERROR, at::TOP - at::Y);
    let sent = samples::commit(&b.held[at::Y..at::TOP], &w.values[at::Y..at::TOP], &er);
    signed::hidden_matrix(&mut matrix_stream(&b.opened, &packed(&sent.samples)), g);
    signed::times(g, &w.x, v);
    for j in 0..ROWS {
        z[j] = z[j].wrapping_add(sign.wrapping_mul(v[j]));
    }
    let kept = signed::keep(&mut b.d, z, v);
    (sent, kept)
}

/// Trials until one is kept.
fn trials(b: &mut Begun, w: &mut Witness) -> Result<Kept, Fail> {
    let (rounder, mut g) = (Rounder::new(), Zeroizing::new(vec![0i16; ROWS * TESTED]));
    let (mut z, mut v) = (Zeroizing::new([0i64; ROWS]), Zeroizing::new([0i64; ROWS]));
    let (mut last, mut count) = (trial(b, w, &rounder, 0, &mut g, &mut z[..], &mut v[..]), 1);
    while !last.1 && count < TRIALS {
        last = trial(b, w, &rounder, count, &mut g, &mut z[..], &mut v[..]);
        count += 1;
    }
    if !last.1 {
        return Err(Fail::Tries);
    }
    ct::open_slice(&g);
    ct::open_slice(&z[..]);
    Ok(Kept {
        sent: last.0,
        g: g.to_vec(),
        z: z.to_vec(),
        #[cfg(feature = "lab")]
        trial: count - 1,
    })
}

/// The form of z in bytes, each entry plus 2^24.
fn z_form() -> Vector {
    Vector::integers(ROWS, TEST.z_bits)
}

fn z_bytes(z: &[i64]) -> Vec<u8> {
    let (mut moved, mut out) = (Vec::with_capacity(ROWS), Vec::with_capacity(Z_BYTES));
    for j in 0..ROWS {
        moved.push((z[j] + (1 << (TEST.z_bits - 1))) as u64);
    }
    z_form().write_words(&mut out, &moved);
    out
}

/// What a prover holds before its trials.
struct Begun {
    vectors: Vectors,
    /// [os] at the listed places.
    held: Secret<Vec<I192>>,
    first: Sent,
    salt: Zeroizing<[u8; SALT]>,
    of_call: Draws,
    d: Draw,
    opened: Xof,
}

/// [x] at count places from first on.
fn at_places(vectors: &Vectors, first: usize, count: usize, x: &[i32]) -> Secret<Vec<I192>> {
    inner(vectors, &[Part { first, count }], x)
}

/// The leaf again, and the draws of the call, for so many verifiers.
fn begin(
    st: &Statement,
    places: &Places,
    own: &[i32],
    block: &Block,
    values: &[Fp],
    seed: &[u8],
    verifiers: usize,
) -> Begun {
    let context = &block.context;
    let vectors = places.vectors(SLICES + MASKS * verifiers);
    let held = at_places(&vectors, 0, values.len(), own);
    let of_block = draws("glaze-samples/block-draws", context, &block.seed, &places.run);
    let (first, salt) = leaf(&of_block, &held[..at::Y], &values[..at::Y], st.attempt);
    let of_call = draws("glaze-samples/call-draws", context, seed, &places.run);
    let (leaf, d) = (packed(&first.samples), Draw::new("glaze-samples/trial", &[context, seed]));
    let opened = opening(b"glaze-samples/matrix", st, &leaf);
    Begun { vectors, held, first, salt, of_call, d, opened }
}

/// What a prover holds after the listed part.
struct Listed {
    prover: usize,
    vectors: Vectors,
    of_call: Draws,
    weights: Weights,
    pd: Digest,
    context: Digest,
    /// The values and their rests, with room for the masks toward one verifier.
    values: Secret<Vec<Fp>>,
    rests: Secret<Vec<I192>>,
    /// [os] at the places of all masks, the values in K, and their images.
    held: Secret<Vec<I192>>,
    w: Secret<Vec<K>>,
    images: Maps,
    #[cfg(feature = "lab")]
    seen: Vec<[Secret<Vec<I192>>; 2]>,
}

impl Listed {
    /// The numbers [lt] + dt on the listed places and slice i.
    fn numbers(&self, long: &[i32], i: usize, h: usize) -> Secret<Vec<I192>> {
        let (n, d) = (self.w.len(), &self.of_call);
        let parts = [Part { first: 0, count: n }, Part { first: SLICES + MASKS * i, count: MASKS }];
        samples::dithered(long, &self.vectors, &parts, d, "dither", h)
    }

    /// u bar, and then U_1 to U_3.
    fn opened(&self, lanes: &[Vec<Fp>], u: &[K; 4]) -> Secret<Vec<Fp>> {
        let mut opened = Secret::new(Vec::with_capacity(MASKS));
        for l in 0..HASHED {
            opened.push(Fp::dot(&lanes[l], &self.values));
        }
        for e in 1..4 {
            opened.extend_from_slice(&u[e].0);
        }
        opened
    }

    /// The handed part toward verifier h on slice i.
    fn hand(&mut self, st: &Statement, split: &[Vec<i16>; 2], i: usize, h: usize, long: &[i32]) -> Vec<u8> {
        let (n, prover, d) = (self.w.len(), self.prover, &self.of_call);
        let (masks, er) = (d.uniform_p("mask", i, MASKS), d.chain("masks", i, ERROR, MASKS));
        let held = &self.held;
        let sent = samples::commit(&held[MASKS * i..MASKS * (i + 1)], &masks, &er);
        self.values[n..].copy_from_slice(&masks);
        self.rests[n..].copy_from_slice(&sent.rests);
        let mut numbers = self.numbers(long, i, h);
        let (counters, tags) = samples::rounded::<Fp>(&mut numbers, &self.rests);
        #[cfg(feature = "lab")]
        self.seen.push([Secret::new(self.rests.to_vec()), Secret::new(numbers[..n + MASKS].to_vec())]);
        let (mut message, mut counted) = (packed(&sent.samples).to_vec(), Vec::new());
        ct::open_slice(&message);
        counters.write(&mut counted);
        let (lanes, joined) =
            (lanes(&self.pd, [prover, h], &message, &counted, n + MASKS), samples::join_k(&tags));
        let both = Zeroizing::new([*weigh::mask_keys(&joined[n..]), *weigh::mask_values(&masks)]);
        let u = self.weights.prove(st, split, &self.w, &self.images, &joined[..n], &both);
        <Fp as Modulus>::pack(&self.opened(&lanes, &u), &mut message);
        message.extend_from_slice(&counted);
        let hash = samples::hash(&self.context, prover, h, &message, &sums(&tags.sums(&lanes), &u[0]));
        message.extend_from_slice(&hash);
        ct::open_slice(&message);
        message
    }
}

/// Three lists in a row, with room for the masks toward one verifier.
fn row(first: &[I192], second: &[I192], third: &[I192]) -> Secret<Vec<I192>> {
    let mut out = Secret::new(Vec::with_capacity(first.len() + second.len() + third.len() + MASKS));
    out.extend_from_slice(first);
    out.extend_from_slice(second);
    out.extend_from_slice(third);
    out
}

/// The listed part after a kept trial, and what the handed parts need.
#[allow(clippy::too_many_arguments)]
fn list(
    st: &Statement,
    split: &[Vec<i16>; 2],
    prover: usize,
    own: &[i32],
    path: &[u8],
    verifiers: usize,
    b: Begun,
    w: &Witness,
    kept: &Kept,
) -> (Vec<u8>, Listed) {
    let (n, of_call) = (w.values.len(), b.of_call);
    let er = of_call.chain("second", 0, ERROR, n - at::TOP);
    let last = samples::commit(&b.held[at::TOP..], &w.values[at::TOP..], &er);
    let all = row(&b.first.samples, &kept.sent.samples, &last.samples);
    let mut rests = row(&b.first.rests, &kept.sent.rests, &last.rests);
    let (mut values, mut wide) = (Secret::new(Vec::with_capacity(n + MASKS)), Secret::new(vec![K::ZERO; n]));
    values.extend_from_slice(&w.values);
    values.resize(n + MASKS, Fp::ZERO);
    rests.resize(n + MASKS, I192::ZERO);
    let mut listed = Vec::with_capacity(path.len() + listed_bytes(&st.numbers));
    listed.extend_from_slice(path);
    listed.extend_from_slice(&b.salt[..]);
    samples::pack::<Fp>(&all, &mut listed);
    listed.extend_from_slice(&z_bytes(&kept.z));
    ct::open_slice(&listed);
    ct::open_slice(&all);
    let (pd, context, weights) = formed(st, &listed, path.len(), &all, &kept.g, &kept.z);
    let held = at_places(&b.vectors, SLICES, MASKS * verifiers, own);
    for v in 0..n {
        wide[v] = K::of(values[v]);
    }
    let images = Maps::new(st, split, &wide, 1);
    let after = Listed {
        prover,
        vectors: b.vectors,
        of_call,
        weights,
        pd,
        context,
        values,
        rests,
        held,
        w: wide,
        images,
        #[cfg(feature = "lab")]
        seen: Vec::new(),
    };
    (listed, after)
}

/// The proof from its listed part, with the handed parts verifier by verifier.
fn finish(
    st: &Statement,
    split: &[Vec<i16>; 2],
    listed: Vec<u8>,
    mut after: Listed,
    to: &[[usize; 2]],
    towards: &[Toward],
    #[cfg(feature = "lab")] trial: usize,
) -> Proof {
    let mut handed = Vec::new();
    for i in 0..to.len() {
        handed.push(after.hand(st, split, i, to[i][0], &towards[to[i][1]].long));
    }
    Proof {
        listed,
        context: after.context,
        handed,
        #[cfg(feature = "lab")]
        seen: (trial, after.seen),
    }
}

/// pd, the context of the tags and the weights, from the listed part.
fn formed(
    st: &Statement,
    listed: &[u8],
    path: usize,
    all: &[I192],
    g: &[i16],
    z: &[i64],
) -> (Digest, Digest, Weights) {
    let stages = [packed(&all[..at::Y]), packed(&all[at::Y..at::TOP]), packed(&all[at::TOP..])];
    let (pd, chi) = weights(st, [&stages[0], &stages[1], &stages[2]], &listed[listed.len() - Z_BYTES..]);
    let context = digest("glaze-samples/proof-string", &[&pd, &listed[..path + SALT]]);
    (pd, context, Weights::new(st, chi, g, z))
}

/// The proof toward these verifiers, each by its number and the place of its tags in towards. Verifier number i of the
/// list takes slice i of the masks.
#[allow(clippy::too_many_arguments)]
pub fn prove(
    st: &Statement,
    places: &Places,
    own: &[i32],
    block: &Block,
    pre: &Pre,
    radius: i64,
    path: &[u8],
    seed: &[u8],
    to: &[[usize; 2]],
    towards: &[Toward],
) -> Result<Proof, Fail> {
    ct::wiped!(WIPE, {
        if !well_formed(st) || st.context != block.context {
            return Err(Fail::Form);
        }
        let split = split(st);
        let (mut w, off) = values::witness(st, &split, &block.kappa, pre, radius);
        if !ct::open(core::hint::black_box(off) == 0) {
            return Err(Fail::Witness);
        }
        let mut begun = begin(st, places, own, block, &w.values, seed, to.len());
        let kept = trials(&mut begun, &mut w)?;
        let (listed, after) = list(st, &split, places.prover, own, path, to.len(), begun, &w, &kept);
        Ok(finish(
            st,
            &split,
            listed,
            after,
            to,
            towards,
            #[cfg(feature = "lab")]
            kept.trial,
        ))
    })
}

/// A proof that has passed all tests that read no digit, but those of path and tag.
pub struct Read {
    /// The digest of the opened leaf.
    pub leaf: Short,
    /// The context of the tag.
    pub context: Digest,
    st: Statement,
    places: Places,
    pd: Digest,
    weights: Weights,
    /// The listed samples and those of the masks.
    samples: Vec<I192>,
    counters: Counters,
    /// u bar, and then U_1 to U_3.
    opened: Vec<Fp>,
    handed: Vec<u8>,
}

/// The fields of both parts, each in its count and range: samples, z, counters and opened values.
#[allow(clippy::type_complexity)]
fn fields(n: usize, listed: &[u8], handed: &[u8]) -> Option<(Vec<I192>, Vec<i64>, Counters, Vec<Fp>)> {
    let (end, cut) = (listed.len() - Z_BYTES, samples::bytes::<Fp>(MASKS));
    let mut all = samples::unpack::<Fp>(&listed[..end], n)?;
    all.extend_from_slice(&samples::unpack::<Fp>(&handed[..cut], MASKS)?);
    let counters = Counters::read(&handed[FRONT..handed.len() - 64], n + MASKS)?;
    if !fits(&[z_form()], &listed[end..]) || !fits(&[Vector::values(MASKS)], &handed[cut..FRONT]) {
        return None;
    }
    let (moved, mut z, mut opened) =
        (z_form().read_words(&listed[end..]), Vec::with_capacity(ROWS), Vec::new());
    for j in 0..ROWS {
        z.push(moved[j] as i64 - (1 << (TEST.z_bits - 1)));
    }
    read_into(&handed[cut..FRONT], &mut opened);
    Some((all, z, counters, opened))
}

/// Counts, ranges and the bound on z. The listed part begins with a path of so many bytes.
pub fn read(st: Statement, places: Places, path: usize, listed: &[u8], handed: &[u8]) -> Option<Read> {
    if !well_formed(&st) || listed.len() != path + listed_bytes(&st.numbers) || handed.len() < FRONT + 64 {
        return None;
    }
    let n = count(&st.numbers);
    let (samples, z, counters, opened) = fields(n, &listed[path + SALT..], handed)?;
    if !signed::bounded(&z) {
        return None;
    }
    let held = packed(&samples[..at::Y]);
    let opened_leaf = opening(b"glaze-samples/matrix", &st, &held);
    let g = signed::matrix(&mut matrix_stream(&opened_leaf, &packed(&samples[at::Y..at::TOP])));
    let (pd, context, weights) = formed(&st, listed, path, &samples[..n], &g, &z);
    let leaf = leaf_digest(&st.context, st.attempt, &listed[path..path + SALT], &held);
    Some(Read { leaf, context, st, places, pd, weights, samples, counters, opened, handed: handed.to_vec() })
}

/// The digit test at the verifier with this number and slice: 0 just if it passes, in fixed time.
pub fn test(read: &Read, verifier: usize, slice: usize, on: &On) -> u64 {
    ct::wiped!(WIPE, {
        let (n, end, places) = (read.samples.len() - MASKS, read.handed.len() - 64, &read.places);
        let vectors = places.vectors(SLICES + MASKS * (slice + 1));
        let parts = [Part { first: 0, count: n }, Part { first: SLICES + MASKS * slice, count: MASKS }];
        let keys = samples::keys::<Fp>(&on.digits, &on.long, &vectors, &parts, &read.samples, &read.counters);
        let (sent, counted) = (&read.handed[..samples::bytes::<Fp>(MASKS)], &read.handed[FRONT..end]);
        let lanes = lanes(&read.pd, [places.prover, verifier], sent, counted, n + MASKS);
        let (joined, mut u) = (samples::join_k(&keys), [K::ZERO; 3]);
        for x in 0..15 {
            u[x / 5].0[x % 5] = read.opened[HASHED + x];
        }
        let (digit, masked) = (Zeroizing::new(samples::digit_k(&on.digits)), weigh::mask_keys(&joined[n..]));
        let solved =
            Zeroizing::new(read.weights.solve(&read.st, &split(&read.st), &joined[..n], *digit, &masked, &u));
        let due = sums(&keys.expected(&lanes, &on.digits, &read.opened[..HASHED]), &solved);
        let hash = samples::hash(&read.context, places.prover, verifier, &read.handed[..end], &due);
        samples::differ(&hash, &read.handed[end..])
    })
}

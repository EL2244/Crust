//! Step 6: two trees for each column, differences on the own secret, long tags and keys, samples and counters.
use super::leaves::{self, BEHIND, Sums};
use super::shape::Shape;
use super::transfers::twins;
use crate::draws::{Draws, near};
use crate::error::{Abort, check};
use crate::inner::{Label, Use, Vectors, inner};
use crate::pairs::{Digest, Pairs};
use crate::params::{COLUMNS, DIFFERENCE_BITS, ERROR, LONG_BITS, OWN, OWN_LANES, TIE, TIE_LANES, TOSSED};
use crate::samples::{self, Counters, Table};
use crate::trees::{self, Names, Node, Punctured};
use crate::wide;
use crate::zq::Zq;
use core::hint::black_box;
use moulin_core::secret::Secret;
use moulin_mpc::mac::Rows;
use moulin_mpc::ring::I192;
use zeroize::Zeroizing;

/// The uses that name the deep trees and the others.
const USES: [u8; 2] = [0, 3];
/// Half the range of a difference.
const HALF: i32 = 1 << (DIFFERENCE_BITS - 1);

/// The vectors va at the places of a prover.
fn vectors(shape: &Shape, sid: &Digest, prover: usize) -> Vectors {
    Vectors::new(
        &Label { setup: *sid, prover, run: *sid, using: Use::Setup },
        shape.form.own(),
        0,
        shape.places(),
    )
}

/// The word that names a leaf in its stream.
fn name(column: usize, depth: usize, leaf: u64) -> u64 {
    column as u64 | (depth as u64) << 8 | leaf << 16
}

/// The number of leaf 0 is minus this.
fn offset(shape: &Shape, tree: usize) -> i32 {
    if tree == 0 { 1 << (shape.form.depths()[0] - 1) } else { 0 }
}

/// Not zero just if x does not fit so many bits with its sign.
fn outside(x: i32, bits: u32) -> u32 {
    x.wrapping_add(1 << (bits - 1)) as u32 >> bits
}

/// What a prover commits to, alike toward all verifiers.
pub struct Own {
    /// The own secret.
    pub secret: Secret<Vec<i32>>,
    /// The four mask values.
    pub masks: Secret<Vec<I192>>,
    /// The share of sk, Y, M and two masks.
    pub values: Secret<Vec<Zq>>,
    rests: Secret<Vec<I192>>,
    vectors: Vectors,
    /// For tests: a tree, and the first entry of its difference (0) or tag (1).
    #[cfg(feature = "lab")]
    pub forced: Option<(usize, usize, i32)>,
}

/// Tags or keys of one pair: those of all trees, the deep ones first, on the own secret and on the mask values, the
/// long ones, and those on the places.
pub struct Side {
    /// By tree.
    pub trees: Secret<Vec<i32>>,
    /// By tree.
    pub masks: Secret<Vec<I192>>,
    /// By column.
    pub long: Secret<Vec<i32>>,
    /// By column.
    pub table: Table<Zq>,
}

/// What a verifier holds: the numbers of the missing leaves by tree, the digits and the keys.
pub struct Held {
    /// By tree.
    pub missing: Secret<Vec<i32>>,
    /// By column.
    pub digits: Secret<Vec<i32>>,
    /// The keys.
    pub keys: Side,
}

/// The values that carry samples. The digest is that after step 2.
pub fn values(pairs: &Pairs, draws: &Draws, digest: &Digest, tied: &[Zq], row: &Rows) -> Secret<Vec<Zq>> {
    let (g, n) = (draws.chain("g", 0, TIE, TIE_LANES), tied.len());
    let mut out = Secret::new(Vec::with_capacity(n + TIE_LANES + 1 + TOSSED));
    out.extend_from_slice(tied);
    for l in 0..TIE_LANES {
        out.push(Zq::from_big(near(g[l], row.mask(0, n + l))));
    }
    out.push(Zq::ZERO);
    pairs.add_zero_q("glaze-lasting/mask-pad", &[digest], &mut out[n + TIE_LANES..]);
    out.extend_from_slice(&draws.uniform_q("mu", 0, TOSSED));
    out
}

/// 2^d1 times the part of the deep tree plus that of the other, column by column.
fn by_column(shape: &Shape, trees: &[i32]) -> Secret<Vec<i32>> {
    let (half, factor) = (trees.len() / 2, 1 << shape.form.depths()[1]);
    let mut out = Secret::new(vec![0; half]);
    for x in 0..half {
        out[x] = trees[x].wrapping_mul(factor).wrapping_add(trees[half + x]);
    }
    out
}

/// Not zero just if an entry passes so many bits.
fn passing(x: &[i32], bits: u32) -> u32 {
    let mut over = 0;
    for i in 0..x.len() {
        over |= outside(x[i], bits);
    }
    black_box(over)
}

/// The first count nodes in these bytes.
fn nodes(bytes: &[u8], count: usize) -> Zeroizing<Vec<Node>> {
    let mut out = Zeroizing::new(vec![[0u8; 32]; count]);
    for x in 0..count {
        out[x].copy_from_slice(&bytes[32 * x..32 * (x + 1)]);
    }
    out
}

/// The sum over all leaves of tree x, and the sum under their numbers.
fn grown(shape: &Shape, sid: &Digest, [own, h]: [usize; 2], x: usize, root: &Node) -> [Sums; 2] {
    let (t, c, depths) = (x / COLUMNS, x % COLUMNS, shape.form.depths());
    let nodes = trees::leaves(&Names::new(sid, own, h, USES[t]), depths[t], c, root);
    let (mut names, mut weights, mut sums) = (Vec::new(), Vec::new(), [Sums::empty(), Sums::empty()]);
    for y in 0..1usize << depths[t] {
        names.push(name(c, depths[t], y as u64));
        weights.push([1, y as i32 - offset(shape, t)]);
    }
    let label = leaves::label(sid, own, h, USES[t]);
    leaves::sums(&label, &nodes, &names, &weights, shape.form.long(), &mut sums);
    sums
}

/// The sum over the known leaves of tree x, each under its distance from the missing one.
fn known(shape: &Shape, sid: &Digest, [j, own]: [usize; 2], x: usize, held: &Punctured) -> [Sums; 1] {
    let (t, c, depths) = (x / COLUMNS, x % COLUMNS, shape.form.depths());
    let nodes = trees::turned_leaves(&Names::new(sid, j, own, USES[t]), depths[t], c, held);
    let (delta, count, mut sums) = (held.digits[c] as u64, 1 << depths[t], [Sums::empty()]);
    let (mut names, mut weights) = (Zeroizing::new(vec![0; count]), Zeroizing::new(vec![[0]; count]));
    for y in 0..count {
        names[y] = name(c, depths[t], y as u64 ^ delta);
        weights[y] = [(delta as i32).wrapping_sub((y as u64 ^ delta) as i32)];
    }
    let label = leaves::label(sid, j, own, USES[t]);
    leaves::sums(&label, &nodes, &names, &weights, shape.form.long(), &mut sums);
    sums
}

/// The own secret less a sum over leaves.
fn differences(secret: &[i32], sum: &[i32]) -> Secret<Vec<i32>> {
    let mut out = Secret::new(vec![0; secret.len()]);
    for i in 0..secret.len() {
        out[i] = secret[i].wrapping_sub(sum[i]);
    }
    out
}

/// The mask values less a sum over leaves.
fn less(masks: &[I192], sum: &[I192]) -> Secret<Vec<I192>> {
    let mut out = Secret::new(vec![I192::ZERO; OWN_LANES]);
    for m in 0..OWN_LANES {
        out[m] = wide::reduce(masks[m].sub(sum[m]));
    }
    out
}

/// A sum over leaves plus factor times the differences on the mask values.
fn more(sum: &[I192], moves: &[I192], factor: i32) -> Secret<Vec<I192>> {
    let mut out = Secret::new(vec![I192::ZERO; OWN_LANES]);
    for m in 0..OWN_LANES {
        out[m] = wide::reduce(sum[m].add(moves[m].mul_i64(factor as i64)));
    }
    out
}

impl Own {
    /// Draws the own secret and the mask values, and gives the listed samples.
    pub fn new(
        shape: &Shape,
        sid: &Digest,
        own: usize,
        draws: &Draws,
        values: Secret<Vec<Zq>>,
    ) -> (Own, Vec<u8>) {
        let (drawn, n) = (draws.chain("os", 0, OWN, shape.form.long()), shape.form.long());
        let (mut secret, mut masks) = (Secret::new(vec![0; n]), Secret::new(vec![I192::ZERO; OWN_LANES]));
        for i in 0..n {
            secret[i] = drawn[i].low_i64() as i32;
        }
        let mut bytes = Zeroizing::new([0u8; BEHIND * OWN_LANES]);
        draws.bytes("mask", 0, &mut bytes[..]);
        for m in 0..OWN_LANES {
            masks[m] = leaves::residue(&bytes[BEHIND * m..BEHIND * (m + 1)]);
        }
        let (vectors, noise) = (vectors(shape, sid, own), draws.chain("er", 0, ERROR, values.len()));
        let sent = samples::commit(&inner(&vectors, &[vectors.all()], &secret), &values, &noise);
        let mut listed = Vec::with_capacity(samples::bytes::<Zq>(values.len()));
        ct::open_slice(&sent.samples);
        samples::pack::<Zq>(&sent.samples, &mut listed);
        let rests = sent.rests;
        #[cfg(feature = "lab")]
        return (Own { secret, masks, values, rests, vectors, forced: None }, listed);
        #[cfg(not(feature = "lab"))]
        return (Own { secret, masks, values, rests, vectors }, listed);
    }

    /// Step 6 toward verifier h, on both strings of the transfers. It appends trees and differences, and gives the
    /// tags and the counters.
    pub fn commit(
        &self,
        shape: &Shape,
        sid: &Digest,
        draws: &Draws,
        [own, h]: [usize; 2],
        strings: &[u8],
        out: &mut Vec<u8>,
    ) -> Result<(Side, Counters), Abort> {
        let (n, depths, mut first) = (shape.form.long(), shape.form.depths(), 0);
        let mut bytes = Zeroizing::new(vec![0u8; 64 * COLUMNS]);
        draws.bytes("root", h, &mut bytes);
        let roots = nodes(&bytes, 2 * COLUMNS);
        for t in 0..2 {
            let both = twins(&strings[64 * first..], COLUMNS * depths[t]);
            first += both.len();
            let names = Names::new(sid, own, h, USES[t]);
            out.extend_from_slice(&trees::grow(
                &names,
                depths[t],
                &roots[COLUMNS * t..COLUMNS * (t + 1)],
                &both,
            ));
        }
        let mut trees = Secret::new(Vec::with_capacity(2 * COLUMNS * n));
        let (mut masks, mut over) = (Secret::new(Vec::with_capacity(2 * COLUMNS * OWN_LANES)), 0);
        for x in 0..2 * COLUMNS {
            #[allow(unused_mut)]
            let mut sums = grown(shape, sid, [own, h], x, &roots[x]);
            #[allow(unused_mut)]
            let mut moved = differences(&self.secret, &sums[0].long);
            #[cfg(feature = "lab")]
            if let Some(f) = self.forced.filter(|f| f.0 == x) {
                *[&mut moved[0], &mut sums[1].long[0]][f.1] = f.2;
            }
            over |= passing(&moved, DIFFERENCE_BITS);
            put(&moved, out);
            wide::pack(&less(&self.masks, &sums[0].masks), out);
            trees.extend_from_slice(&sums[1].long);
            masks.extend_from_slice(&sums[1].masks);
        }
        let long = by_column(shape, &trees);
        check(Abort::Nobody, over | passing(&long, LONG_BITS) == 0)?;
        let (counters, table) =
            samples::tags(&long, &self.vectors, &[self.vectors.all()], &self.rests, draws, "dt", h);
        Ok((Side { trees, masks, long, table }, counters))
    }
}

/// Appends differences plus 2^13 in 14 bits each, four in seven bytes.
fn put(x: &[i32], out: &mut Vec<u8>) {
    for i in 0..x.len() / 4 {
        let mut word = 0u64;
        for l in 0..4 {
            word |= (x[4 * i + l].wrapping_add(HALF) as u64 & (2 * HALF as u64 - 1))
                << (DIFFERENCE_BITS * l as u32);
        }
        out.extend_from_slice(&word.to_le_bytes()[..7]);
    }
}

/// Adds factor times the differences in these bytes.
fn add(bytes: &[u8], factor: i32, x: &mut [i32]) {
    for i in 0..x.len() / 4 {
        let mut word = 0u64;
        for b in 0..7 {
            word |= (bytes[7 * i + b] as u64) << (8 * b);
        }
        for l in 0..4 {
            let difference = (word >> (DIFFERENCE_BITS * l as u32) & (2 * HALF as u64 - 1)) as i32 - HALF;
            x[4 * i + l] = x[4 * i + l].wrapping_add(factor.wrapping_mul(difference));
        }
    }
}

/// Step 6 at a verifier, on its choices and strings, the message and the listed samples of prover j.
pub fn hold(
    shape: &Shape,
    sid: &Digest,
    [j, own]: [usize; 2],
    choices: &[u8],
    strings: &[u8],
    message: &[u8],
    listed: &[u8],
) -> Result<Held, Abort> {
    let (n, depths, sizes, cut) =
        (shape.form.long(), shape.form.depths(), shape.trees(), shape.differences());
    let (each, start) = (cut + OWN_LANES * wide::BYTES, sizes[0] + sizes[1]);
    ct::open_slice(&message[shape.keys()..]);
    let counters = Counters::read(&message[shape.keys()..], shape.places()).ok_or(Abort::Form)?;
    let samples = samples::unpack::<Zq>(listed, shape.places()).ok_or(Abort::Form)?;
    let (mut moves, mut off) = (Secret::new(vec![I192::ZERO; 2 * COLUMNS * OWN_LANES]), 0);
    for x in 0..moves.len() {
        let at = start + each * (x / OWN_LANES) + cut + wide::BYTES * (x % OWN_LANES);
        moves[x] = wide::number(&message[at..at + wide::BYTES]);
        off |= !moves[x].less(wide::Q2);
    }
    check(Abort::Form, black_box(off) == 0)?;
    let (mut held, mut first) = (Vec::with_capacity(2), 0);
    for t in 0..2 {
        let (count, at) = (COLUMNS * depths[t], t * sizes[0]);
        let nodes = nodes(&strings[32 * first..], count);
        let (names, picked) = (Names::new(sid, j, own, USES[t]), &choices[first..first + count]);
        let (paths, failed) = trees::puncture(&names, depths[t], &message[at..at + sizes[t]], picked, &nodes);
        (off, first) = (off | failed, first + count);
        held.push(paths);
    }
    check(Abort::Transfer, off == 0)?;
    let (mut trees, mut missing) =
        (Secret::new(Vec::with_capacity(2 * COLUMNS * n)), Secret::new(vec![0; 2 * COLUMNS]));
    let mut masks = Secret::new(Vec::with_capacity(moves.len()));
    for x in 0..2 * COLUMNS {
        let (t, at) = (x / COLUMNS, start + each * x);
        let mut sums = known(shape, sid, [j, own], x, &held[t]);
        missing[x] = (held[t].digits[x % COLUMNS] as i32).wrapping_sub(offset(shape, t));
        add(&message[at..at + cut], missing[x], &mut sums[0].long);
        trees.extend_from_slice(&sums[0].long);
        let part = &moves[OWN_LANES * x..OWN_LANES * (x + 1)];
        masks.extend_from_slice(&more(&sums[0].masks, part, missing[x]));
    }
    let (long, digits) = (by_column(shape, &trees), by_column(shape, &missing));
    check(Abort::Column, passing(&long, LONG_BITS) == 0)?;
    let public = vectors(shape, sid, j);
    let table = samples::keys(&digits, &long, &public, &[public.all()], &samples, &counters);
    Ok(Held { missing, digits, keys: Side { trees, masks, long, table } })
}

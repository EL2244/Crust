//! What a party derives from its seeds: pieces, noises and keys, and from these its rests and answering shares. On a
//! row with a key check it keeps all vectors. Else it keeps their seeds, and draws again for each new signer set.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::Party;
use crate::frame::h;
use crate::group::Group;
use crate::params::Row;
use crate::pieces::family;
use crate::pieces::ramp;
use crate::pieces::sets;
use crate::signer::Formed;
use crate::test;
use crate::test::Long;
use crate::test::inverse;
use crate::test::over;
use crate::wipe::Wiped;
use crate::wipe::cut;
use crate::wipe::same;
use core::hint::black_box;
use gauss::Block;
use gauss::Shape;
use mldsa::SignedPoly;

/// The sampler of the variances v X1 / 2^8 and v X2 / 2^8.
fn shape(row: &Row, v: u64) -> Shape {
    Shape::new((v * row.p1, 256), (v * row.p2, 256), row.l1(), row.k2())
}
/// The sampler of pieces.
pub(crate) fn piece_shape(row: &Row) -> Shape {
    shape(row, row.gam)
}
/// Writes a draw of Sample, and says whether it is good.
fn gaussian(row: &Row, shape: &Shape, blocks: &[Block], out: &mut [SignedPoly]) -> bool {
    let (mut one, mut two) =
        (Wiped::new(vec![[0i32; 256]; row.l1()]), Wiped::new(vec![[0i32; 256]; row.k2()]));
    let good = shape.sample(blocks, &mut one.0, &mut two.0);
    #[cfg(feature = "trial-rows")]
    let good = good & crate::hooks::passes();
    out[..row.l1()].copy_from_slice(&one.0);
    out[row.l1()..].copy_from_slice(&two.0);
    ct::open(good)
}
/// Piece: writes a vector, and says whether the draw is good.
pub(crate) fn piece(
    row: &Row,
    shape: &Shape,
    seed: &[u8],
    salt: &Digest,
    place: usize,
    out: &mut [SignedPoly],
) -> bool {
    gaussian(row, shape, &ramp::piece(seed, salt, place, shape.blocks()).0, out)
}
/// Adds Whole(p), on the polynomials of sum.
pub(crate) fn add_whole(sum: &mut [SignedPoly], p: &[SignedPoly]) {
    for l in 0..sum.len() {
        for j in 0..256 {
            sum[l][j] = sum[l][j].wrapping_add(p[l][j].wrapping_add(512) >> 10);
        }
    }
}
/// Adds weight times p, for a public weight.
fn add_weighted(sum: &mut [Long], weight: i64, p: &[SignedPoly]) {
    for l in 0..sum.len() {
        for j in 0..256 {
            sum[l][j] = sum[l][j].wrapping_add(weight.wrapping_mul(i64::from(p[l][j])));
        }
    }
}
/// The coefficients in four bytes each.
pub(crate) fn words(v: &[SignedPoly]) -> Wiped<Vec<u8>> {
    let mut x = Wiped::new(Vec::with_capacity(1024 * v.len()));
    for p in 0..256 * v.len() {
        x.0.extend_from_slice(&(v[p / 256][p % 256] as u32).to_le_bytes());
    }
    x
}
/// Appends the digest of a vector to a string that has room for it.
fn put_digest(v: &[SignedPoly], out: &mut Vec<u8>) {
    out.extend_from_slice(&h(b"vector").part(&words(v).0).secret::<32>().0[..]);
}
/// Common(G), from the seeds of the held pieces.
fn common(row: &Row, held: &[Parties], seeds: &[u8], g: Parties) -> Wiped<Vec<u8>> {
    let count = family::choose(row.n - family::size(g), row.holders() - family::size(g));
    let mut out = Wiped::new(Vec::with_capacity(32 * count));
    for a in 0..held.len() {
        if held[a] & g == g {
            out.0.extend_from_slice(&seeds[32 * a..32 * a + 32]);
        }
    }
    out
}
/// (x + den / 2) // den, for x below 2^30 den in size.
pub(crate) fn rounded(row: &Row, x: &[Long]) -> Wiped<Vec<SignedPoly>> {
    let (den, inv) = (row.den() as i64, inverse(row.odd()));
    let mut out = Wiped::new(vec![[0; 256]; x.len()]);
    for l in 0..x.len() {
        for j in 0..256 {
            let lifted = x[l][j].wrapping_add(den / 2 + (den << 30)) as u64;
            out.0[l][j] = (over(lifted >> 12, inv) as i32).wrapping_sub(1 << 30);
        }
    }
    out
}
/// The samplers of pieces and of the noises of each size.
fn shapes(row: &Row) -> Vec<Shape> {
    let mut out = Vec::with_capacity(1 + row.sizes.len());
    out.push(piece_shape(row));
    for s in 0..row.sizes.len() {
        out.push(shape(row, row.sizes[s].v));
    }
    out
}
/// The place among the samplers of the noises of groups of size k.
fn shape_of(row: &Row, k: usize) -> usize {
    let mut found = 0;
    for s in 0..row.sizes.len() {
        if row.sizes[s].k == k {
            found = s + 1;
        }
    }
    found
}

/// The values that party i holds under one key. Its vectors are the held pieces, then the noises of its groups.
pub(crate) struct Shares {
    i: Party,
    salt: Digest,
    /// The holder set or the group of each vector, its place, and its seed or key.
    sets: Vec<Parties>,
    places: Vec<usize>,
    seeds: Wiped<Vec<u8>>,
    /// The number of held pieces.
    held: usize,
    shapes: Vec<Shape>,
    /// All vectors on a row with a key check, and else none.
    kept: Wiped<Vec<SignedPoly>>,
    /// kappa_i, and kappa_il at place l - 1. No tag or mask reads the own place, but held hashes it.
    own: Wiped<Key>,
    pairs: Wiped<Vec<u8>>,
    /// The digest of all these secrets, from Load.
    seal: Wiped<Key>,
    /// The digest of gid, number, pair keys and row, from Load.
    short: Wiped<Key>,
}

impl Shares {
    /// Draws vector a, and says whether the draw is good.
    fn draw(&self, row: &Row, a: usize, out: &mut [SignedPoly]) -> bool {
        if a < self.held {
            let seed = &self.seeds.0[32 * a..32 * a + 32];
            return piece(row, &self.shapes[0], seed, &self.salt, self.places[a], out);
        }
        let (shape, key) =
            (&self.shapes[shape_of(row, family::size(self.sets[a]))], cut(&self.seeds.0, 32 * a));
        gaussian(row, shape, &ramp::noise(&key.0, &self.salt, self.places[a] as u64, shape.blocks()).0, out)
    }
    /// Writes vector a, from memory or by a new draw.
    fn vector(&self, row: &Row, a: usize, out: &mut [SignedPoly]) -> bool {
        if self.kept.0.is_empty() {
            return self.draw(row, a, out);
        }
        out.copy_from_slice(&self.kept.0[out.len() * a..out.len() * (a + 1)]);
        true
    }
    /// Appends the key of each own group to the seeds.
    fn derive_groups(&mut self, row: &Row) {
        for a in self.held..self.sets.len() {
            let g = self.sets[a];
            let key = ramp::group_key(g, &common(row, &self.sets[..self.held], &self.seeds.0, g).0);
            self.seeds.0.extend_from_slice(&key.0[..]);
        }
    }
    fn derive_pairs(&mut self, row: &Row, gid: &Digest) {
        for l in 1..row.n as Party + 1 {
            let both = common(row, &self.sets[..self.held], &self.seeds.0, sets::one(self.i) | sets::one(l));
            let (low, high) = if self.i < l { (self.i, l) } else { (l, self.i) };
            let x = h(b"pair").part(gid).word(low).word(high).part(&both.0);
            self.pairs.0.extend_from_slice(&x.secret::<32>().0[..]);
        }
    }
    /// Draws and keeps all vectors if the row has a check, and says whether all draws are good.
    fn keep_all(&mut self, row: &Row) -> bool {
        let (count, mut good) = (if row.nc > 0 { self.sets.len() } else { 0 }, true);
        let (mut x, mut kept) =
            (Wiped::new(vec![[0; 256]; row.both()]), Wiped::new(Vec::with_capacity(row.both() * count)));
        for a in 0..count {
            good &= self.draw(row, a, &mut x.0);
            kept.0.extend_from_slice(&x.0);
        }
        self.kept = kept;
        good
    }
    /// The digests of all vectors, from memory or by new draws, and whether all draws are good.
    fn digests(&self, row: &Row) -> (Wiped<Vec<u8>>, bool) {
        let (count, mut good) = (self.sets.len(), true);
        let (mut x, mut out) =
            (Wiped::new(vec![[0; 256]; row.both()]), Wiped::new(Vec::with_capacity(32 * count)));
        for a in 0..count {
            good &= self.vector(row, a, &mut x.0);
            put_digest(&x.0, &mut out.0);
        }
        (out, good)
    }
    /// The lists and the keys, from the seeds of the held pieces in the order of their places.
    fn derive(g: &Group, salt: &Digest, i: Party, seeds: &[u8]) -> Self {
        let (row, holders, groups) = (&g.row, family::holders(&g.row), family::groups(&g.row));
        let (mut places, own) = (sets::holding(&holders, sets::one(i)), sets::holding(&groups, sets::one(i)));
        let (held, mut sets) = (places.len(), family::pick(&holders, &places));
        sets.extend_from_slice(&family::pick(&groups, &own));
        places.extend_from_slice(&own);
        let mut s = Self {
            i,
            salt: *salt,
            seeds: Wiped::new(Vec::with_capacity(32 * sets.len())),
            sets,
            places,
            held,
            shapes: shapes(row),
            kept: Wiped::new(Vec::new()),
            own: h(b"own").part(&g.gid).word(i).part(seeds).secret(),
            pairs: Wiped::new(Vec::with_capacity(32 * row.n)),
            seal: Wiped::new([0; 32]),
            short: Wiped::new([0; 32]),
        };
        s.seeds.0.extend_from_slice(seeds);
        s.derive_groups(row);
        s.derive_pairs(row, &g.gid);
        s
    }
    /// Draws all from the seeds of the held pieces. The seal reads lists and keys from a second derivation, and memory
    /// must give the same value. It also gives drawn, the digest of all vectors as memory gives them after the seal,
    /// keyed by the party's seed.
    pub(crate) fn new(
        g: &Group,
        salt: &Digest,
        i: Party,
        seed: &[u8; 64],
        seeds: &[u8],
    ) -> Result<(Self, Wiped<Digest>), Abort> {
        let mut s = Shares::derive(g, salt, i, seeds);
        let kept = s.keep_all(&g.row);
        #[cfg(feature = "trial-rows")]
        probe::strike(&mut s);
        let twin = Shares::derive(black_box(g), black_box(salt), black_box(i), black_box(seeds));
        s.seal = twin.held(g, &s.kept.0);
        s.short = twin.brief(g);
        let (digests, good) = s.digests(&g.row);
        if !kept || !good || !s.holds(g) {
            return Err(Abort::Fault);
        }
        Ok((s, h(b"drawn").part(seed).word(i).part(&g.gid).part(&digests.0).secret()))
    }
    /// The number of held pieces, then the set and the place of each vector.
    fn lists(&self) -> Vec<u8> {
        let mut out = (self.held as u64).to_le_bytes().to_vec();
        for a in 0..self.sets.len() {
            out.extend_from_slice(&self.sets[a].to_le_bytes());
            out.extend_from_slice(&(self.places[a] as u64).to_le_bytes());
        }
        out
    }
    /// Held: the digest of the salt, the keys, the seeds, these kept vectors, the lists and the row.
    fn held(&self, g: &Group, kept: &[SignedPoly]) -> Wiped<Key> {
        let x =
            h(b"held").part(&g.gid).word(self.i).part(&self.salt).part(&self.own.0[..]).part(&self.pairs.0);
        x.part(&self.seeds.0).part(&words(kept).0).part(&self.lists()).part(&g.row.record()).secret()
    }
    /// Whether held comes out on memory as the seal.
    fn holds(&self, g: &Group) -> bool {
        same(&self.held(g, &self.kept.0).0[..], &self.seal.0[..])
    }
    /// The digest of the pair keys and the row.
    fn brief(&self, g: &Group) -> Wiped<Key> {
        h(b"paired").part(&g.gid).word(self.i).part(&self.pairs.0).part(&g.row.record()).secret()
    }
    /// Paired: the signer's number is that of these values, and the short digest comes out as at the load.
    pub(crate) fn paired(&self, g: &Group, i: Party) -> bool {
        i == self.i && same(&self.brief(g).0[..], &self.short.0[..])
    }
    /// kappa_i.
    pub(crate) fn own(&self) -> &Key {
        &self.own.0
    }
    /// kappa_il.
    pub(crate) fn pair(&self, l: Party) -> Wiped<Key> {
        cut(&self.pairs.0, 32 * (usize::from(l) - 1))
    }
    /// The weight of vector a in the rest for a set.
    fn weight(&self, row: &Row, weights: &[i64], a: usize, set: Parties) -> i64 {
        if a < self.held {
            weights[family::size(self.sets[a] & set)]
        } else {
            family::noise_weight(row, self.sets[a], set)
        }
    }
    /// Rest(i, S) and Answer(i, S), for a set of T parties that holds i, and whether all draws are good. Each vector
    /// enters once, with its whole weight.
    pub(crate) fn sums(&self, row: &Row, set: Parties) -> (Formed, bool) {
        let (weights, mut x, mut good) =
            (family::piece_weights(row), Wiped::new(vec![[0; 256]; row.both()]), true);
        let mut out = Formed {
            rest: Wiped::new(vec![[0; 256]; row.both()]),
            answer: Wiped::new(vec![[0; 256]; row.l1()]),
        };
        for a in 0..self.sets.len() {
            good &= self.vector(row, a, &mut x.0);
            add_weighted(&mut out.rest.0, self.weight(row, &weights, a, set), &x.0);
            if a < self.held && family::least(self.sets[a] & set) == self.i {
                add_whole(&mut out.answer.0, &x.0);
            }
        }
        (out, good)
    }
    /// The rest and the answering share, if memory still holds what Load formed. With no key check the rest must pass
    /// (E2). Only the verdicts show.
    pub(crate) fn form(&self, g: &Group, i: Party, set: Parties) -> Result<Formed, Abort> {
        if i != self.i || !self.holds(g) {
            return Err(Abort::Nobody);
        }
        let (out, good) = self.sums(&g.row, set);
        if good && (g.row.nc > 0 || ct::open(test::in_range(&g.row, &out.rest.0))) {
            Ok(out)
        } else {
            Err(Abort::Nobody)
        }
    }
}

#[cfg(feature = "trial-rows")]
pub mod probe;
#[cfg(feature = "trial-rows")]
mod units;

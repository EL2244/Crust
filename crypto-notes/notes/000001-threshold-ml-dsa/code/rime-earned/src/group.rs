//! The group of a key: the public key, the low part of t and the tables that follow from its row.
use crate::Abort;
use crate::Digest;
use crate::admit::Admit;
use crate::params::Row;
use crate::pick;
use crate::round::Grid;
use crate::spectrum::Tables;
use core::hint::black_box;
use gauss::Planes;
use mldsa::Matrix;
use mldsa::Poly;
use mldsa::PublicKey;
use mldsa::Set;
use mldsa::SignedPoly;
use mldsa::ring;

/// A public key with all that a session reads beside it.
pub struct Group {
    pub(crate) row: Row,
    /// The name of the description, and the name of the key.
    pub(crate) did: Digest,
    pub(crate) gid: Digest,
    pub(crate) a: Matrix,
    /// Column 1 of A in coefficient form.
    pub(crate) a1: Vec<Poly>,
    pub(crate) pk: Vec<u8>,
    pub(crate) tr: Digest,
    /// t0.
    pub(crate) low: Vec<SignedPoly>,
    /// For a fixed set, the image of each party's key part, from party 1 on. Else it is empty.
    pub(crate) images: Vec<Vec<Poly>>,
    /// The public key as mldsa holds it, for the assembly of signatures.
    pub(crate) public: PublicKey,
    pub(crate) wide: Grid,
    pub(crate) coarse: Grid,
    pub(crate) fine: Grid,
    /// The sampler of the first part of a nonce.
    pub(crate) first: Planes,
    pub(crate) tables: Tables,
    pub(crate) admit: Admit,
    /// The list of candidates, as sets of ranks.
    pub(crate) moves: Vec<u16>,
    /// The sum shown, from a second forming.
    pub(crate) seal: u64,
}

/// ExpandA, which fails with negligible chance.
pub(crate) fn matrix(set: Set, rho: &[u8; 32]) -> Result<Box<Matrix>, Abort> {
    let (a, good) = mldsa::sample::try_expand_a(set, rho);
    if good { Ok(Box::new(a)) } else { Err(Abort::Nobody) }
}
/// Column s of A in coefficient form.
fn column(a: &Matrix, s: usize) -> Vec<Poly> {
    let mut out = Vec::with_capacity(a.k);
    for r in 0..a.k {
        out.push(a.rows[r][s]);
    }
    ring::vector_intt(&mut out, a.k);
    out
}
/// One more word in the sum shown. The factor is odd, so a change of one word changes the sum.
fn fold(sum: u64, word: u64) -> u64 {
    sum.wrapping_mul(0x9e37_79b9_7f4a_7c15).wrapping_add(word)
}
fn fold_polys(mut sum: u64, v: &[Poly]) -> u64 {
    for p in 0..256 * v.len() {
        sum = fold(sum, u64::from(v[p / 256][p % 256]));
    }
    sum
}
fn fold_signed(mut sum: u64, v: &[SignedPoly]) -> u64 {
    for p in 0..256 * v.len() {
        sum = fold(sum, u64::from(v[p / 256][p % 256] as u32));
    }
    sum
}
fn fold_bytes(mut sum: u64, v: &[u8]) -> u64 {
    for p in 0..v.len() {
        sum = fold(sum, u64::from(v[p]));
    }
    sum
}
fn fold_moves(mut sum: u64, v: &[u16]) -> u64 {
    for p in 0..v.len() {
        sum = fold(sum, u64::from(v[p]));
    }
    sum
}
/// The part of shown on the matrix, of at most 8 rows and 7 columns, and on its column 1.
fn fold_matrix(a: &Matrix, a1: &[Poly]) -> u64 {
    let mut sum = fold(fold(1, a.k as u64), a.l as u64);
    for r in 0..a.k {
        sum = fold_polys(sum, &a.rows[r][..a.l]);
    }
    fold_polys(sum, a1)
}
/// The part of shown on tr, did, the public key, t0 and the candidates.
fn fold_names(sum: u64, tr: &Digest, did: &Digest, pk: &[u8], low: &[SignedPoly], moves: &[u16]) -> u64 {
    let sum = fold_bytes(fold_bytes(fold_bytes(sum, tr), did), pk);
    fold_moves(fold_signed(sum, low), moves)
}
/// Shown on a second forming of the matrix, its column, tr and the candidates.
#[inline(never)]
fn again(row: &Row, did: &Digest, pk: &[u8], low: &[SignedPoly]) -> Result<u64, Abort> {
    let mut rho = [0; 32];
    rho.copy_from_slice(&pk[..32]);
    let Ok(a) = matrix(row.set, &rho) else { return Err(Abort::Fault) };
    let sum = fold_matrix(&a, &column(&a, 1));
    Ok(fold_names(sum, &mldsa::hash::tr(pk), did, pk, low, &pick::moves(row.listed)))
}

impl Group {
    /// The group of a key whose record has passed its tests: pk has the length of the format, and low holds t0.
    /// Memory must give the sum of a second forming.
    pub(crate) fn new(
        row: &Row,
        did: &Digest,
        gid: &Digest,
        pk: &[u8],
        low: Vec<SignedPoly>,
        images: Vec<Vec<Poly>>,
    ) -> Result<Box<Self>, Abort> {
        let mut rho = [0; 32];
        rho.copy_from_slice(&pk[..32]);
        let a = matrix(row.set, &rho)?;
        let tr = mldsa::hash::tr(pk);
        #[cfg(feature = "trial-rows")]
        let (a, tr) = crate::hooks::struck_first(a, tr);
        let public = match PublicKey::with_matrix(row.set, pk, &a, &tr) {
            Some(key) => key,
            None => return Err(Abort::Nobody),
        };
        let seal = again(black_box(row), black_box(did), black_box(pk), black_box(&low))?;
        let g = Box::new(Self {
            did: *did,
            gid: *gid,
            a1: column(&a, 1),
            a: *a,
            pk: pk.to_vec(),
            tr,
            low,
            images,
            public,
            wide: Grid::coarse(&row.wide()),
            coarse: Grid::coarse(row),
            fine: Grid::fine(row),
            first: Planes::new((1 << 40, row.b1), row.l1()),
            tables: Tables::new(),
            admit: Admit::new(row),
            moves: pick::moves(row.listed),
            row: row.clone(),
            seal,
        });
        #[cfg(feature = "trial-rows")]
        let g = crate::hooks::struck(g);
        if g.sound() { Ok(g) } else { Err(Abort::Fault) }
    }
    /// Shown: a sum over the matrix, its column 1, tr, did, the public key, t0 and the candidates in memory.
    fn shown(&self) -> u64 {
        let sum = fold_matrix(&self.a, &self.a1);
        fold_names(sum, &self.tr, &self.did, &self.pk, &self.low, &self.moves)
    }
    /// Whether shown comes out on memory as the seal.
    pub(crate) fn sound(&self) -> bool {
        self.a.k <= 8 && self.a.l <= 7 && self.shown() == self.seal
    }
    /// The public key, in the encoding of FIPS 204.
    pub fn public_key(&self) -> &[u8] {
        &self.pk
    }
    /// The name of the key.
    pub fn gid(&self) -> &Digest {
        &self.gid
    }
    /// The name of the description.
    pub fn description_id(&self) -> &Digest {
        &self.did
    }
    /// The parameters.
    pub fn row(&self) -> &Row {
        &self.row
    }
}

//! A commitment to polynomials that opens their values at a few points of the field, after SmallWood [Feneuil and
//! Rivain, ePrint 2025/1085]: the coefficients of each polynomial fill a matrix whose rows are committed as the
//! rows of a linear-map vector commitment, which commits each row as a polynomial of low degree by a
//! degree-enforcing commitment (DECS): a Merkle tree over its values on a large coset, and a random combination of
//! the rows, masked by a random polynomial and sent in full.
//!
//! Sizes, for a batch with lp points of evaluation, layers of mu + lp rows, beta layers and queries q:
//! - a polynomial of degree d takes nu = ceil((d + 1 - lp) / mu) columns, and the columns of all polynomials are
//!   stacked in beta layers of nc columns, so the vector commitment has nr = beta (mu + lp) rows of nc entries;
//! - each row of the vector commitment is a polynomial of degree nc + q - 1, which takes q random values;
//! - the degree test sends eta polynomials of that degree.

use crate::field::{Fp, GENERATOR, batch_inverse};
use crate::hash::{
    Digest, Hasher, Tree, absorb_elements, root_from, sample_fp, sample_fps, sample_rows, wanted,
};
use crate::poly::{Interp, coset_evals, dot, eval, scaled, small_points};
use mldsa::keccak::Stream;
use zeroize::{Zeroize, Zeroizing};

/// The layout of one batch of polynomials.
pub struct Shape {
    /// Points of evaluation, which is also the count of random rows in each layer.
    pub lp: usize,
    /// Coefficients in one column of a polynomial's matrix.
    pub mu: usize,
    /// Layers of the stacked matrix.
    pub beta: usize,
    /// Degree bound of each polynomial.
    pub degs: Vec<usize>,
    /// Columns of each polynomial's matrix.
    pub cols: Vec<usize>,
    /// The first column of each polynomial in the matrix of all columns.
    pub first: Vec<usize>,
    /// Columns in all.
    pub nu: usize,
    /// Columns of a layer, the length of a row of the vector commitment.
    pub nc: usize,
    /// Rows of the vector commitment.
    pub nr: usize,
    /// Opened positions of the large coset.
    pub queries: usize,
    /// Polynomials of the degree test.
    pub eta: usize,
    /// The large coset has 2^log_n points.
    pub log_n: u32,
    /// Interpolation on the points 1 to nc + queries: rows on the first nc, random values on the rest.
    pub lvcs: Interp,
}

impl Shape {
    /// The layout for polynomials of the given degree bounds.
    pub fn new(
        degs: &[usize],
        mu: usize,
        beta: usize,
        lp: usize,
        queries: usize,
        eta: usize,
        log_n: u32,
    ) -> Shape {
        assert!(lp <= mu && beta >= 1);
        let mut cols = Vec::with_capacity(degs.len());
        let mut first = Vec::with_capacity(degs.len());
        let mut nu = 0;
        for j in 0..degs.len() {
            let d = degs[j];
            let c = (d + 1).saturating_sub(lp).max(1).div_ceil(mu);
            // A polynomial in one column must fill it, or the verifier's formula takes negative powers and the
            // degree bound fails.
            assert!(c > 1 || d + 1 == mu + lp);
            first.push(nu);
            cols.push(c);
            nu += c;
        }
        let nc = nu.div_ceil(beta);
        let nr = beta * (mu + lp);
        let lvcs = Interp::new(small_points(0, nc + queries));
        Shape { lp, mu, beta, degs: degs.to_vec(), cols, first, nu, nc, nr, queries, eta, log_n, lvcs }
    }

    /// The offset of polynomial j's last column below its top row, which makes room for exactly d + 1 coefficients.
    fn shift(&self, j: usize) -> usize {
        self.mu * self.cols[j] + self.lp - (self.degs[j] + 1)
    }

    /// The exponent of position p: positions are ordered so that the 2^CAP positions under one node of the cap,
    /// from j 2^CAP on, are the coset shift w^j Z of the subgroup Z of order 2^CAP, where w has order 2^log_n.
    pub fn exponent(&self, p: usize) -> usize {
        let (size, n) = (1usize << CAP.min(self.log_n), 1usize << self.log_n);
        (p % size) * (n / size) + p / size
    }

    /// The point of position p of the large coset.
    pub fn point(&self, p: usize) -> Fp {
        domain_shift() * Fp::root_of_unity(1 << self.log_n).pow(self.exponent(p) as u64)
    }

    /// Field elements in the degree test.
    pub fn test_len(&self) -> usize {
        self.eta * (self.nc + self.queries)
    }

    /// Field elements sent for each opened position: the top mu rows of each layer.
    pub fn column_len(&self) -> usize {
        self.beta * self.mu
    }
}

/// The shift of the large coset: 7^1000003. Its cosets of the subgroups of order 2^10 to 2^17 hold none of the
/// numbers 1 to 4096, where the rows of the vector commitment are interpolated (a test checks this), so no opened
/// position meets a point of interpolation. The coset of 7 itself would hold 7.
pub fn domain_shift() -> Fp {
    Fp::new(GENERATOR).pow(1_000_003)
}

/// The hashes of a batch.
pub struct Hashers {
    /// Leaves of the tree.
    pub leaf: Hasher,
    /// Nodes of the tree.
    pub node: Hasher,
    /// Bytes of the salt of a leaf.
    pub salt: usize,
}

/// A committed batch, as the prover keeps it.
pub struct Batch {
    /// The rows of the vector commitment, nr rows of nc entries.
    matrix: Vec<Vec<Fp>>,
    /// The random values of each row.
    extra: Vec<Vec<Fp>>,
    /// The rows as polynomials, then the masks of the degree test.
    polys: Vec<Vec<Fp>>,
    /// The values at each position of the coset, nr + eta of them for each, unless the batch stands on a cap.
    table: Vec<Fp>,
    salts: Vec<u8>,
    /// The whole tree, or the nodes at the cap's height.
    tree: Nodes,
    /// The Merkle root.
    pub root: Digest,
    /// The polynomials of the degree test, once the challenge is known.
    pub test: Vec<Fp>,
}

impl Drop for Batch {
    fn drop(&mut self) {
        self.matrix.zeroize();
        self.extra.zeroize();
        self.polys.zeroize();
        self.table.zeroize();
        self.salts.zeroize();
        self.test.zeroize();
        self.root.zeroize();
    }
}

/// The nodes that a batch keeps.
enum Nodes {
    /// Every node.
    Whole(Tree),
    /// The nodes at height CAP, from which the rest above is rebuilt; the subtrees below are rebuilt from the
    /// polynomials for the positions that are opened.
    Cap(Vec<Digest>),
}

#[cfg(not(lean))]
impl Drop for Nodes {
    fn drop(&mut self) {
        if let Nodes::Cap(cap) = self {
            crate::hash::wipe(cap);
        }
    }
}

/// The height of a cap: 2^5 leaves under each of its nodes.
pub const CAP: u32 = 5;

/// Coefficient i, which is zero past the end.
fn coefficient(a: &[Fp], i: usize) -> Fp {
    if i < a.len() { a[i] } else { Fp::ZERO }
}

/// The matrix of polynomial j (mu + lp rows, cols[j] columns), with its random values drawn from coins.
fn poly_matrix(sh: &Shape, j: usize, a: &[Fp], coins: &mut Stream) -> Vec<Vec<Fp>> {
    let (mu, lp, nuj) = (sh.mu, sh.lp, sh.cols[j]);
    let delta = sh.shift(j);
    let mut m = vec![vec![Fp::ZERO; nuj]; mu + lp];
    for c in 0..nuj {
        if c + 1 < nuj {
            for r in 0..mu {
                m[r][c] = coefficient(a, c * mu + r);
            }
        } else {
            for r in delta..mu + lp {
                m[r][c] = coefficient(a, c * mu + r - delta);
            }
        }
    }
    for c in 1..nuj {
        for i in 0..lp {
            let x = sample_fp(coins);
            m[mu + i][c - 1] += x;
            if c + 1 < nuj {
                m[i][c] -= x;
            } else {
                m[delta + i][c] -= x;
            }
        }
    }
    m
}

/// Commits to polynomials, up to the Merkle root. Their coefficient vectors may be shorter than their degree bounds.
pub fn commit(sh: &Shape, polys: &[Vec<Fp>], coins: &mut Stream, h: &Hashers) -> Batch {
    let mut batch = drawn(sh, polys, coins, h);
    let (n, width) = (1usize << sh.log_n, sh.nr + sh.eta);
    batch.table = vec![Fp::ZERO; n * width];
    let shift = domain_shift();
    let order: Vec<usize> = (0..n).map(|p| sh.exponent(p)).collect();
    for i in 0..width {
        let ev = Zeroizing::new(coset_evals(&batch.polys[i], n, shift));
        for p in 0..n {
            batch.table[p * width + i] = ev[order[p]];
        }
    }
    let mut leaves = Vec::with_capacity(n);
    for p in 0..n {
        let salt = &batch.salts[p * h.salt..(p + 1) * h.salt];
        leaves.push(leaf(h, p, &batch.table[p * width..(p + 1) * width], salt));
    }
    let tree = Tree::build(leaves, &h.node);
    batch.root = tree.root();
    batch.tree = Nodes::Whole(tree);
    batch
}

/// As commit, but from the nodes of a cap that an earlier commit gave, with no evaluation on the whole coset. Gives
/// None if the cap has the wrong length. The cap is wiped with the batch, or at this refusal.
pub fn commit_from_cap(
    sh: &Shape,
    polys: &[Vec<Fp>],
    coins: &mut Stream,
    h: &Hashers,
    cap: Vec<Digest>,
) -> Option<Batch> {
    if cap.len() != 1 << sh.log_n.saturating_sub(CAP) || sh.log_n < CAP {
        #[cfg(not(lean))]
        drop(Nodes::Cap(cap));
        return None;
    }
    let mut batch = drawn(sh, polys, coins, h);
    batch.root = Tree::build(cap.clone(), &h.node).root();
    batch.tree = Nodes::Cap(cap);
    Some(batch)
}

/// The matrix of all columns, in its layers.
fn stacked(sh: &Shape, polys: &[Vec<Fp>], coins: &mut Stream) -> Vec<Vec<Fp>> {
    let (nc, layer) = (sh.nc, sh.mu + sh.lp);
    let mut matrix = vec![vec![Fp::ZERO; nc]; sh.nr];
    for j in 0..polys.len() {
        assert!(polys[j].len() <= sh.degs[j] + 1);
        let m = Zeroizing::new(poly_matrix(sh, j, &polys[j], coins));
        for c in 0..sh.cols[j] {
            let g = sh.first[j] + c;
            let (k, col) = (g / nc, g % nc);
            for r in 0..layer {
                matrix[k * layer + r][col] = m[r][c];
            }
        }
    }
    matrix
}

/// A batch with all its draws, and with no tree yet.
fn drawn(sh: &Shape, polys: &[Vec<Fp>], coins: &mut Stream, h: &Hashers) -> Batch {
    assert!(polys.len() == sh.degs.len());
    let (nc, nr, q) = (sh.nc, sh.nr, sh.queries);
    let matrix = stacked(sh, polys, coins);
    let mut extra = Vec::with_capacity(nr);
    let mut rows = Vec::with_capacity(nr + sh.eta);
    for i in 0..nr {
        let e = sample_fps(coins, q);
        let mut values = Zeroizing::new(Vec::with_capacity(nc + q));
        values.extend_from_slice(&matrix[i]);
        values.extend_from_slice(&e);
        rows.push(sh.lvcs.coeffs(&values));
        extra.push(e);
    }
    for _ in 0..sh.eta {
        rows.push(sample_fps(coins, nc + q));
    }
    let mut salts = vec![0u8; (1usize << sh.log_n) * h.salt];
    coins.squeeze(&mut salts);
    let (table, tree, test) = (Vec::new(), Nodes::Cap(Vec::new()), Vec::new());
    Batch { matrix, extra, polys: rows, table, salts, tree, root: [0; 64], test }
}

/// The sum of the weights times the entries of a column, in the rows from first on.
fn weighed(rows: &[Vec<Fp>], first: usize, column: usize, weights: &[Fp]) -> Fp {
    let mut acc = Fp::ZERO;
    for r in 0..weights.len() {
        acc += weights[r] * rows[first + r][column];
    }
    acc
}

/// Appends this sum for the first count columns, counted through layers of this width.
fn add_weighed(out: &mut Vec<Fp>, rows: &[Vec<Fp>], count: usize, width: usize, weights: &[Fp]) {
    for g in 0..count {
        out.push(weighed(rows, g / width * weights.len(), g % width, weights));
    }
}

/// The place of j in the list, or its length.
fn place_of(list: &[usize], j: usize) -> usize {
    let mut at = 0;
    while at < list.len() && list[at] != j {
        at += 1;
    }
    at
}

/// The values of a polynomial at the points c zeta^i, for a root zeta of order size: it is folded modulo
/// X^size - c^size and then transformed.
fn on_coset(poly: &[Fp], c: Fp, zeta: Fp, size: usize) -> Zeroizing<Vec<Fp>> {
    let (mut folded, mut ck) = (Zeroizing::new(vec![Fp::ZERO; size]), Fp::ONE);
    for e in 0..poly.len() {
        folded[e % size] += poly[e] * ck;
        ck *= c;
    }
    crate::poly::ntt(&mut folded, zeta);
    folded
}

/// The digest of a leaf: its position, its values and its salt.
fn leaf(h: &Hashers, p: usize, values: &[Fp], salt: &[u8]) -> Digest {
    let mut x = h.leaf.start();
    x.absorb(&(p as u32).to_le_bytes());
    absorb_elements(&mut x, values);
    x.absorb(salt);
    h.leaf.end(x)
}

/// The challenge of the degree test: eta rows of nr uniform elements.
pub fn test_challenge(sh: &Shape, s: &mut Stream) -> Vec<Vec<Fp>> {
    sample_rows(s, sh.eta, sh.nr)
}

impl Batch {
    /// Computes the polynomials of the degree test: each mask plus its combination of the rows.
    pub fn set_test(&mut self, sh: &Shape, gamma: &[Vec<Fp>]) {
        let len = sh.nc + sh.queries;
        let mut test = Vec::with_capacity(sh.eta * len);
        for k in 0..sh.eta {
            let mut r = self.polys[sh.nr + k].clone();
            for i in 0..sh.nr {
                let g = gamma[k][i];
                for t in 0..len {
                    r[t] += g * self.polys[i][t];
                }
            }
            test.extend_from_slice(&r);
            r.zeroize();
        }
        self.test = test;
    }

    /// The combinations of the layers at each point: for point e and layer k, the sum over r of e^r times row r of
    /// layer k. Gives the nu meaningful entries for each point, then the beta q masked entries for each point.
    pub fn evals(&self, sh: &Shape, points: &[Fp]) -> (Vec<Fp>, Vec<Fp>) {
        let layer = sh.mu + sh.lp;
        let mut v = Vec::with_capacity(points.len() * sh.nu);
        let mut vbar = Vec::with_capacity(points.len() * sh.beta * sh.queries);
        for i in 0..points.len() {
            let pw = powers(points[i], 0, layer);
            add_weighed(&mut v, &self.matrix, sh.nu, sh.nc, &pw);
            add_weighed(&mut vbar, &self.extra, sh.beta * sh.queries, sh.queries, &pw);
        }
        (v, vbar)
    }

    /// The nodes at the cap's height, which a party may keep to commit again with commit_from_cap. The caller wipes
    /// this copy.
    pub fn cap(&self) -> Vec<Digest> {
        match &self.tree {
            Nodes::Whole(t) => t.level(CAP as usize).to_vec(),
            Nodes::Cap(c) => c.clone(),
        }
    }

    /// The values of the rows and masks at position p.
    fn values_at(&self, sh: &Shape, p: usize) -> Vec<Fp> {
        let width = sh.nr + sh.eta;
        if !self.table.is_empty() {
            return self.table[p * width..(p + 1) * width].to_vec();
        }
        let (x, mut out) = (sh.point(p), Vec::with_capacity(self.polys.len()));
        for i in 0..self.polys.len() {
            out.push(eval(&self.polys[i], x));
        }
        out
    }

    /// The subtree under node j of the cap, rebuilt from the polynomials.
    fn subtree(&self, sh: &Shape, j: usize, h: &Hashers) -> Tree {
        let size = 1usize << CAP;
        let (c, zeta) = (sh.point(j * size), Fp::root_of_unity(size));
        let mut values = Zeroizing::new(vec![vec![Fp::ZERO; self.polys.len()]; size]);
        for k in 0..self.polys.len() {
            let folded = on_coset(&self.polys[k], c, zeta, size);
            for i in 0..size {
                values[i][k] = folded[i];
            }
        }
        let mut leaves = Vec::with_capacity(size);
        for i in 0..size {
            let q = j * size + i;
            leaves.push(leaf(h, q, &values[i], &self.salts[q * h.salt..(q + 1) * h.salt]));
        }
        Tree::build(leaves, &h.node)
    }

    /// The nodes of an opening, from each subtree under the cap that holds an opened position and the levels above.
    fn under_cap(&self, sh: &Shape, cap: &[Digest], positions: &[usize], h: &Hashers) -> Vec<Digest> {
        let (mut heads, mut subs, height) = (Vec::new(), Vec::new(), CAP as usize);
        for n in 0..positions.len() {
            let j = positions[n] >> CAP;
            if place_of(&heads, j) == heads.len() {
                heads.push(j);
                subs.push(self.subtree(sh, j, h));
            }
        }
        let (upper, wanted) = (Tree::build(cap.to_vec(), &h.node), wanted(positions, sh.log_n));
        let mut out = Vec::with_capacity(wanted.len());
        for n in 0..wanted.len() {
            let (level, i) = wanted[n];
            if level < height {
                let j = i >> (height - level);
                out.push(subs[place_of(&heads, j)].level(level)[i - (j << (height - level))]);
            } else {
                out.push(upper.level(level - height)[i]);
            }
        }
        out
    }

    /// The opening at sorted positions: the top mu rows of each layer, the salts and the Merkle nodes.
    pub fn open(&self, sh: &Shape, positions: &[usize], h: &Hashers) -> (Vec<Fp>, Vec<u8>, Vec<Digest>) {
        let layer = sh.mu + sh.lp;
        let mut cols = Vec::with_capacity(positions.len() * sh.beta * sh.mu);
        let mut salts = Vec::with_capacity(positions.len() * h.salt);
        for n in 0..positions.len() {
            let p = positions[n];
            let mut v = self.values_at(sh, p);
            for k in 0..sh.beta {
                for r in 0..sh.mu {
                    cols.push(v[k * layer + r]);
                }
            }
            v.zeroize();
            salts.extend_from_slice(&self.salts[p * h.salt..(p + 1) * h.salt]);
        }
        let nodes = match &self.tree {
            Nodes::Whole(t) => t.open(positions),
            Nodes::Cap(cap) => self.under_cap(sh, cap, positions, h),
        };
        (cols, salts, nodes)
    }
}

#[cfg(feature = "lab")]
impl Batch {
    /// For a cheating prover: takes the entries and salts of the other batch at odd positions, and rebuilds the tree.
    pub fn splice_odd(&mut self, sh: &Shape, other: &Batch, h: &Hashers) {
        let width = sh.nr + sh.eta;
        let n = 1usize << sh.log_n;
        let mut leaves = Vec::with_capacity(n);
        for p in 0..n {
            if p % 2 == 1 {
                self.table[p * width..(p + 1) * width]
                    .copy_from_slice(&other.table[p * width..(p + 1) * width]);
                self.salts[p * h.salt..(p + 1) * h.salt]
                    .copy_from_slice(&other.salts[p * h.salt..(p + 1) * h.salt]);
            }
            leaves.push(leaf(
                h,
                p,
                &self.table[p * width..(p + 1) * width],
                &self.salts[p * h.salt..(p + 1) * h.salt],
            ));
        }
        let tree = Tree::build(leaves, &h.node);
        self.root = tree.root();
        self.tree = Nodes::Whole(tree);
    }

    /// For a cheating prover that knows the challenge early: changes the masks, so that the degree test under gamma
    /// is the given one. The tree is left as it was, for splice_odd to read the new values.
    pub fn fit_test(&mut self, sh: &Shape, gamma: &[Vec<Fp>], test: &[Fp]) {
        self.set_test(sh, gamma);
        let (len, width, n) = (sh.nc + sh.queries, sh.nr + sh.eta, 1usize << sh.log_n);
        for k in 0..sh.eta {
            for t in 0..len {
                self.polys[sh.nr + k][t] += test[k * len + t] - self.test[k * len + t];
            }
            let values = coset_evals(&self.polys[sh.nr + k], n, domain_shift());
            for p in 0..n {
                self.table[p * width + sh.nr + k] = values[sh.exponent(p)];
            }
        }
        self.set_test(sh, gamma);
    }
}

/// What a verifier reads of a batch.
pub struct View<'a> {
    /// The Merkle root.
    pub root: &'a Digest,
    /// The polynomials of the degree test, eta times nc + q coefficients.
    pub test: &'a [Fp],
    /// The evaluations, as Batch::evals gives them.
    pub v: &'a [Fp],
    /// The masked evaluations.
    pub vbar: &'a [Fp],
    /// The opened entries, column_len for each position.
    pub cols: &'a [Fp],
    /// The salts.
    pub salts: &'a [u8],
    /// The Merkle nodes.
    pub nodes: &'a [Digest],
}

/// The identity matrix.
fn identity(n: usize) -> Vec<Vec<Fp>> {
    let mut m = Vec::with_capacity(n);
    for i in 0..n {
        let mut row = vec![Fp::ZERO; n];
        row[i] = Fp::ONE;
        m.push(row);
    }
    m
}

/// The first row from c on whose entry in column c is not zero, or the number of rows.
fn pivot(a: &[Vec<Fp>], c: usize) -> usize {
    let mut r = c;
    while r < a.len() && a[r][c] == Fp::ZERO {
        r += 1;
    }
    r
}

/// The row a less f times the row b.
fn less(a: &[Fp], f: Fp, b: &[Fp]) -> Vec<Fp> {
    let mut out = Vec::with_capacity(a.len());
    for t in 0..a.len() {
        out.push(a[t] - f * b[t]);
    }
    out
}

/// The matrix m with top as its row c, and each other row i less a[i][c] times top.
fn cleared(m: &[Vec<Fp>], a: &[Vec<Fp>], c: usize, top: &[Fp]) -> Vec<Vec<Fp>> {
    let mut out = Vec::with_capacity(m.len());
    for i in 0..m.len() {
        out.push(if i == c { top.to_vec() } else { less(&m[i], a[i][c], top) });
    }
    out
}

/// A matrix, by rows.
type Matrix = Vec<Vec<Fp>>;

/// One step of the elimination, on both matrices: row r moves to place c, and column c of a becomes a unit vector.
fn eliminate(mut a: Matrix, mut inv: Matrix, c: usize, r: usize) -> (Matrix, Matrix) {
    a.swap(c, r);
    inv.swap(c, r);
    let s = a[c][c].inverse();
    (cleared(&a, &a, c, &scaled(&a[c], s)), cleared(&inv, &a, c, &scaled(&inv[c], s)))
}

/// Inverts a square matrix, or gives None if it is singular.
pub fn invert(m: &[Vec<Fp>]) -> Option<Vec<Vec<Fp>>> {
    let n = m.len();
    let mut a = m.to_vec();
    let mut inv = identity(n);
    let mut regular = true;
    for c in 0..n {
        let r = pivot(&a, c);
        if r < n {
            (a, inv) = eliminate(a, inv, c, r);
        } else {
            regular = false;
        }
    }
    if regular { Some(inv) } else { None }
}

/// The n powers of e from e^from on.
fn powers(e: Fp, from: usize, n: usize) -> Vec<Fp> {
    let mut row = Vec::with_capacity(n);
    let mut t = e.pow(from as u64);
    for _ in 0..n {
        row.push(t);
        t *= e;
    }
    row
}

/// The matrix with entries e_i^(from + j), for j below n.
fn power_rows(points: &[Fp], from: usize, n: usize) -> Matrix {
    let mut m = Vec::with_capacity(points.len());
    for i in 0..points.len() {
        m.push(powers(points[i], from, n));
    }
    m
}

/// The value, at the position with weights w, of the combination of layer k that was sent for point i.
fn combined(sh: &Shape, v: &[Fp], vbar: &[Fp], w: &[Fp], i: usize, k: usize) -> Fp {
    let mut qx = Fp::ZERO;
    for c in 0..sh.nc {
        let g = k * sh.nc + c;
        if g < sh.nu {
            qx += w[c] * v[i * sh.nu + g];
        }
    }
    let at = (i * sh.beta + k) * sh.queries;
    qx + dot(&w[sh.nc..], &vbar[at..], sh.queries)
}

/// The hidden rows of layer k at one position, from its top rows. They solve lp equations whose matrix has the
/// inverse vinv.
#[allow(clippy::too_many_arguments)]
fn hidden(
    sh: &Shape,
    v: &[Fp],
    vbar: &[Fp],
    points: &[Fp],
    vinv: &[Vec<Fp>],
    w: &[Fp],
    top: &[Fp],
    k: usize,
) -> Vec<Fp> {
    // For each point e, the value at x of the interpolated combination, less the part of the top rows.
    let mut rhs = Vec::with_capacity(sh.lp);
    for i in 0..sh.lp {
        rhs.push(combined(sh, v, vbar, w, i, k) - eval(top, points[i]));
    }
    let mut rows = Vec::with_capacity(sh.lp);
    for j in 0..sh.lp {
        rows.push(dot(&vinv[j], &rhs, sh.lp));
    }
    rows
}

/// The values of all rows at the point x of the coset, from the entries that were opened there.
fn rows_at(
    sh: &Shape,
    v: &[Fp],
    vbar: &[Fp],
    points: &[Fp],
    vinv: &[Vec<Fp>],
    cols: &[Fp],
    x: Fp,
) -> Vec<Fp> {
    let w = sh.lvcs.weights(x);
    let mut rows = Vec::with_capacity(sh.nr + sh.eta);
    for k in 0..sh.beta {
        let top = &cols[k * sh.mu..(k + 1) * sh.mu];
        rows.extend_from_slice(top);
        rows.extend_from_slice(&hidden(sh, v, vbar, points, vinv, &w, top, k));
    }
    rows
}

/// Appends the values at x of the masks of the degree test.
fn add_masks(sh: &Shape, test: &[Fp], gamma: &[Vec<Fp>], x: Fp, values: &mut Vec<Fp>) {
    let len = sh.nc + sh.queries;
    for k in 0..sh.eta {
        let m = eval(&test[k * len..(k + 1) * len], x) - dot(&gamma[k], values, sh.nr);
        values.push(m);
    }
}

/// The digests of the opened leaves.
#[allow(clippy::too_many_arguments)]
fn leaves(
    sh: &Shape,
    test: &[Fp],
    v: &[Fp],
    vbar: &[Fp],
    cols: &[Fp],
    salts: &[u8],
    gamma: &[Vec<Fp>],
    points: &[Fp],
    vinv: &[Vec<Fp>],
    positions: &[usize],
    h: &Hashers,
) -> Vec<Digest> {
    let width = sh.column_len();
    let mut out = Vec::with_capacity(positions.len());
    for n in 0..positions.len() {
        let x = sh.point(positions[n]);
        let mut all = rows_at(sh, v, vbar, points, vinv, &cols[n * width..(n + 1) * width], x);
        add_masks(sh, test, gamma, x, &mut all);
        out.push(leaf(h, positions[n], &all, &salts[n * h.salt..(n + 1) * h.salt]));
    }
    out
}

/// The value of polynomial j at point i, from the evaluations of its columns. em is e^mu, and inv is 1 / e.
fn value(sh: &Shape, v: &[Fp], i: usize, j: usize, em: Fp, inv: Fp) -> Fp {
    let at = i * sh.nu + sh.first[j];
    let last = sh.cols[j] - 1;
    let down = inv.pow(sh.shift(j) as u64);
    eval(&v[at..at + last], em) + v[at + last] * em.pow(last as u64) * down
}

/// The values of the polynomials at each point, from the evaluations.
fn values(sh: &Shape, v: &[Fp], points: &[Fp]) -> Vec<Fp> {
    let mut out = Vec::with_capacity(points.len() * sh.degs.len());
    let mut inv = points.to_vec();
    batch_inverse(&mut inv);
    for i in 0..points.len() {
        let em = points[i].pow(sh.mu as u64);
        for j in 0..sh.degs.len() {
            out.push(value(sh, v, i, j, em, inv[i]));
        }
    }
    out
}

/// Checks a batch at the points and positions, and gives the value of each committed polynomial at each point
/// (point-major), or None. The caller has checked all lengths.
pub fn check(
    sh: &Shape,
    view: &View,
    gamma: &[Vec<Fp>],
    points: &[Fp],
    positions: &[usize],
    h: &Hashers,
) -> Option<Vec<Fp>> {
    // The hidden rows of a layer solve lp equations whose matrix has entries e_i^(mu + j).
    let vinv = invert(&power_rows(points, sh.mu, sh.lp))?;
    let (test, v, vbar) = (view.test, view.v, view.vbar);
    let leaves = leaves(sh, test, v, vbar, view.cols, view.salts, gamma, points, &vinv, positions, h);
    let root = root_from(positions, &leaves, view.nodes, sh.log_n, &h.node)?;
    if root[..h.node.out] != view.root[..h.node.out] {
        return None;
    }
    Some(values(sh, view.v, points))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cosets_miss_the_points_of_interpolation() {
        let g = domain_shift();
        for log_n in 10..=17u32 {
            let n = 1u64 << log_n;
            let gn = g.pow(n);
            assert_ne!(gn, Fp::ONE);
            for x in 1..=4096u64 {
                assert_ne!(Fp::new(x).pow(n), gn, "{x} lies in the coset of order 2^{log_n}");
            }
        }
    }
}

//! Public choice of the challenge from the opened sum of cells, in integers so that every party and the coordinator get
//! the same pick. Among 4,096 public offsets u = (+-X^e, X^b, 0, ...), where a centred row puts y_b +- X^e v0
//! first (SteerC), it takes the first of least score, by how close W + A u lies to the edges of intervals of
//! HighBits; it then moves up to six coefficients nearest an edge, which gives 64 strings w1. Among their challenges it
//! keeps the admissible ones (proofs/glaze.md, step 7), and picks the one with the fewest expected hints, or the first
//! admissible one when the four low bits of the first opened cell are zero.
use crate::centred::File;
use crate::fips;
use crate::params::Format;
use crate::params::Q;
use crate::ring;
use mldsa::ring::Poly;

const GAMMA2: i64 = (Q - 1) / 32;

/// A challenge is admissible if the spread of |c(zeta)|^2 over the roots is at most the format's bound (44.76 at
/// ML-DSA-65, 54.9 at ML-DSA-87): with u = c c*, whose constant coefficient is tau, that is 100^2 (sum u_i^2 - tau^2)
/// <= (100 spread)^2. Exact.
pub fn admissible(format: Format, c: &ring::Int) -> bool {
    let tau = format.tau() as i128;
    let spread = format.spread_hundredths() as i128;
    let u = ring::mul_sparse(c, &ring::adjoint_int(c));
    let mut s: i128 = 0;
    for i in 0..ring::N {
        s += (u[i] * u[i]) as i128;
    }
    let var = s - tau * tau;
    10_000 * var <= spread * spread
}

/// What steering picks for an attempt. No byte of it is unset, so none takes a secret of a dead frame to the heap.
pub struct Pick {
    /// The offset u = (X^e for e < 256 or -X^(e - 256), X^b, 0, ..., 0), added to the summed response: (e, b).
    pub offset: (usize, usize),
    /// The first polynomial of the offset on a centred row, in place of +-X^e.
    pub first: Option<Box<ring::Int>>,
    /// w1.
    pub w1: Vec<Poly>,
    /// The commitment hash.
    pub c_tilde: [u8; 64],
    /// The challenge.
    pub c: ring::Int,
}

/// The 16-bit phase of a value mod q.
pub(crate) fn phase(x: i64) -> u16 {
    (((x << 16) + Q / 2) / Q) as u16
}

fn coarse(v: u16) -> u8 {
    (v.wrapping_add(8) >> 4) as u8
}

fn wide(p: &Poly) -> ring::Int {
    let mut out = [0i64; 256];
    for i in 0..256 {
        out[i] = p[i] as i64;
    }
    out
}

/// Coefficient i of X^e a, for e below 256.
fn turned(a: &ring::Int, e: usize, i: usize) -> i64 {
    if i >= e { a[i - e] } else { -a[i + 256 - e] }
}

/// A_0 y mod q, from the first column of A as transforms.
fn image(first: &[Poly], y: &[i32; 256]) -> Vec<Poly> {
    let mut hat = [0u32; 256];
    for i in 0..256 {
        hat[i] = mldsa::ring::reduce_signed(y[i] as i64);
    }
    mldsa::ring::ntt(&mut hat);
    let mut out = Vec::with_capacity(first.len());
    for r in 0..first.len() {
        let mut p = mldsa::ring::product(&first[r], &hat);
        mldsa::ring::intt(&mut p);
        out.push(p);
    }
    out
}

/// The tables of one key: the phases of the first two columns of A, each row laid out as (-a, a, -a) so that the
/// product with X^e is the slice starting at 256 - e, and t0 as integers.
pub struct Table {
    /// The verifier's format.
    format: Format,
    /// The width of a cell of the commitment.
    cell: i64,
    coarse_pos: Vec<[u8; 768]>,
    coarse_neg: Vec<[u8; 768]>,
    second: Vec<[u16; 768]>,
    cols: [Vec<[i64; 256]>; 2],
    pub(crate) t0: Vec<[i64; 256]>,
    /// The reach of the score for offsets, and of the score for hints, on the scale of a coefficient mod q.
    reach: (i64, i64),
    /// On a centred row: the file and the first column of A as transforms. The tables above then hold A_0 v0 in place
    /// of A_0. In a box, None leaves no byte unset.
    centred: Option<Box<(File, Vec<Poly>)>>,
}

/// Entry (r, s) of A in coefficient form, as integers in [0, q).
fn entry(a: &mldsa::ring::Matrix, r: usize, s: usize) -> [i64; 256] {
    let mut p = a.rows[r][s];
    mldsa::ring::intt(&mut p);
    let mut out = [0i64; 256];
    for i in 0..256 {
        out[i] = p[i] as i64;
    }
    out
}

impl Table {
    /// For the public key, the total deviation of the second part of the summed nonce, and the width of a cell.
    pub fn new(p: &fips::Public, hidden: i64, cell: i64) -> Table {
        Table::build(p, hidden, cell, None)
    }

    /// The same for a centred row, with the tables of its file.
    pub fn centred(p: &fips::Public, hidden: i64, cell: i64, file: File) -> Table {
        let mut first = Vec::with_capacity(p.format.k());
        for r in 0..p.format.k() {
            first.push(p.a.rows[r][0]);
        }
        Table::build(p, hidden, cell, Some(Box::new((file, first))))
    }

    /// Puts other values in the place of t0, as the trials of the test of a file do.
    pub(crate) fn set_t0(&mut self, t0: Vec<[i64; 256]>) {
        self.t0 = t0;
    }

    fn build(p: &fips::Public, hidden: i64, cell: i64, centred: Option<Box<(File, Vec<Poly>)>>) -> Table {
        let k = p.format.k();
        let moved = match &centred {
            Some(both) => {
                let (file, first) = &**both;
                image(first, file.v0())
            }
            None => Vec::new(),
        };
        let mut coarse_pos = Vec::with_capacity(k);
        let mut coarse_neg = Vec::with_capacity(k);
        let mut second = Vec::with_capacity(k);
        let mut cols = [Vec::with_capacity(k), Vec::with_capacity(k)];
        for r in 0..k {
            for s in 0..2 {
                let a = if s == 0 && !moved.is_empty() { wide(&moved[r]) } else { entry(&p.a, r, s) };
                let mut row = [0u16; 768];
                for i in 0..256 {
                    let ph = phase(a[i]);
                    row[i] = 0u16.wrapping_sub(ph);
                    row[256 + i] = ph;
                    row[512 + i] = 0u16.wrapping_sub(ph);
                }
                if s == 0 {
                    let mut pos = [0u8; 768];
                    let mut neg = [0u8; 768];
                    for i in 0..768 {
                        pos[i] = coarse(row[i]);
                        neg[i] = coarse(0u16.wrapping_sub(row[i]));
                    }
                    coarse_pos.push(pos);
                    coarse_neg.push(neg);
                } else {
                    second.push(row)
                }
                cols[s].push(a);
            }
        }
        let t0 = p.t0.clone();
        // The low part that the signature sees also holds c t0, of variance tau 2^26 / 12 per coefficient.
        let tau = p.format.tau() as i128;
        let w = (hidden as i128 * hidden as i128 + tau * (1i128 << 26) / 12) as u128;
        let wid = w.isqrt() as i64;
        Table {
            format: p.format,
            cell,
            coarse_pos,
            coarse_neg,
            second,
            cols,
            t0,
            reach: (wid * 24 / 10, hidden * 24 / 10),
            centred,
        }
    }

    /// The first offset of least score, on coarse phases: for each row, c1 = coarse(phase(W) + phase(X^b A_1) + 2048)
    /// and c0 = coarse(s_e phase(X^(e mod 256) A_0)) with coarse(v) = ((v + 8) >> 4) mod 256; then u = c1 + c0 mod 256 is
    /// the place in an interval of HighBits, with its edges at 0, and the score sums max(r - min(u, 256 - u), 0)^2.
    fn best_offset(&self, w: &[Poly]) -> (usize, usize) {
        let cost = self.costs();
        let (mut least, mut at_b, mut at_e) = (u64::MAX, 0usize, 0usize);
        let rows = w.len();
        let mut c1 = vec![[0u8; 256]; rows];
        for b in 0..8 {
            for k in 0..rows {
                let a1 = &self.second[k][256 - b..];
                for i in 0..256 {
                    c1[k][i] = coarse(phase(w[k][i] as i64).wrapping_add(a1[i]).wrapping_add(2048));
                }
            }
            let (score, e) = self.scan(&cost, &c1, least);
            if score < least {
                least = score;
                at_b = b;
                at_e = e;
            }
        }
        (at_b, at_e)
    }

    /// cost[u] = max(r - min(u, 256 - u), 0)^2.
    fn costs(&self) -> [u32; 256] {
        let r = ((self.reach.0 << 16) / Q) >> 4;
        let mut cost = [0u32; 256];
        for u in 0..256i64 {
            let x = (r - u.min(256 - u)).max(0);
            cost[u as usize] = (x * x) as u32;
        }
        cost
    }

    /// The first of least score among the 512 offsets e, as (score, e), or (from, 0) if none is below from.
    fn scan(&self, cost: &[u32; 256], c1: &[[u8; 256]], from: u64) -> (u64, usize) {
        let (mut least, mut at) = (from, 0usize);
        for e in 0..512 {
            let mut score: u64 = 0;
            for k in 0..c1.len() {
                let a0 = if e < 256 {
                    &self.coarse_pos[k][256 - e..]
                } else {
                    &self.coarse_neg[k][256 - (e - 256)..]
                };
                let mut row: u32 = 0;
                let ck = &c1[k];
                for i in 0..256 {
                    row += cost[ck[i].wrapping_add(a0[i]) as usize];
                }
                score += row as u64;
                if score >= least {
                    break;
                }
            }
            if score < least {
                least = score;
                at = e;
            }
        }
        (least, at)
    }

    /// Steps 3 and 4 of SteerC: (b, e), W + A U and U_0. Each b centres row 0 of W + X^b A_1 before its offsets e.
    fn best_centred(
        &self,
        file: &File,
        first: &[Poly],
        w: &[Poly],
    ) -> (usize, usize, Vec<ring::Int>, ring::Int) {
        let cost = self.costs();
        let (mut least, mut at_b, mut at_e) = (u64::MAX, 0usize, 0usize);
        let (mut y, mut base) = ([0i32; 256], w.to_vec());
        let mut c1 = vec![[0u8; 256]; w.len()];
        for b in 0..8 {
            let mut top = [0u32; 256];
            for i in 0..256 {
                top[i] = (w[0][i] as i64 + turned(&self.cols[1][0], b, i)).rem_euclid(Q) as u32;
            }
            let y_b = file.centre(&top);
            let mut moved = image(first, &y_b);
            for k in 0..w.len() {
                mldsa::ring::add_assign(&mut moved[k], &w[k]);
                for i in 0..256 {
                    let v = (moved[k][i] as i64 + turned(&self.cols[1][k], b, i)).rem_euclid(Q);
                    c1[k][i] = coarse(phase(v).wrapping_add(2048));
                }
            }
            let (score, e) = self.scan(&cost, &c1, least);
            if score < least {
                least = score;
                at_b = b;
                at_e = e;
                y = y_b;
                base = moved;
            }
        }
        let (b, e) = (at_b, at_e);
        let mut v0 = [0i64; 256];
        for i in 0..256 {
            v0[i] = file.v0()[i] as i64;
        }
        let mut u = [0i64; 256];
        for i in 0..256 {
            let step = if e < 256 { turned(&v0, e, i) } else { -turned(&v0, e - 256, i) };
            u[i] = mldsa::ring::centre(mldsa::ring::reduce_signed(y[i] as i64 + step)) as i64;
        }
        (b, e, self.shifted(&base, b, e), u)
    }

    /// W + A u mod q for u = (+-X^(e mod 256), X^b, 0, ...), with A_0 v0 in place of A_0 on a centred row.
    fn shifted(&self, w: &[Poly], b: usize, e: usize) -> Vec<[i64; 256]> {
        let (sign, ex) = if e >= 256 { (-1i64, e - 256) } else { (1, e) };
        let mut out = vec![[0i64; 256]; w.len()];
        for k in 0..w.len() {
            for i in 0..256 {
                let mut v = w[k][i] as i64;
                // (X^ex a)_i = a_(i - ex), negated when i < ex.
                let a = self.cols[0][k][(i + 256 - ex) % 256];
                v += sign * if i >= ex { a } else { -a };
                let a = self.cols[1][k][(i + 256 - b) % 256];
                v += if i >= b { a } else { -a };
                out[k][i] = v.rem_euclid(Q);
            }
        }
        out
    }
}

/// The summed image that the cells give: the cell's width times their sum plus T' half cells, modulo q.
pub fn summed(cell: i64, cells: &[[u16; 256]], t: usize) -> Vec<Poly> {
    let mut out = vec![[0u32; 256]; cells.len()];
    for r in 0..cells.len() {
        for i in 0..256 {
            out[r][i] = ((cells[r][i] as i64 * cell + t as i64 * cell / 2) % Q) as u32;
        }
    }
    out
}

/// The pick for an attempt, from mu, the opened sum of cells (k rows) and the number of signers; None if no choice is
/// admissible (the attempt is void). With the box, a list of picks has no unset byte at a void attempt.
pub fn steer(table: &Table, mu: &[u8; 64], cells: &[[u16; 256]], t: usize) -> Option<Box<Pick>> {
    Some(Box::new(steer_with_image(table, mu, cells, t)?.0))
}

/// The same, with W + A U.
pub(crate) fn steer_with_image(
    table: &Table,
    mu: &[u8; 64],
    cells: &[[u16; 256]],
    t: usize,
) -> Option<(Pick, Vec<ring::Int>)> {
    if cells.len() != table.format.k() {
        return None;
    }
    let w = summed(table.cell, cells, t);
    let (b, e, wd, first) = match &table.centred {
        Some(both) => {
            let (file, column) = &**both;
            let (b, e, wd, u) = table.best_centred(file, column, &w);
            (b, e, wd, Some(Box::new(u)))
        }
        None => {
            let (b, e) = table.best_offset(&w);
            (b, e, table.shifted(&w, b, e), None)
        }
    };
    let mut pick = choose(table, mu, &wd, cells[0][0] & 15 == 0, e, b)?;
    pick.first = first;
    Some((pick, wd))
}

fn nearest(lo: &[[i64; 256]]) -> [(usize, usize); 6] {
    let k_rows = lo.len();
    // The six places of largest |r0|, the lower place first at a tie.
    let mut near = [(0usize, 0usize); 6];
    let mut taken = vec![[false; 256]; k_rows];
    for n in 0..6 {
        let mut best = (0usize, 0usize);
        let mut size = -1i64;
        for k in 0..k_rows {
            for i in 0..256 {
                if !taken[k][i] && lo[k][i].abs() > size {
                    size = lo[k][i].abs();
                    best = (k, i);
                }
            }
        }
        taken[best.0][best.1] = true;
        near[n] = best;
    }
    near
}

/// The choice among the 64 strings w1 around wd = W + A U; the offset is left to the caller.
fn choose(
    table: &Table,
    mu: &[u8; 64],
    wd: &[ring::Int],
    first_only: bool,
    e: usize,
    b: usize,
) -> Option<Pick> {
    let k_rows = table.format.k();
    let mut hi = vec![[0u32; 256]; k_rows];
    let mut lo = vec![[0i64; 256]; k_rows];
    for k in 0..k_rows {
        for i in 0..256 {
            let (a, l) = mldsa::round::decompose(table.format.set(), wd[k][i] as u32);
            hi[k][i] = a;
            lo[k][i] = l as i64;
        }
    }
    let near = nearest(&lo);
    let r2 = table.reach.1;
    let mut best: Option<Pick> = None;
    let mut least: i128 = 0;
    for choice in 0..64 {
        let mut w1 = hi.clone();
        let mut m = vec![[0i64; 256]; k_rows];
        for n in 0..6 {
            if (choice >> n) & 1 == 1 {
                let (k, i) = near[n];
                let up = lo[k][i] >= 0;
                m[k][i] = if up { 1 } else { -1 };
                w1[k][i] = if up { (w1[k][i] + 1) % 16 } else { (w1[k][i] + 15) % 16 };
            }
        }
        let (c_tilde, c) = fips::challenge(table.format, mu, &w1);
        if !admissible(table.format, &c) {
            continue;
        }
        if first_only {
            return Some(Pick { offset: (e, b), first: None, w1, c_tilde, c });
        }
        // Expected hints: the low part that the signature will see, less a move, and its distance to the edge.
        let mut score: i128 = 0;
        for k in 0..k_rows {
            let ct0 = ring::mul_sparse(&c, &table.t0[k]);
            for i in 0..256 {
                let x = lo[k][i] - m[k][i] * 2 * GAMMA2 + ct0[i];
                let g = GAMMA2 - x.abs();
                let close = (r2 - g.abs()).max(0) as i128;
                score += if g >= 0 { close * close } else { 2 * r2 as i128 * r2 as i128 - close * close };
            }
        }
        if best.is_none() || score < least {
            least = score;
            best = Some(Pick { offset: (e, b), first: None, w1, c_tilde, c });
        }
    }
    best
}

/// The offset as l integer polynomials.
pub fn offset(format: Format, p: &Pick) -> Vec<[i64; 256]> {
    let mut u = vec![[0i64; 256]; format.l()];
    let (e, b) = p.offset;
    if e >= 256 {
        u[0][e - 256] = -1
    } else {
        u[0][e] = 1
    }
    if let Some(first) = &p.first {
        u[0] = **first;
    }
    u[1][b] = 1;
    u
}

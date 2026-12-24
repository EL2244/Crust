//! Linear equations modulo the prime of the argument whose solution is short, solved by LLL and nearest planes.
use glaze_proof::Fp;
use glaze_proof::field::P;

/// What a reader knows of an unknown.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Kind {
    /// It is zero.
    Zero,
    /// It is small, as a digit, a bit or an index is.
    Small,
    /// Nothing.
    Any,
}

/// A basis with its coefficients of Gram and Schmidt in floating point, from exact inner products.
struct Basis {
    b: Vec<Vec<i64>>,
    r: Vec<Vec<f64>>,
    mu: Vec<Vec<f64>>,
}

fn dot(a: &[i64], b: &[i64]) -> f64 {
    a.iter().zip(b).map(|(&x, &y)| x as i128 * y as i128).sum::<i128>() as f64
}

impl Basis {
    /// Takes multiples of the first k vectors off x until each coefficient is at most 0.51. It gives the rows of r and
    /// mu for x, and the squared length of x less its parts along the first j vectors, for each j.
    fn shorten(&self, x: &mut [i64], k: usize) -> [Vec<f64>; 3] {
        loop {
            let (mut r, mut mu, mut left) = (vec![0.0; k + 1], vec![0.0; k], vec![dot(x, x)]);
            for j in 0..k {
                r[j] = dot(x, &self.b[j]) - (0..j).map(|i| self.mu[j][i] * r[i]).sum::<f64>();
                mu[j] = r[j] / self.r[j][j];
                left.push(left[j] - mu[j] * r[j]);
            }
            if mu.iter().all(|m| m.abs() <= 0.51) {
                return [r, mu, left];
            }
            for j in (0..k).rev() {
                let times = mu[j].round();
                (0..j).for_each(|i| mu[i] -= times * self.mu[j][i]);
                for (x, y) in x.iter_mut().zip(&self.b[j]) {
                    *x = x.wrapping_sub(y.wrapping_mul(times as i64));
                }
            }
        }
    }

    /// LLL with the factor 0.99.
    fn reduced(b: Vec<Vec<i64>>) -> Basis {
        let n = b.len();
        let mut basis = Basis { b, r: vec![vec![]; n], mu: vec![vec![]; n] };
        let mut k = 0;
        while k < n {
            let mut x = basis.b.remove(k);
            let [mut r, mut mu, left] = basis.shorten(&mut x, k);
            while k > 0 && 0.99 * basis.r[k - 1][k - 1] > left[k - 1] {
                k -= 1;
            }
            r.truncate(k);
            r.push(left[k]);
            mu.truncate(k);
            basis.b.insert(k, x);
            (basis.r[k], basis.mu[k]) = (r, mu);
            k += 1;
        }
        basis
    }
}

/// The left sides of some equations, made ready for many right sides.
pub struct Equations {
    /// The numbers of the unknowns of the kind Any and then of the kind Small, and the count of all unknowns.
    order: Vec<usize>,
    count: usize,
    any: usize,
    /// The reduced echelon form in this order, beside the row operations that gave it.
    rows: Vec<Vec<Fp>>,
    rank: usize,
    lattice: Basis,
}

impl Equations {
    /// None if the equations do not reach past the unknowns of the kind Any.
    pub fn new(left: &[Vec<Fp>], kinds: &[Kind]) -> Option<Equations> {
        let of = |kind| (0..kinds.len()).filter(move |&j| kinds[j] == kind);
        let (mut order, any): (Vec<usize>, _) =
            (of(Kind::Any).chain(of(Kind::Small)).collect(), of(Kind::Any).count());
        let (m, n) = (left.len(), order.len());
        let unit = |i| (0..m).map(move |l| if l == i { Fp::ONE } else { Fp::ZERO });
        let mut rows: Vec<Vec<Fp>> =
            (0..m).map(|i| order.iter().map(|&j| left[i][j]).chain(unit(i)).collect()).collect();
        let mut rank = 0;
        while rank < m.min(n) {
            let columns = if rank < any { rank..rank + 1 } else { rank..n };
            let pairs = columns.flat_map(|c| (rank..m).map(move |i| (i, c)));
            let Some((i, c)) = pairs.into_iter().find(|&(i, c)| rows[i][c] != Fp::ZERO) else { break };
            rows.swap(rank, i);
            order.swap(rank, c);
            rows.iter_mut().for_each(|row| row.swap(rank, c));
            let inverse = rows[rank][rank].inverse();
            let top: Vec<Fp> = rows[rank].iter().map(|&x| x * inverse).collect();
            for row in rows.iter_mut() {
                let f = row[rank];
                row.iter_mut().zip(&top).for_each(|(x, &y)| *x -= f * y);
            }
            rows[rank] = top;
            rank += 1;
        }
        if rank < any || rank == any && any < n {
            return None;
        }
        // The solutions with right sides zero, on the small unknowns.
        let vector = |j: usize| -> Vec<i64> {
            let entry = |i: usize| match (j < rank, i < rank) {
                (true, _) => (i == j) as i64 * P as i64,
                (false, true) => -rows[i][j].centered(),
                (false, false) => (i == j) as i64,
            };
            (any..n).map(entry).collect()
        };
        let lattice = Basis::reduced((any..n).map(vector).collect());
        Some(Equations { order, count: kinds.len(), any, rows, rank, lattice })
    }

    /// The count of equations on the small unknowns alone, and the count of these unknowns.
    pub fn size(&self) -> (usize, usize) {
        (self.rank - self.any, self.order.len() - self.any)
    }

    /// The solution whose small unknowns are at most 31 in size, if nearest planes find one.
    pub fn solve(&self, right: &[Fp]) -> Option<Vec<Fp>> {
        self.solve_within(right, 31)
    }

    /// The same with another bound on their size.
    pub fn solve_within(&self, right: &[Fp], most: i64) -> Option<Vec<Fp>> {
        let n = self.order.len();
        let y: Vec<Fp> = (self.rows.iter())
            .map(|row| row[n..].iter().zip(right).fold(Fp::ZERO, |sum, (&a, &b)| sum + a * b))
            .collect();
        let mut small: Vec<i64> =
            (self.any..n).map(|j| if j < self.rank { y[j].centered() } else { 0 }).collect();
        self.lattice.shorten(&mut small, n - self.any);
        if small.iter().any(|x| x.abs() > most) || y[self.rank..].iter().any(|&x| x != Fp::ZERO) {
            return None;
        }
        let mut out = vec![Fp::ZERO; self.count];
        for j in self.any..n {
            out[self.order[j]] = Fp::from_i64(small[j - self.any]);
        }
        for i in 0..self.any {
            out[self.order[i]] = (self.rank..n).fold(y[i], |x, j| x - self.rows[i][j] * out[self.order[j]]);
        }
        Some(out)
    }
}

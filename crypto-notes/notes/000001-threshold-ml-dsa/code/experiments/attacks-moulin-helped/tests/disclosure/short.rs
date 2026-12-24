//! Short solutions of a few relations modulo P, by integral lattice reduction and the nearest plane.
use attacks_moulin_helped::centred;
use moulin_core::field::{Fp, P};
use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive, Zero};

/// A reduced basis of the integer vectors on which all relations are 0, with its Gram-Schmidt data as integers.
pub struct Kernel {
    monic: Vec<Fp>,
    rows: Vec<Vec<BigInt>>,
    d: Vec<BigInt>,
    lambda: Vec<Vec<BigInt>>,
}

/// The vector that starts with these values and meets relation e with value e, for the relations that are the shifts
/// of one monic polynomial.
fn extended(monic: &[Fp], mut x: Vec<Fp>, values: &[Fp]) -> Vec<BigInt> {
    for (e, &value) in values.iter().enumerate() {
        x.push(value - Fp::dot(&monic[..monic.len() - 1], &x[e..]));
    }
    x.iter().map(|&x| centred(x).into()).collect()
}

impl Kernel {
    /// For the relations with the coefficients of X^e a(X), e below count, where a is monic.
    pub fn of(monic: &[Fp], count: usize) -> Self {
        let (free, mut rows) = (monic.len() - 1, Vec::new());
        for j in 0..free + count {
            let unit = Vec::from_iter((0..free).map(|i| if i == j { Fp::ONE } else { Fp::ZERO }));
            rows.push(extended(monic, unit, &vec![Fp::ZERO; count]));
            if j >= free {
                rows[j][j] = P.into();
            }
        }
        let n = rows.len();
        let mut k = Self { monic: monic.to_vec(), rows, d: vec![1.into()], lambda: Vec::new() };
        for i in 0..n {
            let mut row = k.data(i, i + 1);
            k.d.push(row.pop().unwrap());
            k.lambda.push(row);
        }
        let mut at = 1;
        while at < n {
            k.reduce(at, at - 1);
            let l = &k.lambda[at][at - 1];
            if 100 * (&k.d[at + 1] * &k.d[at - 1] + l * l) < 99 * &k.d[at] * &k.d[at] {
                k.swap(at);
                at = (at - 1).max(1);
            } else {
                (0..at - 1).rev().for_each(|l| k.reduce(at, l));
                at += 1;
            }
        }
        k
    }

    /// The data of row i against the first count rows.
    fn data(&self, i: usize, count: usize) -> Vec<BigInt> {
        let mut out: Vec<BigInt> = Vec::new();
        for j in 0..count {
            let mut u: BigInt = self.rows[i].iter().zip(&self.rows[j]).map(|(a, b)| a * b).sum();
            for h in 0..j {
                let other = if i == j { &out[h] } else { &self.lambda[j][h] };
                u = (&self.d[h + 1] * u - &out[h] * other) / &self.d[h];
            }
            out.push(u);
        }
        out
    }

    /// Takes the nearest multiple of row l off row i.
    fn reduce(&mut self, i: usize, l: usize) {
        let (above, below): (BigInt, BigInt) = (2 * &self.lambda[i][l] + &self.d[l + 1], 2 * &self.d[l + 1]);
        let times = &above / &below - i32::from(above.is_negative() && !(&above % &below).is_zero());
        for c in 0..self.rows[i].len() {
            let less = &times * &self.rows[l][c];
            self.rows[i][c] -= less;
        }
        for h in 0..l {
            let less = &times * &self.lambda[l][h];
            self.lambda[i][h] -= less;
        }
        self.lambda[i][l] -= times * &self.d[l + 1];
    }

    /// Swaps the rows k - 1 and k.
    fn swap(&mut self, k: usize) {
        self.rows.swap(k - 1, k);
        let l = self.lambda[k].pop().unwrap();
        self.lambda.swap(k - 1, k);
        self.lambda[k].push(l.clone());
        let b = (&self.d[k - 1] * &self.d[k + 1] + &l * &l) / &self.d[k];
        for row in &mut self.lambda[k + 1..] {
            let t = row[k].clone();
            row[k] = (&self.d[k + 1] * &row[k - 1] - &l * &t) / &self.d[k];
            row[k - 1] = (&b * t + &l * &row[k]) / &self.d[k + 1];
        }
        self.d[k] = b;
    }

    /// A vector with entries from -4 to 4 that gives the relations these values, if the nearest plane finds one.
    pub fn short(&mut self, values: &[Fp]) -> Option<Vec<i64>> {
        let n = self.rows.len();
        self.rows.push(extended(&self.monic, vec![Fp::ZERO; self.monic.len() - 1], values));
        self.lambda.push(self.data(n, n));
        (0..n).rev().for_each(|l| self.reduce(n, l));
        self.lambda.pop();
        self.rows.pop().unwrap().iter().map(|x| x.to_i64().filter(|x| x.abs() <= 4)).collect()
    }
}

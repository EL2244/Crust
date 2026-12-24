//! The stored values of one field, and linear equations in them.
use crate::driver::side;
use attacks_moulin_helped::at_zero;
use attacks_moulin_helped::linear::System;
use moulin_core::field::Scalar;
use moulin_core::pack::{read_values, write_values};
use moulin_helped::tags::HELD;
use moulin_majority::committee::Share;
use moulin_majority::extension::Ext;
use moulin_majority::suite::D;

/// For the field whose elements have N values: the count of stored values, and of those in the key's part, which stands first.
pub fn sizes<const N: usize>() -> [usize; 2] {
    [HELD[usize::from(N != D)], (HELD[usize::from(N != D)] - 3 * N) / 2]
}

/// The places of the coefficients of x_j, where x_0 is the random element.
pub fn block<const N: usize>(j: usize) -> [usize; N] {
    std::array::from_fn(|c| c + if j == 0 { sizes::<N>()[1] } else { N * (j - 1) })
}

/// The places of the MAC key.
pub fn key<const N: usize>() -> [usize; N] {
    std::array::from_fn(|c| sizes::<N>()[1] + N + c)
}

/// The places of the tag of x_j. Tags are listed by coefficient.
pub fn tag<const N: usize>(j: usize) -> [usize; N] {
    let n = sizes::<N>()[1];
    std::array::from_fn(|c| n + 2 * N + (n / N + 1) * c + j)
}

pub fn read<F: Scalar, const N: usize>(values: &[F], places: [usize; N]) -> Ext<F, N> {
    Ext(places.map(|k| values[k]))
}

/// The sum of r^(j + 1) times the element at the places of j, over all blocks or all tags.
pub fn weighed<F: Scalar, const N: usize>(
    r: Ext<F, N>,
    values: &[F],
    of: fn(usize) -> [usize; N],
) -> Ext<F, N> {
    (0..sizes::<N>()[1] / N + 1).rev().fold(Ext::ZERO, |sum, j| r * (sum + read(values, of(j))))
}

/// r, r^2, ..
pub fn powers<F: Scalar, const N: usize>(r: Ext<F, N>, count: usize) -> Vec<Ext<F, N>> {
    std::iter::successors(Some(r), |&x| Some(x * r)).take(count).collect()
}

/// For judges alone: the true stored values, from the first f + 1 shares.
pub fn truth<F: Scalar>(shares: &[&Share]) -> Vec<F> {
    let shares = &shares[..shares[0].public.committee.f() + 1];
    let row = |s: &&Share| if side::<F>() == 0 { write_values(&s.mod_p) } else { write_values(&s.mod_q) };
    let rows = Vec::from_iter(shares.iter().map(row).map(|bytes| read_values::<F>(&bytes)));
    at_zero(&Vec::from_iter(shares.iter().map(|s| s.index)), &Vec::from_iter(rows.iter().map(|r| &r[..])))
}

/// The sum of factor k times stored value k is the value. Each coefficient of it is one equation over the prime field.
pub struct Form<F, const N: usize> {
    pub factors: Vec<Ext<F, N>>,
    pub value: Ext<F, N>,
    /// The first coefficient that the adversary takes for known.
    pub from: usize,
}

impl<F: Scalar, const N: usize> Form<F, N> {
    pub fn new(value: Ext<F, N>) -> Self {
        Self { factors: vec![Ext::ZERO; sizes::<N>()[0]], value, from: 0 }
    }

    /// Adds a linear map of the element at these places.
    pub fn on(&mut self, places: [usize; N], map: impl Fn(Ext<F, N>) -> Ext<F, N>) {
        for c in 0..N {
            let mut unit = Ext::ZERO;
            unit.0[c] = F::ONE;
            self.factors[places[c]] = self.factors[places[c]] + map(unit);
        }
    }

    /// Adds a linear map of the weighed sum over all blocks or all tags.
    pub fn on_sum(
        &mut self,
        r: Ext<F, N>,
        of: fn(usize) -> [usize; N],
        map: impl Fn(Ext<F, N>) -> Ext<F, N>,
    ) {
        for (j, w) in powers(r, sizes::<N>()[1] / N + 1).into_iter().enumerate() {
            self.on(of(j), |x| map(w * x));
        }
    }

    /// The equations, with the key's part as the last unknowns.
    pub fn rows(&self) -> Vec<Vec<F>> {
        let (key, rest) = self.factors.split_at(sizes::<N>()[1]);
        (self.from..N)
            .map(|c| rest.iter().chain(key).chain([&self.value]).map(|x| x.0[c]).collect())
            .collect()
    }

    /// The judge: how many equations the true values meet, and of how many. They are independent.
    pub fn met(&self, truth: &[F]) -> String {
        let mut system = System::new(truth.len());
        system.add(self.rows());
        assert_eq!(system.rank(), N - self.from);
        let sum = self.factors.iter().zip(truth).fold(Ext::ZERO, |sum, (x, &y)| sum + x.scale(y));
        format!("{} of {}", (self.from..N).filter(|&c| sum.0[c] == self.value.0[c]).count(), N - self.from)
    }
}

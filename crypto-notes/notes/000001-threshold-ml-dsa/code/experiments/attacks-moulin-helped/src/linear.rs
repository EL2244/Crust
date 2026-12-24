//! Gaussian elimination, one equation at a time.
use moulin_core::field::Scalar;

/// Linear equations in n unknowns, kept in echelon form.
pub struct System<F> {
    n: usize,
    /// The row whose first coefficient other than 0 stands at each place, scaled to 1 there.
    rows: Vec<Option<Vec<F>>>,
    rank: usize,
    consistent: bool,
}

impl<F: Scalar> System<F> {
    /// No equation.
    pub fn new(n: usize) -> Self {
        Self { n, rows: vec![None; n], rank: 0, consistent: true }
    }

    /// Takes the known rows out of an equation, from this place on. It gives the first place that no row clears.
    fn reduce(&self, row: &mut [F], from: usize) -> usize {
        for k in from..self.n {
            if row[k] != F::ZERO {
                let Some(known) = &self.rows[k] else { return k };
                let factor = row[k];
                row[k..].iter_mut().zip(&known[k..]).for_each(|(x, &y)| *x = *x - factor * y);
            }
        }
        self.n
    }

    /// Adds equations, each as n coefficients and its value.
    pub fn add(&mut self, mut equations: Vec<Vec<F>>) {
        let (this, some) = (&*self, equations.len().div_ceil(4).max(1));
        std::thread::scope(|s| {
            for part in equations.chunks_mut(some) {
                s.spawn(move || part.iter_mut().for_each(|row| _ = this.reduce(row, 0)));
            }
        });
        for mut row in equations {
            assert_eq!(row.len(), self.n + 1);
            let k = self.reduce(&mut row, 0);
            if k == self.n {
                self.consistent &= row[k] == F::ZERO;
            } else {
                let over = row[k].inv();
                row.iter_mut().for_each(|x| *x = *x * over);
                (self.rows[k], self.rank) = (Some(row), self.rank + 1);
            }
        }
    }

    /// The count of independent equations.
    pub fn rank(&self) -> usize {
        self.rank
    }

    /// Whether no equation contradicts the others.
    pub fn consistent(&self) -> bool {
        self.consistent
    }

    /// The unknowns from this place on, if the equations are consistent and fix them all.
    pub fn solve_from(&self, first: usize) -> Option<Vec<F>> {
        let mut x = vec![F::ZERO; self.n];
        for k in (first..self.n).rev() {
            let row = self.rows[k].as_ref()?;
            x[k] = row[self.n] - F::dot(&row[k + 1..self.n], &x[k + 1..]);
        }
        self.consistent.then(|| x.split_off(first))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use moulin_core::field::Fq;

    #[test]
    fn solves_what_the_equations_fix() {
        let row = |x: [i64; 4]| x.map(Fq::from_i64).to_vec();
        let mut system = System::new(3);
        system.add(vec![row([1, 1, 1, 6]), row([2, 2, 1, 9])]);
        assert!(system.rank() == 2 && system.solve_from(0).is_none());
        assert!(system.solve_from(2) == Some(vec![Fq::from_i64(3)]));
        system.add(vec![row([1, -1, 0, -1]), row([3, 0, 0, 3])]);
        assert!(system.solve_from(0) == Some(row([1, 2, 3, 0])[..3].to_vec()));
        system.add(vec![row([1, 0, 0, 2])]);
        assert!(!system.consistent() && system.solve_from(0).is_none());
    }
}

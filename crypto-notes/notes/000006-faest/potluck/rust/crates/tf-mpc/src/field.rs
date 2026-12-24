use tf_core::BitMatrix;

/// The fields in which a backend multiplies, each in its polynomial basis.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Field {
    /// F2.
    Gf2,
    /// `F2[x] / (x^2 + x + 1)`.
    Gf4,
    /// `F2[x] / (x^4 + x + 1)`.
    Gf16,
}

impl Field {
    /// The number of bits in an element.
    pub const fn degree(self) -> usize {
        match self {
            Self::Gf2 => 1,
            Self::Gf4 => 2,
            Self::Gf16 => 4,
        }
    }

    /// A [`Product`](crate::Product) of plain values; the reference for every backend.
    pub fn product(self, scalar: &BitMatrix, vector: &BitMatrix) -> BitMatrix {
        let k = self.degree();
        assert!(scalar.rows() == k && vector.rows().is_multiple_of(k) && scalar.lanes() == vector.lanes());
        let mut out = BitMatrix::zero(vector.rows(), vector.lanes());
        for row in 0..vector.rows() {
            for i in 0..k {
                // Both moduli give x^k = x + 1.
                let power = i + row % k;
                for term in if power < k { power..=power } else { power - k..=power - k + 1 } {
                    let factors = scalar.row(i).iter().zip(vector.row(row));
                    out.row_mut(row - row % k + term)
                        .iter_mut()
                        .zip(factors)
                        .for_each(|(z, (x, y))| *z ^= x & y);
                }
            }
        }
        out
    }
}

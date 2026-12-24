//! The secret-sharing scheme, as public matrices over F2.
//!
//! A bit is the value at 0 of a polynomial of degree `t` over GF(2^k), and party `i` holds the value
//! at the element numbered `i + 1`. Its `k` *planes* are the coordinates of that share in a basis of
//! its own, chosen so that `x * y` is the XOR, over all parties and planes, of the planes of `x`
//! times those of `y`. Being bilinear over F2, that rule also holds for shared elements of any binary
//! field, so the rest of the backend never computes in GF(2^k).

use crate::field::SmallField;
use tf_core::BitMatrix;

/// The scheme for one committee, as one of its members needs it.
pub struct Code {
    pub me: usize,
    /// `n`.
    pub parties: usize,
    /// `t`, which is also the number of corruptions that are tolerated.
    pub degree: usize,
    field: SmallField,
    basis: Vec<usize>,
    /// The factor by which each party scales its share before writing it in `basis`.
    scales: Vec<usize>,
}

fn point(party: usize) -> usize {
    party + 1
}

impl Code {
    pub fn new(me: usize, parties: usize) -> Self {
        let field = SmallField { bits: parties.ilog2() as usize + 1 };
        let basis = field.self_dual_basis(&[]).expect("there is one");
        // A product is the sum of the products of the shares under their Lagrange weights. If it is
        // a bit, multiplying by basis[0], whose trace is 1, and taking the trace leaves it alone.
        let weight = |party| field.mul(basis[0], field.lagrange((0..parties).map(point), point(party), 0));
        let scales = (0..parties).map(|party| field.square_root(weight(party))).collect();
        Self { me, parties, degree: (parties - 1) / 2, field, basis, scales }
    }

    /// `k`.
    pub fn planes(&self) -> usize {
        self.field.bits
    }

    /// Whether `party` is in the *court* of `king`: the `n - t` parties from `king` on, cyclically.
    pub fn in_court(&self, king: usize, party: usize) -> bool {
        (party + self.parties - king) % self.parties < self.parties - self.degree
    }

    /// The members of this party's court, and the other `t` parties.
    pub fn court_and_rest(&self) -> (Vec<usize>, Vec<usize>) {
        (0..self.parties).partition(|&party| self.in_court(self.me, party))
    }

    fn to_planes(&self, party: usize, share: usize) -> usize {
        let (field, scaled) = (self.field, self.field.mul(self.scales[party], share));
        self.basis.iter().enumerate().map(|(plane, &b)| field.trace(field.mul(scaled, b)) << plane).sum()
    }

    fn to_share(&self, party: usize, planes: usize) -> usize {
        let scaled =
            self.basis.iter().enumerate().fold(0, |sum, (plane, b)| sum ^ (b * (planes >> plane & 1)));
        self.field.divide(scaled, self.scales[party])
    }

    /// This party's planes in a sharing of 1 that is zero at everybody but the `holders`, of whom
    /// there are at least `n - t`. It shares a bit that they all know, with no messages.
    pub fn one(&self, holders: impl Fn(usize) -> bool) -> Vec<bool> {
        let others = (0..self.parties).filter(|&party| !holders(party)).map(point);
        let planes = self.to_planes(self.me, self.field.lagrange(others, 0, point(self.me)));
        (0..self.planes()).map(|plane| planes >> plane & 1 == 1).collect()
    }

    /// From the planes of the parties outside this one's court, then the secret, to those of the court.
    pub fn dealing(&self) -> BitMatrix {
        let (court, rest) = &self.court_and_rest();
        let nodes: Vec<_> = rest.iter().map(|&party| point(party)).chain([0]).collect();
        let block = |output: usize, input: usize| {
            let factor = self.field.lagrange(nodes.iter().copied(), nodes[input], point(court[output]));
            move |bits| {
                let value = rest.get(input).map_or(bits, |&party| self.to_share(party, bits));
                self.to_planes(court[output], self.field.mul(factor, value))
            }
        };
        self.field.matrix(court.len(), nodes.len(), block).slice_lanes(0..rest.len() * self.planes() + 1)
    }

    /// From this party's planes of `k` bits, plane by plane, to its share of the element they form.
    pub fn packing(&self) -> BitMatrix {
        let block = |_, plane: usize| move |bits| self.field.mul(self.to_share(self.me, 1 << plane), bits);
        self.field.matrix(1, self.planes(), block)
    }

    /// What the share of `party`, one of the first `t + 1`, contributes to the value at `at`.
    fn contribution(&self, party: usize, at: usize) -> impl Fn(usize) -> usize {
        let factor = self.field.lagrange((0..=self.degree).map(point), point(party), at);
        move |share| self.field.mul(factor, share)
    }

    /// From the first `t + 1` shares of an element to the other shares, then the element.
    pub fn interpolation(&self) -> BitMatrix {
        let targets: Vec<_> = (self.degree + 1..self.parties).map(point).chain([0]).collect();
        self.field
            .matrix(targets.len(), self.degree + 1, |output, input| self.contribution(input, targets[output]))
    }

    /// A matrix `M` such that any `t + 1` of the `n` columns of `[I | M]` over GF(2^k) are independent.
    pub fn extraction(&self) -> BitMatrix {
        let first = self.degree + 1;
        self.field.matrix(first, self.parties - first, |output, input| {
            self.contribution(output, point(first + input))
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tf_core::Prg;

    /// Everybody's planes in a sharing of `secret` that party 0 deals.
    fn share(code: &Code, secret: &BitMatrix, coins: &mut Prg) -> BitMatrix {
        let rest = coins.matrix(code.degree * code.planes(), secret.lanes());
        BitMatrix::stack(&[&BitMatrix::stack(&[&rest, secret]).mix_rows(&code.dealing()), &rest])
    }

    #[test]
    fn products_of_planes_add_up_to_the_product_for_every_size() {
        let coins = &mut Prg::new([1; 32]);
        for parties in 3..=crate::MAX_PARTIES {
            let code = Code::new(0, parties);
            let secrets = [(); 2].map(|()| coins.matrix(1, 64));
            let [x, y] = secrets.each_ref().map(|secret| share(&code, secret, coins));
            let sum = x.words().iter().zip(y.words()).fold(0, |sum, (x, y)| sum ^ (x & y));
            assert_eq!(sum, secrets[0].words()[0] & secrets[1].words()[0]);
        }
    }

    fn has_independent_rows(mut matrix: BitMatrix) -> bool {
        (0..matrix.rows()).all(|row| {
            let Some(pivot) = (0..matrix.lanes()).find(|&lane| matrix.get(row, lane)) else { return false };
            let words = matrix.row(row).to_vec();
            for later in row + 1..matrix.rows() {
                if matrix.get(later, pivot) {
                    tf_core::bits::xor_into(matrix.row_mut(later), &words);
                }
            }
            true
        })
    }

    /// Tries the last `t + 1` dealers as the honest ones, and then random sets.
    #[test]
    fn the_honest_dealers_alone_make_the_masks_uniform_for_every_size() {
        let coins = &mut Prg::new([2; 32]);
        for parties in 3..=crate::MAX_PARTIES {
            let code = Code::new(0, parties);
            let (k, others) = (code.planes(), code.extraction().transpose());
            let first = BitMatrix::from_fn(others.lanes(), others.lanes(), |row, lane| row == lane);
            let by_dealer = BitMatrix::stack(&[&first, &others]);
            let mut dealers: Vec<_> = (0..parties).rev().collect();
            for _ in 0..8 {
                let rows = dealers[..=code.degree].iter().flat_map(|dealer| k * dealer..k * (dealer + 1));
                assert!(has_independent_rows(by_dealer.select_rows(rows)), "{dealers:?}");
                dealers.sort_by_cached_key(|_| coins.bytes::<4>());
            }
        }
    }

    /// One line for each table, as the Lean model of this file lists them: a row of bits is a number, lane 0 lowest.
    fn tables(parties: usize) -> String {
        let rows = |matrix: BitMatrix| {
            let row =
                |r| (0..matrix.lanes()).map(|l| u64::from(matrix.get(r, l)) << l).sum::<u64>().to_string();
            (0..matrix.rows()).map(row).collect::<Vec<_>>().join(", ")
        };
        let bits = |planes: Vec<bool>| {
            planes.iter().rev().fold(0, |sum, &bit| 2 * sum + usize::from(bit)).to_string()
        };
        let each = |table: &dyn Fn(Code) -> String| {
            (0..parties).map(|me| table(Code::new(me, parties))).collect::<Vec<_>>().join(", ")
        };
        let last = Code::new(parties - 1, parties);
        [
            ("unit", each(&|code| bits(code.one(|_| true)))),
            ("court", each(&|code| bits(code.one(|party| code.in_court(parties - 1, party))))),
            ("dealing", rows(last.dealing())),
            ("packing", each(&|code| rows(code.packing()))),
            ("interpolation", rows(last.interpolation())),
            ("extraction", rows(last.extraction())),
        ]
        .map(|(name, table)| format!("{parties} {name}: {table}\n"))
        .concat()
    }

    #[test]
    fn the_tables_are_those_of_the_lean_model() {
        assert_eq!([3, 5, 9, 21].map(tables).concat(), include_str!("../tests/tables.txt"));
    }
}

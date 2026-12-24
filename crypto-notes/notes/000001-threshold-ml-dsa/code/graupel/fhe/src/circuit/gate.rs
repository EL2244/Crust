//! The secret inputs of the rejection test: the exponential noise E, the mask r and the one-hot form of its
//! cell.
use super::*;

/// The factor modulo p that the circuit leaves on the one-hot vectors, beside that of the ciphertext that
/// carries them.
pub const ONE_HOT_FACTOR: u64 = 259;

/// The row that holds the one-hot vector of attempt k: the place of its mask bits, on coset k / 3.
pub fn one_hot_row(k: usize) -> usize {
    slot_row(k / 3, mask_place(k))
}

/// The sum of the first n values, for n below 512, from the sums[k] of 2^k values. add_after(a, b, k) adds to
/// a the values of b that start 2^k places later.
fn prefix<T: Clone>(sums: &[T], n: usize, add_after: &dyn Fn(&T, &T, usize) -> T) -> T {
    let k = n.ilog2() as usize;
    if n == 1 << k { sums[k].clone() } else { add_after(&sums[k], &prefix(sums, n - (1 << k), add_after), k) }
}

impl Circuit {
    /// U1^2 and U2^2 at index 0 of each place, at level 7. U2 sums the first 123 units of the place, and U1
    /// the next 223, which run on into the place ten further.
    pub(super) fn squares(&self, units: &Ciphertext) -> [Ciphertext; 2] {
        let mut sums = vec![units.clone()];
        for k in 0..8 {
            sums.push(self.add_image(&sums[k], &sums[k], ROTATE + k));
        }
        let first = |n| prefix(&sums, n, &|a, b, k| self.add_image(a, b, ROTATE + k));
        let (both, second) = join(|| first(SQUARES[0].0 + SQUARES[1].0), || first(SQUARES[1].0));
        let first = self.cx.add(&both, &second, true);
        let (a, b) = join(|| self.mul(&first, &first, 2), || self.mul(&second, &second, 2));
        [a, b]
    }

    /// The products s(a) s(a + 1) of neighbouring signs modulo p^4, at level 7. Each mask bit is (1 -
    /// product)/2.
    pub(super) fn sign_products(&self, signs: &Ciphertext) -> Ciphertext {
        self.cx.rescale(self.mul(signs, &self.apply(signs, ROTATE), 2), 1)
    }

    /// E + r for attempt k, less the constant part of the mask. Plaintexts pick and weigh its terms among the
    /// sign products, the units and the two squares. The sum over the slots of a row is 256 times its
    /// coefficient of X^0, so the value lies in the coefficients of X^0 of a few rows, which a read-out then
    /// adds. The plaintexts divide out each term's factor, so the factor is 1 before the modulus switch.
    pub(super) fn masked_exponential(&self, k: usize, terms: [&Ciphertext; 4]) -> Ciphertext {
        let weight = |term: usize, row: usize, a: usize| match term {
            0 if row == slot_row(0, mask_place(k)) => {
                let bit = (0..MASK_BITS).find(|&i| mask_bit(k, i) == a);
                bit.map_or(0, |i| mul_p4(P4 - bit_weight(i), P4.div_ceil(2)))
            }
            1 => {
                let here =
                    |&i: &usize| (slot_row(0, smoothing_slot(k, i).0), smoothing_slot(k, i).1) == (row, a);
                (0..SMOOTHING_TERMS).find(here).map_or(0, smoothing_weight)
            }
            2 | 3 if (row, a) == (slot_row(0, SQUARE_PLACES[k]), 0) => SQUARES[term - 2].1,
            _ => 0,
        };
        let weights = [0, 1, 2, 3].map(|term| {
            let scale = over(256, terms[term].factor);
            self.constant(Constant::Weights(k, term), (TO_COEFFICIENTS, FULL), scale, |row, a| {
                weight(term, row, a)
            })
        });
        let sum = self.cx.ptdot(&terms, &weights.each_ref().map(|plain| &**plain));
        self.cx.rescale(with_factor(sum, 1), 1)
    }

    /// The one-hot vectors modulo p, from the signs of the last wire. The vector of attempt k has 1 at the
    /// index that equals the cell of its mask, and 0 at the other indices below 32 of its row.
    pub(super) fn one_hot(&self, signs: Ciphertext) -> Ciphertext {
        let (cx, signs) = (&self.cx, self.cx.rescale(signs, 1));
        let products = self.mul(&signs, &self.apply(&signs, ROTATE), 1);
        let level = products.level;

        // The top five bits of the attempts 3 g to 3 g + 2 move to coset g, and to the indices 31, 63, 95,
        // 127 and 159.
        let group = |g: usize| {
            let top_bit = |k: usize, row: usize, a: usize| {
                row == slot_row(0, mask_place(k)) && (0..5).any(|i| mask_bit(k, i) == a)
            };
            let picks = |row, a| (3 * g..ATTEMPTS.min(3 * g + 3)).any(|k| top_bit(k, row, a)) as u64;
            let picked = cx.ptmul(&products, &self.constant(Constant::TopBits(g), (level, 1), 1, picks));
            if g == 0 { picked } else { self.apply(&self.apply(&picked, NEXT_COSET + 2 - g), ROTATE + g) }
        };
        let groups: Vec<Ciphertext> = (0..3).into_par_iter().map(group).collect();
        let mut spread = self.add(&self.add(&groups[0], &groups[1]), &groups[2]);

        // Five doublings copy each bit over its run of 32 indices, and four maps bring the other runs to the
        // first.
        for k in 0..5 {
            let image = self.apply(&spread, ROTATE + k);
            cx.add_assign(&mut spread, &image, false);
        }
        let others = [ROTATE + 5, ROTATE + 6, ROTATE_96, INVERT_X].map(|key| &self.keys[key]);
        let others = cx.apply_all(&spread, &others);

        // For the sign s of bit i, the factor (1 + s)/2 or (1 - s)/2 is 1 where that bit equals bit i of the
        // index.
        let (on, half) = (|row, a| a < 32 && (0..ATTEMPTS).any(|k| one_hot_row(k) == row), P.div_ceil(2));
        let constant =
            self.constant(Constant::Half, (level, 1), spread.factor % P, |row, a| on(row, a) as u64 * half);
        let factor = |(i, s): (usize, &Ciphertext)| {
            let signed =
                |row, a: usize| on(row, a) as u64 * if a >> (4 - i) & 1 == 0 { half } else { P - half };
            let mut v = cx.ptmul(s, &self.constant(Constant::SignedHalf(i), (level, 1), 1, signed));
            cx.add_plain(&mut v, &constant);
            cx.rescale(v, 1)
        };
        let c: Vec<Ciphertext> = [&spread].into_par_iter().chain(&others).enumerate().map(factor).collect();
        let (a, b) = join(|| self.mul(&c[0], &c[1], 1), || self.mul(&c[2], &c[3], 1));
        self.mul(&self.mul(&a, &b, 1), &c[4], 2)
    }
}

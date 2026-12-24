//! The third stage: signs, and the lift of values from modulus p to modulus p^4.
//!
//! A ciphertext modulo pi can be read modulo pi^4, and its noise then fills the three higher digits of the
//! plaintext with unknown values. A lift is a polynomial that gives the wanted value modulo p^4 whatever
//! these digits are.
use super::*;

impl Circuit {
    /// The value of a step map modulo p^4, at level 9 with the factor 1, from the signed number y of its cell
    /// modulo p. It evaluates y a0(z) + w a1(z) + w^2 (y a2(z) + w a3(z)), as [StepMap::lift_polynomials]
    /// defines them.
    pub(super) fn lift_value(&self, y: Ciphertext, a: &[Vec<u64>; 4]) -> Ciphertext {
        let (cx, key, n) = (&self.cx, &self.keys[RELINEARIZE_LOW], CELLS as u64);
        let y = cx.widen(y);
        let z = self.mul(&y, &y, 0);

        // The factors of w at level 16: y (z - 15^2), and the other z - s^2 in seven pairs.
        let (zz, last) = join(
            || self.mul(&z, &z, 0),
            || self.mul(&y, &cx.lincomb(&[&z], &[1], P4 - n * n, z.level, z.factor), 2),
        );
        let pair = |i: u64| {
            let (a, b) = ((i + 1) * (i + 1), (n - 1 - i) * (n - 1 - i));
            cx.rescale(cx.lincomb(&[&zz, &z], &[1, P4 - (a + b)], a * b, z.level, zz.factor), 2)
        };
        let (mut factors, (z2, z1)): (Vec<Ciphertext>, _) = join(
            || (0..n / 2).into_par_iter().map(pair).collect(),
            || join(|| cx.rescale(zz.clone(), 2), || cx.rescale(z.clone(), 2)),
        );
        factors.push(last);

        // A product tree on these factors, beside the powers z to z^8. Both reach level 13.
        let in_pairs = |nodes: &[Ciphertext], drop| -> Vec<Ciphertext> {
            nodes.par_chunks(2).map(|c| self.mul(&c[0], &c[1], drop)).collect()
        };
        let (factors, (z3, z4)) =
            join(|| in_pairs(&factors, 1), || join(|| self.mul(&z2, &z1, 1), || self.mul(&z2, &z2, 1)));
        let (factors, high): (_, Vec<Ciphertext>) = join(
            || in_pairs(&factors, 2),
            || [&z1, &z2, &z3, &z4].par_iter().map(|x| self.mul(&z4, x, 2)).collect(),
        );
        let (z3, z4) = join(|| cx.rescale(z3, 2), || cx.rescale(z4, 2));
        let (powers, z8) = ([&z1, &z2, &z3, &z4, &high[0], &high[1], &high[2]], &high[3]);

        // The levels of the powers, of w, and of the last sum, with the factor that each a_i(z) needs.
        let (at_powers, at_w, at_end) = (EVALUATED - 5, EVALUATED - 6, EVALUATED - 8);
        let w_factor = over(mul_p4(factors[0].factor, factors[1].factor), dropped(at_powers, 1));
        let (end, w_lowered) = (dropped(at_end, 1), over(w_factor, dropped(at_w, 2)));
        let inner = over(end, mul_p4(w_lowered, w_lowered));
        let wanted = [end, over(end, w_lowered), inner, over(inner, w_factor)];
        // a_i(z) = low(z) + high(z) z^8. It meets w^i, so its coefficients count modulo p^(4 - i) alone.
        let polynomial = |i: usize| {
            let drop = if i < 2 { 3 } else { 1 };
            let (c, factor, e) = (&a[i], mul_p4(wanted[i], dropped(at_powers, drop)), FULL - i as u32);
            let high =
                cx.lincomb_mod(&powers, (c[9..16].to_vec(), c[8], at_powers, over(factor, z8.factor)), e);
            let low = cx.lincomb_mod(&powers, (c[1..8].to_vec(), c[0], at_powers, factor), e);
            cx.mul_sum(&[(&high, z8)], Some(&low), at_powers, factor, key, drop)
        };
        let (a, w): (Vec<Ciphertext>, _) = join(
            || (0..4).into_par_iter().map(polynomial).collect(),
            || self.mul(&factors[0], &factors[1], 1),
        );

        let ((w2, w1), sum) = join(
            || join(|| self.mul(&w, &w, 2), || cx.rescale(w.clone(), 2)),
            || cx.mul_sum(&[(&w, &a[3]), (&y, &a[2])], None, at_w, inner, key, 2),
        );
        cx.mul_sum(&[(&w2, &sum), (&w1, &a[1]), (&y, &a[0])], None, at_end, end, key, 1)
    }

    /// A sign modulo p^4 from the sign modulo p, by the odd polynomial (35 e - 35 e^3 + 21 e^5 - 5 e^7)/16.
    /// Its first three derivatives vanish at 1 and -1. The division by 16 goes into the factor.
    pub(super) fn lift_sign(&self, x: Ciphertext) -> Ciphertext {
        let (cx, e) = (&self.cx, self.cx.widen(x));
        let (e2, level) = (self.mul(&e, &e, 0), e.level);
        let (e3, e4) = join(|| self.mul(&e2, &e, 0), || self.mul(&e2, &e2, 2));
        let odd = |k: [u64; 2]| cx.rescale(cx.lincomb(&[&e, &e3], &k, 0, level, 1), 2);
        let (low, high) = join(|| odd([35, P4 - 35]), || odd([21, P4 - 5]));
        let factor = mul_p4(e4.factor, high.factor);
        let low = cx.lincomb(&[&low], &[1], 0, level - 2, factor);
        let sum = cx.mul_sum(&[(&e4, &high)], Some(&low), level - 2, factor, &self.keys[RELINEARIZE_LOW], 2);
        let factor = mul_p4(sum.factor, 16);
        with_factor(sum, factor)
    }

    /// The product of the values on the three cosets modulo p, two levels down, with the factor 1. The
    /// product of three nearly unbiased signs has a far smaller bias.
    fn coset_product(&self, c: &Ciphertext) -> Ciphertext {
        let (cx, moved) = (&self.cx, self.apply_all(c, NEXT_COSET..NEXT_COSET + 2));
        let first = self.mul(c, &moved[0], 1);
        let factor = over(dropped(c.level, 2), first.factor);
        self.mul(&first, &cx.rescale(cx.lincomb(&[&moved[1]], &[1], 0, c.level, factor), 1), 1)
    }

    /// The two signs modulo p from u = iota^quarter, each as a product over the cosets. The sign of the high
    /// bit is ((1 + iota) u^3 + (1 - iota) u)/2, and that of the low bit is u^2.
    pub(super) fn signs(&self, u: &Ciphertext) -> [Ciphertext; 2] {
        let (cx, u2, half) = (&self.cx, self.mul(u, u, 1), P.div_ceil(2));
        let odd = cx.rescale(cx.lincomb(&[u], &[half * (1 + IOTA) % P], 0, u.level, dropped(u.level, 1)), 1);
        let rest = cx.lincomb(&[u], &[half * (1 + P - IOTA) % P], 0, u2.level, u2.factor);
        let high =
            cx.mul_sum(&[(&u2, &odd)], Some(&rest), u2.level, u2.factor, &self.keys[RELINEARIZE_LOW], 1);
        let (a, b) = join(|| self.coset_product(&high), || self.coset_product(&cx.truncate(&u2, high.level)));
        [a, b]
    }
}

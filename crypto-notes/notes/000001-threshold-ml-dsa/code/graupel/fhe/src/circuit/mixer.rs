//! The mixer: a matrix with entries 1 and -1 and orthogonal rows, built from automorphisms and additions
//! alone.
use super::*;
use crate::bgv::{Before, bounds, pairs, places, rotated, zeros};
use crate::noise::Complex;

impl Circuit {
    /// The mixer on two wires of 5,120 values each. Its first step applies the Golay pair over the ten shifts
    /// of the places, and nine butterflies follow. The caller joins two such halves by a tenth butterfly.
    pub(super) fn mix(&self, x: &[Ciphertext]) -> [Ciphertext; 2] {
        let (cx, level, keys) = (&self.cx, x[0].level, &self.keys[SHIFT_ZETA11..SHIFT_ZETA11 + 4]);
        let special = cx.special_for(level, &keys[0], 0);

        // The shifts by 0 to 4 of both wires share one decomposition for each wire, and stay on the extended
        // modulus until they are summed.
        let shifts = |x: &Ciphertext| {
            let digits = cx.hoist(x, special, &keys[0]);
            let mut out = vec![cx.extend(x, special)];
            out.par_extend(keys.par_iter().map(|key| cx.moved(x, special, &digits, key)));
            (out, digits.bound.expect("the bound is tracked"))
        };
        let wires: Vec<_> = x.par_iter().map(shifts).collect();

        // The bounds of these ten images, and the noise that their key switches add.
        let image = |i: usize| match i % 5 {
            0 => bounds(&[&x[i / 5]]).map(|b| b[0].clone()),
            shift => rotated(&x[i / 5], keys[shift - 1].auto()),
        };
        let images: Vec<NoiseBound> = (0..10).map(|i| image(i).expect("the bound is tracked")).collect();
        let mut switching = vec![0.0; noise::H];
        for (_, digits) in &wires {
            for key in keys {
                switching.iter_mut().zip(key.auto().permuted(digits)).for_each(|(x, y)| *x += y);
            }
        }

        // The part of output wire q / 2 that comes from the shifts by 0 to 4, or for odd q from those by 5 to
        // 9, which take one more shift by 5.
        let part = |q: usize| {
            let sign = |i: usize| mixer_sign(q / 2, i / 5, i % 5 + 5 * (q % 2));
            let k: Vec<_> = (0..10).map(|i| ([Complex::new(sign(i) as f64, 0.0); 2], 0.0)).collect();
            let v = NoiseBound::lincomb(&Vec::from_iter(&images), &k, [Complex::default(); 2]).seal();
            let key = Some(switching.iter().map(|x| x * (1.0 + noise::ETA)).collect());
            let all = places(level, special);
            let mut c = zeros(all.len());
            pairs(&mut c).into_par_iter().enumerate().for_each(|(j, halves)| {
                for (s, out) in halves.into_iter().enumerate() {
                    for i in 0..10 {
                        let (kernel, shift) = (&cx.kernels[all[j]], &wires[i / 5].0[i % 5][s][j]);
                        if sign(i) > 0 { kernel.add(out, shift) } else { kernel.sub(out, shift) }
                    }
                }
            });
            let sum = Ciphertext { c, level, factor: x[0].factor, e: x[0].e, bound: None };
            let sum = cx.step_down(sum, special, 0, Some(Before { v, key, sub: false }));
            if q % 2 == 1 { self.apply(&sum, SHIFT_ZETA11 + 4) } else { sum }
        };
        let parts: Vec<Ciphertext> = (0..4).into_par_iter().map(part).collect();
        let (mut x0, mut x1) = (self.add(&parts[0], &parts[1]), self.add(&parts[2], &parts[3]));

        // Each butterfly sends (x0, x1) to (x0 + m(x1), x0 - m(x1)), for the seven rotations and the two
        // inversions.
        for key in ROTATE..=INVERT_ZETA5 {
            let image = self.apply(&x1, key);
            x1 = cx.add(&x0, &image, true);
            cx.add_assign(&mut x0, &image, false);
        }
        [x0, x1]
    }
}

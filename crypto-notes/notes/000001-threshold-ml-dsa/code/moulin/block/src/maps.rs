//! The two linear maps of the nonce, each with its transpose for the final check: the sums along lines under the public
//! signs, and the mixer.
use moulin_core::field::{Fp, P};
use moulin_core::secret::Secret;
use moulin_lines::paley::Paley;
use moulin_lines::profile::{DIVISOR, KINDS, Profile, SHORT};
use moulin_lines::signs::bit;
use moulin_lines::sums::factors;
use moulin_mpc::program::outside::Linear;
use moulin_mpc::toss::Coin;

/// Direction a reads the stream (64 + a, 0) of toss 1. The engine's projections read the first numbers 1 to 3.
const FIRST_STREAM: usize = 64;

/// From the signs on points and the lines' first and second own signs to the short sums and then the long sums.
pub struct Lines {
    profile: Profile,
    public: Vec<u8>,
}

impl Lines {
    /// The map under the public signs of toss 1.
    pub fn new(profile: Profile, toss: &Coin) -> Self {
        let (size, mut public) = (profile.direction_bytes(), vec![0; profile.public_bytes()]);
        for a in 0..profile.directions {
            toss.stream(FIRST_STREAM + a, 0).fill(&mut public[size * a..size * (a + 1)]);
        }
        Self { profile, public }
    }

    /// The bits of the public signs, direction after direction.
    #[cfg(any(test, feature = "vectors"))]
    pub fn public(&self) -> &[u8] {
        &self.public
    }

    /// Adds the weights of the lines (a; b, c), by c, to their points on the levels from up to to. A point lies on one
    /// line of each direction, so its sum stays below 2^64.
    fn spread(
        &self,
        sums: &mut [u64],
        on: &[Fp],
        kinds: &[usize],
        a: usize,
        b: usize,
        from: usize,
        to: usize,
    ) {
        let (p, q) = (&self.profile, self.profile.prime);
        for k in from..to {
            let (start, row, shift) = (p.point(k, (b + a * k) % q, 0), p.row(a, k, b), a * a * k % q);
            let mut weights = [0; KINDS + 1];
            for kind in 0..KINDS {
                weights[kind] = p.weight(kind, k);
            }
            for c in 0..q {
                let (z, value) = (c + shift, on[c].value());
                let signed = if bit(&self.public, row, c) == 1 { P - value } else { value };
                sums[start + if z < q { z } else { z - q }] += weights[kinds[c]] * signed;
            }
        }
    }
}

impl Linear for Lines {
    fn apply(&self, signs: &[Fp]) -> Secret<Vec<Fp>> {
        let (mut short, long) = factors(&self.profile, &self.public, signs);
        short.extend_from_slice(&long);
        short
    }

    fn transpose(&self, outputs: &[Fp]) -> Vec<Fp> {
        let (p, q, lines) = (&self.profile, self.profile.prime, self.profile.lines());
        let (scale, mut sums) = (Fp::reduce(DIVISOR).inv(), vec![0; p.points()]);
        let (mut short, mut long, mut kinds) = (vec![Fp::ZERO; q], vec![Fp::ZERO; q], vec![0; q]);
        for ab in 0..p.directions * q {
            let (a, b) = (ab / q, ab % q);
            for c in 0..q {
                kinds[c] = p.kind(a, q * b + c);
                if kinds[c] < KINDS {
                    let l = p.place(a, q * b + c);
                    (short[c], long[c]) = (scale * outputs[l], outputs[lines + l]);
                }
            }
            self.spread(&mut sums, &short, &kinds, a, b, 0, SHORT);
            self.spread(&mut sums, &long, &kinds, a, b, SHORT, p.levels);
        }
        let mut out = Vec::with_capacity(p.outer());
        for i in 0..sums.len() {
            out.push(Fp::reduce(sums[i]));
        }
        let own = [scale * Fp::reduce(p.own_short), Fp::reduce(p.own_long)];
        for l in 0..2 * lines {
            out.push(own[l / lines] * outputs[l]);
        }
        out
    }

    fn reads(&self, output: usize) -> Option<Vec<usize>> {
        let (p, lines) = (&self.profile, self.profile.lines());
        let (l, kept) = (output % lines, p.plane() * (p.mixed + 1) - p.dropped());
        let place = if l < kept { l } else { l + p.dropped() };
        let (a, i) = (place / p.plane(), place % p.plane());
        let (from, to) = if output < lines { (0, SHORT) } else { (SHORT, p.levels) };
        let mut read = vec![p.points() + output];
        for k in from..to {
            if p.weight(p.kind(a, i), k) != 0 {
                read.push(p.meets(a, i / p.prime, i % p.prime, k));
            }
        }
        Some(read)
    }
}

/// From the entries of all lines to the first values of U times them, one for each coordinate of the block.
pub struct Mixer {
    paley: Paley,
    lines: usize,
    coordinates: usize,
}

impl Mixer {
    /// The tables of U.
    pub fn new(profile: &Profile) -> Self {
        Self {
            paley: Paley::new(profile.lines()),
            lines: profile.lines(),
            coordinates: profile.coordinates(),
        }
    }
}

impl Linear for Mixer {
    fn apply(&self, entries: &[Fp]) -> Secret<Vec<Fp>> {
        Secret::new(self.paley.apply(entries)[..self.coordinates].to_vec())
    }

    /// U less the identity is skew, so the transpose of U is twice the identity less U.
    fn transpose(&self, outputs: &[Fp]) -> Vec<Fp> {
        let mut all = vec![Fp::ZERO; self.lines];
        all[..self.coordinates].copy_from_slice(outputs);
        let mixed = self.paley.apply(&all);
        for l in 0..self.lines {
            all[l] = all[l] + all[l] - mixed[l];
        }
        all
    }

    fn reads(&self, _: usize) -> Option<Vec<usize>> {
        None
    }
}

#[cfg(test)]
mod tests;

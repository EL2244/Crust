//! The secret exponential E = K ln 2 + e_J in score units: K counts the leading ones of a chain of fair bits, so that
//! P(K = i) = 2^-(i + 1) below the chain's length, and e_J is one of the 128 points of the comb. A chain of ones only
//! gives a value far from every window. The engine of glaze-engine makes the values on shares; exponential
//! and share make them in the clear, for a dealer in tests, with far alone where the engine gives far + e_J.
use crate::draw::Draw;
use crate::normal;
use crate::params::P;
use crate::params::UNITS_PER_LN2;
use crate::tables::COMB;
use glaze_proof::Fp;

/// Half of P from the middle of the window. A chain of ones gives far (far + e_J on the engine), which meets
/// the window only at totals over P/2 - W/2 - ln 2 (11.4 nats) from zero, an event that the proof counts.
pub fn far(level: i64, window: i64) -> u64 {
    ((level + window / 2) as u64 + P / 2) % P
}

/// One value of E, modulo P. It reads the whole comb and picks by masks.
pub fn exponential(d: &mut Draw, chain: usize, far: u64) -> u64 {
    let mut k = 0u64;
    let mut open = 1u64;
    for _ in 0..chain {
        open &= d.u64();
        k += open;
    }
    let j = d.u64() & 127;
    let mut point = 0u64;
    for i in 0..COMB.len() {
        point |= normal::zero(j ^ i as u64) & COMB[i];
    }
    let near = add(k * UNITS_PER_LN2, point);
    near ^ (normal::zero(open ^ 1) & (near ^ far))
}

/// Additive shares modulo P of a value among t parties.
pub fn share(d: &mut Draw, value: u64, t: usize) -> Vec<u64> {
    let mut out = Vec::with_capacity(t);
    let mut last = Fp::new(value);
    for _ in 1..t {
        let s = d.below(P);
        last -= Fp::new(s);
        out.push(s);
    }
    out.push(last.to_u64());
    out
}

/// a + b mod P.
pub fn add(a: u64, b: u64) -> u64 {
    (Fp::new(a) + Fp::new(b)).to_u64()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The masks pick what the specification's formula gives, on both sides of a chain of ones, and shares add up.
    #[test]
    fn exponential_follows_the_specification() {
        let (mut d, mut e) = (Draw::new("glaze/test", &[b"comb"]), Draw::new("glaze/test", &[b"comb"]));
        let mut seen = [0; 2];
        for chain in [0, 1, 2, 13, 22] {
            for _ in 0..500 {
                let bits: Vec<u64> = (0..chain).map(|_| e.u64() & 1).collect();
                let k = bits.iter().take_while(|&&b| b == 1).count();
                let point = COMB[(e.u64() % 128) as usize];
                let want = if k == chain { 12345 } else { (k as u64 * UNITS_PER_LN2 + point) % P };
                assert_eq!(exponential(&mut d, chain, 12345), want);
                seen[(k == chain) as usize] += 1;
            }
        }
        assert!(seen[0] > 500 && seen[1] > 500);
        assert_eq!(share(&mut d, P - 1, 5).iter().sum::<u64>() % P, P - 1);
    }
}

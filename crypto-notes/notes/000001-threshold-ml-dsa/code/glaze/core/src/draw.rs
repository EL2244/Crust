//! Expansion of seeds into random values: each purpose has its own label "glaze/purpose", and each stream absorbs its
//! inputs with their lengths, so that no two inputs give one stream.
use core::hint::black_box;
use mldsa::keccak::Stream;
use mldsa::keccak::Xof;

fn absorb_inputs(x: &mut Xof, inputs: &[&[u8]], from: usize) {
    if from < inputs.len() {
        x.absorb_string(inputs[from]);
        absorb_inputs(x, inputs, from + 1);
    }
}

/// The sponge after a label and a list of inputs.
pub(crate) fn labelled(label: &str, inputs: &[&[u8]]) -> Xof {
    let mut x = Xof::labelled(label.as_bytes());
    absorb_inputs(&mut x, inputs, 0);
    x
}

/// A stream of random bytes for one purpose.
pub struct Draw(Stream);

impl Draw {
    /// The stream for a label and a list of inputs.
    pub fn new(label: &str, inputs: &[&[u8]]) -> Draw {
        Draw(labelled(label, inputs).finish())
    }

    /// Fills a buffer.
    pub fn fill(&mut self, out: &mut [u8]) {
        self.0.squeeze(out);
    }

    /// Eight bytes as a number.
    pub fn u64(&mut self) -> u64 {
        let mut b = [0u8; 8];
        self.0.squeeze(&mut b);
        u64::from_le_bytes(b)
    }

    /// A uniform value in [0, n), by rejection below 2^64 - (2^64 mod n), for a public n from 1 to 2^63. The value
    /// kept does not depend on the number of tries, which is opened, and is reduced with no division.
    pub fn below(&mut self, n: u64) -> u64 {
        debug_assert!(n > 0 && n <= 1 << 63);
        let m = (1u128 << 64) / n as u128;
        loop {
            let x = self.u64();
            if ct::open((x as u128) < m * n as u128) {
                // x m / 2^64 falls short of x / n by less than 1, so r is below 2 n.
                let r = x.wrapping_sub((((x as u128).wrapping_mul(m) >> 64) as u64).wrapping_mul(n));
                let (less, borrow) = r.overflowing_sub(n);
                return less.wrapping_add(n & black_box(borrow as u64).wrapping_neg());
            }
        }
    }

    /// 32 bytes.
    pub fn key(&mut self) -> [u8; 32] {
        let mut b = [0u8; 32];
        self.0.squeeze(&mut b);
        b
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn below_follows_the_specification() {
        for n in [1u64, 2, 3, 32, 78, crate::params::P, (1 << 63) - 1, (1 << 62) + 1, 1 << 63] {
            let (mut d, mut e) = (Draw::new("glaze/test", &[b"below"]), Draw::new("glaze/test", &[b"below"]));
            let limit = (1u128 << 64) - (1u128 << 64) % n as u128;
            for _ in 0..2000 {
                let x = core::iter::repeat_with(|| e.u64()).find(|&x| (x as u128) < limit).unwrap();
                assert_eq!(d.below(n), x % n);
            }
        }
    }
}

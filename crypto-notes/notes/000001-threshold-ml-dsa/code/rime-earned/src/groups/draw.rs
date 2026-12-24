//! The hashes of Glaze's keys on small groups and of its key generation, under their labels.
use crate::prime::PRIME;
use crate::wipe::Wiped;
use core::hint::black_box;
use mldsa::Stream;
use mldsa::Xof;

fn named(family: &[u8], label: &[u8]) -> Xof {
    Xof::labelled(&crate::pack::join(family, label))
}
/// Hk: its parts follow one another, with lengths that the description fixes.
pub(crate) fn hk(label: &[u8]) -> Xof {
    named(b"glaze/key-", label)
}

/// The input of H_x, in which each part follows its length.
pub(crate) struct Input(Xof);
/// H_x.
pub(crate) fn hx(label: &[u8]) -> Input {
    Input(named(b"glaze-groups/", label))
}
impl Input {
    pub(crate) fn part(mut self, x: &[u8]) -> Self {
        self.0.absorb_string(x);
        self
    }
    pub(crate) fn stream(self) -> Draw {
        Draw(self.0.finish())
    }
    /// The first N bytes, written in place in a holder.
    pub(crate) fn secret<const N: usize>(self) -> Wiped<[u8; N]> {
        let mut out = Wiped::new([0; N]);
        self.0.finish().squeeze(&mut out.0[..]);
        out
    }
    pub(crate) fn public(self) -> [u8; 64] {
        self.0.digest64()
    }
}

/// A stream of random bytes.
pub(crate) struct Draw(Stream);
impl Draw {
    pub(crate) fn fill(&mut self, out: &mut [u8]) {
        self.0.squeeze(out);
    }
    fn word(&mut self) -> u64 {
        let mut b = [0u8; 8];
        self.0.squeeze(&mut b);
        u64::from_le_bytes(b)
    }
    /// A uniform value below p', by rejection of words from the last multiple of p' on. The number of tries may show.
    pub(crate) fn below_prime(&mut self) -> u32 {
        let (n, m) = (u64::from(PRIME), (1u128 << 64) / u128::from(PRIME));
        let mut x = self.word();
        while !ct::open(u128::from(x) < m * u128::from(n)) {
            x = self.word();
        }
        // x m / 2^64 falls short of x / n by less than 1, so r is below 2 n.
        let r = x.wrapping_sub(((u128::from(x).wrapping_mul(m) >> 64) as u64).wrapping_mul(n));
        let less = r.wrapping_sub(n);
        less.wrapping_add(n & black_box(less >> 63).wrapping_neg()) as u32
    }
}

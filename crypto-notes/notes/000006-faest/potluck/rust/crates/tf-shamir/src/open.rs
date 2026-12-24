//! Openings. `k` shared bits travel as one shared element of GF(2^k), so a share is no longer than
//! the secret. The honest shares fix the polynomial, so a receiver notices any wrong share.

use crate::code::Code;
use tf_core::bits::{bytes, bytes_mut};
use tf_core::{BitMatrix, ct};
use tf_net::{Net, Result, cheat, ensure};

/// The matrices that openings need. Here a matrix of shares has `k` rows per party.
pub struct Opener {
    planes: usize,
    /// `t + 1`.
    threshold: usize,
    packing: BitMatrix,
    interpolation: BitMatrix,
}

impl Opener {
    pub fn new(code: &Code) -> Self {
        Self {
            planes: code.planes(),
            threshold: code.degree + 1,
            packing: code.packing(),
            interpolation: code.interpolation(),
        }
    }

    /// Opens words to everybody in one round, at `n - 1` times their length per party.
    /// Like the other openings, this returns them followed by some zeros.
    pub fn directly(&self, net: &mut Net, planes: &[&[u64]]) -> Result<BitMatrix> {
        let own = self.pack(planes, planes[0].len().div_ceil(self.planes));
        Ok(self.exchange(net, &own)?.1)
    }

    /// Opens words to everybody in two rounds, at less than four times their length per party.
    ///
    /// They are cut into `t + 1` parts, which are extended to a polynomial of degree `t`. Each party
    /// reconstructs one of its `n` values and tells the others, who check the degree again.
    pub fn in_parts(&self, net: &mut Net, planes: &[&[u64]]) -> Result<BitMatrix> {
        let words = planes[0].len().div_ceil(self.planes * self.threshold);
        let part = |part: usize| {
            let rest = planes.iter().map(|plane| plane.get(part * self.planes * words..).unwrap_or_default());
            self.pack(&rest.collect::<Vec<_>>(), words)
        };
        let parts: Vec<_> = (0..self.threshold).map(part).collect();
        let parts = BitMatrix::stack(&parts.iter().collect::<Vec<_>>());
        let extended = BitMatrix::stack(&[&parts, &parts.mix_rows(&self.interpolation)]);
        let share = |party: usize| extended.select_rows(party * self.planes..(party + 1) * self.planes);
        net.peers().try_for_each(|peer| net.send(peer, bytes(share(peer).words())))?;
        let (_, mut value) = self.gather(net, &share(net.me()))?;
        cheat::point_words("shamir: opened part", value.words_mut());
        Ok(self.exchange(net, &value)?.0)
    }

    /// Opens words to `receiver` alone.
    pub fn privately(&self, net: &mut Net, receiver: usize, planes: &[&[u64]]) -> Result<Option<BitMatrix>> {
        let own = self.pack(planes, planes[0].len().div_ceil(self.planes));
        if receiver != net.me() {
            return net.send(receiver, bytes(own.words())).map(|()| None);
        }
        Ok(Some(self.gather(net, &own)?.1))
    }

    /// Opens words one bit to an element, and aborts unless every element is a bit.
    pub fn test_bits(&self, net: &mut Net, planes: &[&[u64]]) -> Result<()> {
        let (_, elements) = self.exchange(net, &self.pack(planes, planes[0].len()))?;
        ensure(elements.words()[planes[0].len()..].iter().all(|&word| word == 0), "shamir: sharings of bits")
    }

    /// This party's shares of the elements whose bits are the first `k` runs of `words` secret words.
    fn pack(&self, planes: &[&[u64]], words: usize) -> BitMatrix {
        let mut bits = BitMatrix::zero(self.planes * self.planes, 64 * words);
        for (index, plane) in planes.iter().enumerate() {
            let length = plane.len().min(self.planes * words);
            bits.words_mut()[index * self.planes * words..][..length].copy_from_slice(&plane[..length]);
        }
        let mut share = bits.mix_rows(&self.packing);
        cheat::point_words("shamir: opening share", share.words_mut());
        share
    }

    fn exchange(&self, net: &mut Net, own: &BitMatrix) -> Result<(BitMatrix, BitMatrix)> {
        net.peers().try_for_each(|peer| net.send(peer, bytes(own.words())))?;
        self.gather(net, own)
    }

    /// Receives all shares and checks their degree. Returns the first `t + 1`, and the secret.
    fn gather(&self, net: &mut Net, own: &BitMatrix) -> Result<(BitMatrix, BitMatrix)> {
        let length = own.words().len();
        let mut shares = BitMatrix::zero(net.parties() * self.planes, own.lanes());
        shares.words_mut()[net.me() * length..][..length].copy_from_slice(own.words());
        for peer in net.peers() {
            net.recv_into(peer, bytes_mut(&mut shares.words_mut()[peer * length..][..length]))?;
        }
        let first = shares.select_rows(0..self.threshold * self.planes);
        let (others, expected) =
            (&shares.words()[self.threshold * length..], first.mix_rows(&self.interpolation));
        ensure(
            ct::eq(bytes(others), bytes(&expected.words()[..others.len()])),
            "shamir: degree of an opening",
        )?;
        Ok((first, expected.select_rows(expected.rows() - self.planes..expected.rows())))
    }
}

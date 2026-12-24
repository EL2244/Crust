//! The index first: a body is cut behind its zero bytes, and its rest waits for a showing.
use super::List;
use super::Signer;
use crate::rule;
use crate::view;
use zeroize::Zeroize;
use zeroize::Zeroizing;

impl List {
    /// The zero bytes of a body.
    fn zeros(&self, signer: &Signer) -> usize {
        view::ZEROS * (self.index & signer.holds(rule::ZEROS)) as usize
    }

    /// Appends them. The room of a Step holds them, so the plain point never moves.
    pub(super) fn put_zeros(&self, signer: &Signer, out: &mut Vec<u8>) {
        out.resize(out.len() + self.zeros(signer), 0);
    }

    /// Cuts the covered body that starts at byte start behind the zero bytes at byte at, and keeps the rest.
    pub(super) fn keep_rest(&mut self, signer: &Signer, (start, at): (usize, usize), out: &mut Vec<u8>) {
        if self.index {
            let end = at + self.zeros(signer);
            if !signer.holds(rule::REST_CHAIN) {
                view::wrap(&self.d, self.accept.len(), &self.chain, &mut out[start..]);
                view::wrap(&self.d, self.accept.len(), &self.chain, &mut out[start..end]);
            }
            self.rests.push(out[end..].to_vec());
            out[end..].zeroize();
            out.truncate(end);
        }
    }

    /// Moves the rest of a position out, or gives nothing.
    pub fn take_rest(&mut self, position: usize) -> Zeroizing<Vec<u8>> {
        let held = position < self.rests.len();
        Zeroizing::new(if held { core::mem::take(&mut self.rests[position]) } else { Vec::new() })
    }
}

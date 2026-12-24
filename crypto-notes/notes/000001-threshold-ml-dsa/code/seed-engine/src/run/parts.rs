//! A party's steps on parts of replies.
use super::*;

impl Run {
    /// Takes a place of a part. The reply enters by the polynomial that is zero at those who do not see it.
    pub(super) fn take_part(
        &mut self,
        place: usize,
        reply: &[u8],
        at: &mut usize,
        parts: &mut [Xof],
    ) -> Result<(), Abort> {
        let step = &self.plan.steps[place];
        let (Some(mask), Some(out)) = (step.mask, step.out) else { return Err(Abort::Order) };
        let mut points = core::mem::replace(&mut self.store.points[mask.0], Data::None);
        let (len, words) = (step.replied(self.me), step.count.div_ceil(64));
        if let (Data::Words(x), true) = (&mut points, len > 0) {
            let shown = wire::take_bits(&reply[*at..*at + len], step.count)?;
            let factor = self.small.phi_at(step.unseen, self.me, self.plan.terms.slot(step.slot));
            parts[step.part].absorb(&reply[*at..*at + len]);
            for i in 0..x.len() {
                x[i] ^= shown[i % words] & (((factor >> (i / words)) & 1) as u64).wrapping_neg();
            }
        }
        *at += len;
        self.store.points[out.0] = points;
        Ok(())
    }

    /// The chain takes the hash of each part, from rest where this party does not see the part.
    pub(super) fn close_parts(&self, unseen: &[Set], mut parts: Vec<Xof>, rest: &[u8], chain: &mut Xof) {
        parts.reverse();
        for i in 0..unseen.len() {
            if let (Some(part), true) = (parts.pop(), self.holds(rule::PART_HASHES)) {
                let own = part.digest64();
                chain.absorb(if (unseen[i] >> self.me) & 1 == 1 { &rest[..64] } else { &own });
            }
        }
    }
}

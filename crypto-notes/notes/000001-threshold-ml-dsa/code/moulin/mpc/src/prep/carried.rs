//! Round 3 of a session whose engine multiplies by carries.
use super::*;
use crate::carries;
use crate::layout::SLOTS;

impl<E: Engine> Prep<E> {
    /// The state before round 1, for a design whose tasks name the way to multiply. Other designs call new or
    /// long. New does not build on an engine with carries, and neither new nor this call builds on the long
    /// engine. The name is the caller's duty, and the refusals come in a build, not in cargo check.
    ///
    /// ```
    /// use moulin_mpc::{engine::Carried, layout::Layout, prep::Prep};
    /// Prep::<Carried>::named(&Layout::new(2, &[[0, 1]], &[], 3, 0));
    /// ```
    /// ```compile_fail
    /// use moulin_mpc::{engine::Carried, layout::Layout, prep::Prep};
    /// Prep::<Carried>::new(&Layout::new(2, &[[0, 1]], &[], 3, 0));
    /// ```
    pub fn named(layout: &Layout) -> Self {
        const { assert!(!E::LONG, "the long engine serves no design that names its tasks by carries") };
        fresh!(layout)
    }

    /// Appends the padded shares of the opened slots to the digits, and sets the kept shares there to zero.
    pub(super) fn send_opened(
        &self,
        channel: &Channel,
        mut data: Data,
        mut products: Secret<Vec<Fp>>,
    ) -> (Data, Secret<Vec<Fp>>) {
        if !E::CARRIES {
            return (data, products);
        }
        let (shown, first) = (self.layout.shown_ranges(), self.layout.products().start);
        let mut opened = Secret::new(Vec::with_capacity(self.layout.shown_count()));
        for r in 0..shown.len() {
            for place in shown[r].start..shown[r].end {
                opened.push(products[place - first]);
                products[place - first] = Fp::ZERO;
            }
        }
        pad_openings(channel, &mut opened);
        data[0].extend_from_slice(&write_values(&opened));
        (data, products)
    }

    /// After E2 on sums, a signer takes Q1 times its carries from its shares of hidden slots.
    pub(super) fn take_carried(
        &mut self,
        channel: &Channel,
        landed: &Landed,
        at: usize,
    ) -> Result<(), Abort> {
        if channel.is_party {
            let (mut engine, signers) = (due(self.engine.take())?, landed.senders(at));
            engine.projected(landed, at)?;
            self.engine = Some(engine);
            let (held, first) =
                (carries::held(&self.layout, channel.place, signers), self.layout.products().start);
            let handed = carries::read(landed.private(at), SLOTS * held.len(), signers);
            for k in 0..held.len() {
                let wrapped = E::slots(signers, &handed[SLOTS * k..SLOTS * (k + 1)]);
                for i in 0..SLOTS {
                    let slot = SLOTS * held[k] + i;
                    if !self.layout.shown(first + slot) {
                        self.products[slot] = self.products[slot] - wrapped[i];
                    }
                }
            }
        }
        self.program.take_products(&self.products, &landed.values(at));
        self.products = Secret::new(Vec::new());
        Ok(())
    }

    /// Decode: the opened products, and then the carries for each signer. The sums hold those of the digits, and then
    /// those of the shares of opened slots.
    pub(super) fn hand_carried(&self, signers: usize, sums: &[u64]) -> Vec<Vec<Fp>> {
        let (count, first) = (self.layout.products().len(), self.layout.products().start);
        let (mut carried, mut opened) = (Vec::with_capacity(count), Vec::with_capacity(sums.len() - count));
        for k in 0..count {
            carried.push((sums[k] + signers as u64 - 1) / signers as u64);
        }
        for p in 0..self.layout.pairs() {
            let shown = self.layout.opened_in(p);
            if !shown.is_empty() {
                let wrapped = E::slots(signers, &carried[SLOTS * p..SLOTS * (p + 1)]);
                for r in 0..shown.len() {
                    for place in shown[r].start..shown[r].end {
                        let sum = Fp::reduce(sums[count + opened.len()]);
                        opened.push(sum - wrapped[place - first - SLOTS * p]);
                    }
                }
            }
        }
        let mut out = vec![opened];
        for signer in 0..signers {
            let (held, mut values) = (carries::held(&self.layout, signer, signers), Vec::new());
            for k in 0..held.len() {
                for i in 0..SLOTS {
                    values.push(Fp::reduce(carried[SLOTS * held[k] + i]));
                }
            }
            out.push(values);
        }
        out
    }
}

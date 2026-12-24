//! The prover's transcript under the inner hash, as specs/aggregate-proof-system.md, section 2 defines it.
//! It re-exports the shared items of `circuits::boolean::transcript`, so paths into this module reach both.
//! A `Prover` writes proof words and absorbs them in the order in which the verifier reads them.
//! It can also run over an `Outer` transcript, whose coins are elements of two words.
pub use circuits::boolean::transcript::*;

use crate::boolean::field::E;
use crate::boolean::field::ED;

use crate::boolean::merkle::DIG;

use crate::outer::hash::ARITY;
use crate::outer::hash::MSG;

use crate::outer::hash::NO_SALT;
use crate::outer::hash::Salt;
use crate::outer::sha_lanes::Hash;
/// A transcript whose coins are elements of two words, over which a `Prover` can run.
pub trait Outer: Send {
    /// Sends words into this transcript.
    fn send(&mut self, w: &[u64]);
    /// Draws one word.
    fn word(&mut self) -> u64;
    /// Writes a nonce for the grinding value `grind`.
    fn nonce(&mut self, grind: u32);
    /// Embeds an element of two words in the field `E`.
    fn embed(&self, z: [u64; 2]) -> E;
    /// Sets the point `rho` of the map from `E` onto elements of two words.
    fn set_map(&mut self, rho: [u64; 2]);
    /// Maps `e` onto an element of two words, under the point that `set_map` set.
    fn project(&self, e: E) -> [u64; 2];
    /// Returns the transcript as `Any`, so that a caller can recover its type.
    fn into_any(self: Box<Self>) -> Box<dyn core::any::Any>;
}
/// An `Outer` transcript that writes a round's nonce, unless `grind` or `draw_word` settles the round first.
struct Sub {
    outer: Box<dyn Outer>,
    /// The grinding value of each nonce that `open_round` writes, unless `next` overrides it.
    each: u32,
    /// The grinding value of the next nonce that `open_round` writes, and of that one only.
    next: Option<u32>,
    /// True once words have come since the last draw or nonce, so that `open_round` writes a nonce.
    fresh: bool,
}
impl Sub {
    /// Writes the round's nonce if words have come since the last draw.
    fn open_round(&mut self) {
        if core::mem::take(&mut self.fresh) {
            self.outer.nonce(self.next.take().unwrap_or(self.each))
        }
    }
    /// Draws two words, and opens a round first if one is due.
    fn coin(&mut self) -> [u64; 2] {
        self.open_round();
        [self.outer.word(), self.outer.word()]
    }
}
/// The prover's transcript: it writes the proof and draws the challenges.
pub struct Prover {
    /// The outer transcript that gives the coins, or `None` under the inner hash.
    sub: Option<Sub>,
    sponge: Sponge,
    /// The salt of the proof's trees.
    trees: Salt,
    /// The proof's words. Under an outer transcript only hints are kept here, and other words go to it.
    pub proof: Vec<u64>,
    /// The lie of the thread that made the transcript.
    #[cfg(test)]
    lie: crate::Lie,
}
impl Challenger for Prover {
    fn sponge(&mut self) -> &mut Sponge {
        assert!(self.sub.is_none(), "this transcript has no sponge of its own");
        &mut self.sponge
    }
    fn observe(&mut self, w: &[u64]) {
        if let Some(s) = &mut self.sub {
            // Observed words follow from the transcript, so they are not sent. The next draw opens a round.
            s.fresh = true;
            return;
        }
        for x in w {
            self.sponge.absorb(*x);
        }
    }
    fn challenge(&mut self) -> E {
        match &mut self.sub {
            Some(s) => {
                let z = s.coin();
                s.outer.embed(z)
            }
            None => E(self.sponge.squeeze_n()),
        }
    }
    fn challenges(&mut self, n: usize) -> Vec<E> {
        if self.sub.is_some() {
            return (0..n).map(|_| self.challenge()).collect();
        }
        self.sponge.chals_long(n)
    }
}
impl Prover {
    /// A transcript at `level`, keyed by the words `known` that the verifier holds, with no salt for trees.
    pub fn keyed(level: u64, known: &[u64]) -> Prover {
        Prover {
            sub: None,
            trees: NO_SALT,
            sponge: Sponge::keyed(level, known),
            proof: vec![],
            #[cfg(test)]
            lie: crate::LIE.get(),
        }
    }
    /// The salt of the proof's trees.
    pub fn salt(&self) -> Salt {
        self.trees
    }
    /// A transcript at `level` under `salt`, which also salts the proof's trees.
    pub fn salted(level: u64, salt: &Salt) -> Prover {
        Prover {
            sub: None,
            trees: *salt,
            sponge: Sponge::salted(level, salt),
            proof: vec![],
            #[cfg(test)]
            lie: crate::LIE.get(),
        }
    }
    /// A transcript whose coins come from `outer`.
    ///
    /// A round grinds `each`, or the value of `grind_next`, unless `grind` or `draw_word` settles it first.
    pub fn over(outer: Box<dyn Outer>, each: u32) -> Prover {
        let mut p = Prover::salted(0, &NO_SALT);
        p.sub = Some(Sub { outer, each, next: None, fresh: true });
        p
    }
    /// Returns the outer transcript, if this transcript runs over one.
    pub fn into_outer(self) -> Option<Box<dyn Outer>> {
        self.sub.map(|s| s.outer)
    }
    /// Sets the grinding value of the next round under an outer transcript, and does nothing otherwise.
    pub fn grind_next(&mut self, grind: u32) {
        if let Some(s) = &mut self.sub {
            s.next = Some(grind)
        }
    }
    /// Draws the point of the map onto two words under an outer transcript, and does nothing otherwise.
    pub fn draw_map(&mut self) {
        if let Some(s) = &mut self.sub {
            let rho = s.coin();
            s.outer.set_map(rho)
        }
    }
    /// Sets the point of the map to `rho` under an outer transcript, and does nothing otherwise.
    pub fn set_map(&mut self, rho: [u64; 2]) {
        if let Some(s) = &mut self.sub {
            s.outer.set_map(rho)
        }
    }
    /// Writes elements with all their words.
    ///
    /// Under an outer transcript this takes no map.
    pub fn write_whole(&mut self, e: &[E]) {
        if self.sub.is_none() {
            return self.write_all(e);
        }
        for x in e {
            self.write_words(&x.0)
        }
    }
    /// Draws an element with all its words from the outer transcript, or a plain challenge otherwise.
    pub fn challenge_whole(&mut self) -> E {
        match &mut self.sub {
            Some(s) => {
                s.open_round();
                E(crate::boolean::arr::from_fn(|_| s.outer.word()))
            }
            None => self.challenge(),
        }
    }
    /// Draws one word, with no nonce before it.
    pub fn draw_word(&mut self) -> u64 {
        match &mut self.sub {
            Some(s) => {
                s.fresh = false;
                s.outer.word()
            }
            None => self.sponge.squeeze(),
        }
    }
    /// Writes words to the proof and absorbs them, or sends them to the outer transcript.
    pub fn write_words(&mut self, w: &[u64]) {
        if let Some(s) = &mut self.sub {
            s.fresh = true;
            return s.outer.send(w);
        }
        #[cfg(test)]
        let w = &self.told(w)[..];
        self.observe(w);
        self.proof.extend_from_slice(w);
    }
    /// The words that go out in place of these under the lie.
    #[cfg(test)]
    fn told(&self, w: &[u64]) -> Vec<u64> {
        let told = |(at, word)| word ^ u64::from(self.lie == crate::Lie::Word(at));
        (self.proof.len()..).zip(w).map(told).collect()
    }
    /// Writes one element.
    ///
    /// Under the inner hash it never straddles a call. Under an outer transcript it goes through the map.
    pub fn write(&mut self, e: E) {
        if let Some(s) = &self.sub {
            let z = s.outer.project(e);
            return self.write_words(&z);
        }
        self.sponge.room(ED);
        self.write_words(&e.0)
    }
    /// Writes elements one by one with `write`.
    pub fn write_all(&mut self, e: &[E]) {
        for x in e {
            self.write(*x)
        }
    }
    /// Writes a list limb-major, as `ReadList` reads it, with a call after each run of up to `MSG` words.
    pub fn write_list(&mut self, e: &[E]) {
        if let Some(s) = &self.sub {
            let z: Vec<[u64; 2]> = e.iter().map(|x| s.outer.project(*x)).collect();
            let w: Vec<u64> = (0..2).flat_map(|l| z.iter().map(move |x| x[l])).collect();
            return self.write_words(&w);
        }
        self.sponge.boundary();
        for l in 0..ED {
            for blk in e.chunks(MSG) {
                let w: Vec<u64> = blk.iter().map(|x| x.0[l]).collect();
                self.write_words(&w);
                self.sponge.call();
            }
        }
    }
    /// Writes whole digests from a call boundary, `ARITY` digests to a call, as `ReadDigests` reads them.
    ///
    /// It panics if `keyed` made the transcript. It is not for one that `over` made, and does not check that.
    pub fn write_com(&mut self, w: &[u64]) {
        assert!(
            Hash::of_level(self.sponge.level) == Hash::Keccak12,
            "write_com is written for the inner hash only"
        );
        assert!(w.len().is_multiple_of(DIG));
        self.sponge.boundary();
        for blk in w.chunks(ARITY * DIG) {
            self.write_words(blk);
            self.sponge.call();
        }
    }
    /// Adds words to the proof without absorbing them.
    pub fn hint(&mut self, w: &[u64]) {
        self.proof.extend_from_slice(w)
    }
    /// Grinds `bits` bits, as `Grind` does: it writes a nonce, then squeezes the word that the nonce must
    /// pass.
    ///
    /// Zero bits do nothing.
    pub fn grind(&mut self, bits: u32) {
        if let Some(s) = self.sub.as_mut().filter(|_| bits > 0) {
            s.fresh = false;
            return s.outer.nonce(bits);
        }
        if bits > 0 {
            self.grind_nonce(bits);
            self.sponge.squeeze();
        }
    }
    /// With no `Outer` and `bits > 0`, writes a nonce so the caller's next squeeze ends in `bits` zero bits.
    pub fn grind_nonce(&mut self, bits: u32) {
        if bits == 0 {
            return;
        }
        let n = match self.sponge.trial() {
            Some(t) => crate::outer::transcript::grind_trials(&t, bits as usize),
            None => {
                let (st, pos) = self.sponge.d.clone().grind_input();
                crate::outer::transcript::grind_search(&st, pos, bits as usize)
            }
        };
        self.write_words(&[n]);
    }
}
#[cfg(feature = "wide")]
impl crate::outer::exponent::cell::sumcheck::Tr for Prover {
    fn send_e(&mut self, e: &[crate::outer::field::E]) {
        for x in e {
            self.write(E(x.0))
        }
    }
    fn chal(&mut self) -> crate::outer::field::E {
        crate::outer::field::E(self.challenge().0)
    }
}

#[cfg(all(test, feature = "wide", not(feature = "small")))]
mod tests {
    use super::*;
    use crate::outer::{context::Native, field::CheckRng, transcript::Verifier};

    #[test]
    fn the_prover_draws_as_the_verifier_does() {
        let (mut r, mut p) = (CheckRng::new(1), Prover::salted(1, &NO_SALT));
        let (es, list) = (r.es(5), r.es(20));
        p.observe(&[9]);
        p.write_words(&[1, 2]);
        es.iter().for_each(|e| p.write(E(e.0)));
        let mut drawn = p.challenges(3);
        p.write_list(&list.iter().map(|e| E(e.0)).collect::<Vec<_>>());
        p.write_com(&[4; 3 * DIG]);
        p.grind(4);
        let word = p.draw_word();
        drawn.extend((0..9).map(|_| p.challenge()));
        let c = &mut Native::new();
        let mut v = Verifier::new_const(c, &p.proof, 1);
        v.absorb(c, &crate::outer::field::E::from_k(9));
        v.read_ks(c, 2);
        assert_eq!(v.read_es(c, 5), es);
        let mut again = v.chals(c, 3);
        assert_eq!(v.read_list(c, 20), list);
        v.read_digests(c, 3);
        v.grind(c, 4);
        assert_eq!(v.chal_k(c).0[0], word);
        again.extend(v.chals(c, 9));
        assert!(again.iter().map(|e| e.0).eq(drawn.iter().map(|e| e.0)) && v.consumed() == p.proof.len())
    }
}

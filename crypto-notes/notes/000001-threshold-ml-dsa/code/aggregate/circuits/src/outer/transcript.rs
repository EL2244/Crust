//! The two transcripts behind one interface: the inner transcript on p12 (aggregate-proof-system.md, section
//! 2) and the rounds of the outer hash (section 3), with the arithmetic of nonces.
use super::hash::ARITY;
use super::hash::CTR_LANE;
use super::hash::MSG;
use super::hash::NO_SALT;
use super::hash::SQ;
use super::hash::Salt;
use super::hash::call_input;
use super::hash::iv_transcript;
use super::sha_lanes::Chain;
use super::sha_lanes::Single;
use super::sha_lanes::Strings;
use super::sha_lanes::Trial;
use super::sha_lanes::frame::LEVEL3_DIGEST;
use super::sha_lanes::frame::OUTER_DIGEST;
use super::sha_lanes::statement_key;
use crate::outer::field::E;
use crate::outer::field::ED;
use crate::outer::keccak::Digest;
use crate::outer::keccak::HW;
use crate::outer::keccak::p12;
#[cfg(all(feature = "wide", not(feature = "small")))]
mod verifier;
#[cfg(all(feature = "wide", not(feature = "small")))]
pub use verifier::*;

/// The state of a transcript. With a key it runs the outer rounds, and has no call boundaries.
#[derive(Clone)]
pub struct Duplex {
    /// `cv`: the output from whose capacity the next call goes on.
    st: [u64; 25],
    /// The input of the last call.
    inp: [u64; 25],
    pend: [u64; MSG],
    np: usize,
    called: bool,
    buf: [u64; 25],
    s: usize,
    j: u64,
    chain: Option<Chain>,
    level3: bool,
}
impl Duplex {
    /// `Init(tag)` with the zero salt.
    pub fn new(tag: u64) -> Self {
        Self::salted(tag, &NO_SALT)
    }
    /// `Init(tag)` under a salt.
    pub fn salted(tag: u64, salt: &Salt) -> Self {
        Self {
            st: iv_transcript(tag, salt),
            inp: [0; 25],
            pend: [0; MSG],
            np: 0,
            called: false,
            buf: [0; 25],
            s: 0,
            j: 0,
            chain: None,
            level3: false,
        }
    }
    /// The rounds of an outer proof under its key and system byte.
    pub fn keyed(key: &[u64; 8], class: u8) -> Self {
        Self { chain: Some(Chain::keyed(Single, Strings::Outer, key, class)), ..Self::new(0) }
    }
    /// The same for the form near category 3, whose digests are wider and whose nonces are whole words.
    pub fn keyed_level3(key: &[u64; 8], class: u8) -> Self {
        Self { level3: true, ..Self::keyed(key, class) }
    }
    /// With a key, the state from which the calls of the proof's trees start.
    pub fn tree_start(&self) -> Option<[u64; 8]> {
        self.chain.as_ref().map(|c| *c.tree_start())
    }
    /// Whether the transcript has a key.
    pub fn is_outer(&self) -> bool {
        self.chain.is_some()
    }
    /// Whether it is that of the form near category 3.
    pub fn is_level3(&self) -> bool {
        self.level3
    }
    /// Words of a digest that it absorbs.
    pub fn digest_words(&self) -> usize {
        match (self.is_outer(), self.level3) {
            (false, _) => HW,
            (true, false) => OUTER_DIGEST,
            (true, true) => LEVEL3_DIGEST,
        }
    }
    /// With a key, the open round, for trials of a nonce.
    pub fn trial(&self) -> Option<Trial> {
        self.chain.as_ref().map(Chain::trial)
    }
    /// The rounds of a transcript near category 3, for the build over the other field, which shares their type.
    fn into_chain(self) -> Chain {
        assert!(self.level3, "only a transcript of the category 3 format is handed over");
        self.chain.expect("the category 3 format runs on a chain")
    }
    /// The transcript near category 3 that goes on from these rounds.
    fn on_chain(chain: Chain) -> Self {
        Self { chain: Some(chain), level3: true, ..Self::new(0) }
    }
    #[inline(always)]
    fn cur(&self) -> &[u64; 25] {
        if self.j == 0 { &self.st } else { &self.buf }
    }
    /// `Flush`. It does nothing under a key, where a round ends at the first draw after new words.
    pub fn call(&mut self) {
        if self.is_outer() {
            return;
        }
        self.inp = call_input(&self.st, &self.pend[..self.np]);
        self.st = p12(self.inp);
        (self.np, self.s, self.j, self.called) = (0, 0, 0, true);
    }
    /// `Absorb`.
    #[inline]
    pub fn absorb(&mut self, w: u64) {
        if let Some(chain) = &mut self.chain {
            return chain.absorb(w);
        }
        if self.np == MSG {
            self.call()
        }
        self.pend[self.np] = w;
        self.np += 1;
    }
    /// `Boundary`.
    pub fn boundary(&mut self) {
        if self.np > 0 {
            self.call()
        }
    }
    /// Flushes if fewer than `k` words are free in the pending call.
    pub fn room(&mut self, k: usize) {
        if self.np + k > MSG {
            self.call()
        }
    }
    /// `Squeeze(n)`: the first `n` words of the result.
    pub fn squeeze(&mut self, n: usize) -> [u64; SQ] {
        assert!((1..=SQ).contains(&n));
        if let Some(chain) = &mut self.chain {
            let mut o = [0u64; SQ];
            o[..n].fill_with(|| chain.squeeze());
            return o;
        }
        if self.np > 0 || !self.called {
            self.call()
        } else if self.s + n > SQ && self.j == 31 {
            panic!("a run of squeezes leaves its class of 32 calls")
        } else if self.s + n > SQ {
            self.j += 1;
            let mut x = self.inp;
            x[CTR_LANE] ^= self.j;
            self.buf = p12(x);
            self.s = 0;
        }
        let mut o = [0u64; SQ];
        o[..n].copy_from_slice(&self.cur()[self.s..self.s + n]);
        self.s += n;
        o
    }
    /// The input of the call that would absorb a nonce next, and the nonce's lane.
    pub fn grind_input(&mut self) -> ([u64; 25], usize) {
        assert!(!self.is_outer(), "a keyed transcript grinds by trial");
        if self.np == MSG {
            self.call()
        }
        (call_input(&self.st, &self.pend[..self.np]), self.np)
    }
    /// Draws an element.
    pub fn chal(&mut self) -> E {
        let w = self.squeeze(ED);
        E(crate::outer::arr::from_fn(|i| w[i]))
    }
    /// Draws a word.
    pub fn chal_k(&mut self) -> u64 {
        self.squeeze(1)[0]
    }
    /// Draws a word and tests it against a grinding value.
    pub fn grind_ok(&mut self, bits: usize) -> bool {
        bits == 0 || passes(self.chal_k(), bits)
    }
}
/// The low `bits` bits.
#[inline]
pub fn mask(bits: usize) -> u64 {
    if bits >= 64 { u64::MAX } else { (1u64 << bits) - 1 }
}

/// `thr` of section 3: `floor(2^(8 - e/8))`.
pub const EIGHTHS: [u64; 8] = [256, 234, 215, 197, 181, 165, 152, 139];
/// Whether a drawn word passes the grinding value `g + 64 e`.
#[inline]
pub fn passes(w: u64, grind: usize) -> bool {
    let g = grind & 63;
    w & mask(g) == 0 && (grind < 64 || w >> g & 255 < EIGHTHS[grind >> 6])
}
/// Minus the binary logarithm of the chance that a uniform word passes.
pub fn grind_bits(grind: usize) -> f64 {
    (grind & 63) as f64 + 8.0 - (EIGHTHS[grind >> 6] as f64).log2()
}

/// Whether this build is over one of the smaller fields, where nonces go before rounds.
pub const SMALL: bool = cfg!(feature = "small");
/// The bits of the smaller field of the form near category 3.
pub const SMALL_BITS: usize = 192;
/// Bits of a nonce for `g` whole bits of grinding. No nonce passes with chance `e^-32`.
pub const fn pow_width(g: usize) -> usize {
    assert!(g <= 58);
    g + 5
}

/// Bits of a nonce for the value `g + 64 e`: one more where eighths thin the passing words.
pub const fn nonce_width(grind: usize) -> usize {
    pow_width(grind & 63) + (grind >= 64) as usize
}
/// The grinding value of `Pow(deg)`.
#[cfg(any(feature = "wide", feature = "small"))]
pub const fn outer_pow(deg: usize) -> usize {
    deg.next_power_of_two().trailing_zeros() as usize + super::params::OUTER_TARGET
        - 64 * super::params::OUTER_ED
}

/// The grinding bits before a round of degree `deg` near category 3.
#[cfg(any(feature = "wide", feature = "small"))]
pub const fn level3_pow_bits(deg: usize) -> usize {
    (deg.next_power_of_two().trailing_zeros() as usize + super::params::LEVEL3_TARGET)
        .saturating_sub(SMALL_BITS)
}

/// A transcript that writes the proof while it hashes.
#[derive(Clone)]
pub struct Prover {
    /// The state.
    pub d: Duplex,
    /// The tag of the transcript and of the proof's trees.
    pub tag: u64,
    /// The salt of the transcript and of the proof's trees.
    pub salt: Salt,
    /// The words sent so far.
    pub out: Vec<u64>,
    /// Set if a nonce had no solution or a draw was unusable. The caller starts again with another counter
    /// word.
    pub failed: bool,
    /// The block of nonces, packed from bit 0 up.
    pub block: Vec<u64>,
    /// The bits of the block in use.
    pub block_bits: usize,
}
impl Prover {
    /// A prover with the zero salt.
    pub fn new(tag: u64) -> Self {
        Self::salted(tag, &NO_SALT)
    }
    /// A prover under a salt.
    pub fn salted(tag: u64, salt: &Salt) -> Self {
        Self {
            d: Duplex::salted(tag, salt),
            tag,
            salt: *salt,
            out: Vec::new(),
            failed: false,
            block: Vec::new(),
            block_bits: 0,
        }
    }
    /// The prover of a proof under the outer hash. The words that the verifier knows give its key, and are
    /// absorbed.
    pub fn keyed(class: u8, level3: bool, known: &[u64]) -> Self {
        let key = statement_key(&Single, Strings::Outer, class, known);
        let d = if level3 { Duplex::keyed_level3(&key, class) } else { Duplex::keyed(&key, class) };
        let mut p = Self { d, ..Self::new(0) };
        p.absorb(known);
        p
    }
    /// Absorbs words that the verifier knows.
    pub fn absorb(&mut self, w: &[u64]) {
        for &x in w {
            self.d.absorb(x)
        }
    }
    /// The prover in parts whose types the build over the other field shares.
    pub fn into_parts(self) -> (Chain, u64, Vec<u64>) {
        (self.d.into_chain(), self.tag, self.out)
    }
    /// The prover that [`Prover::into_parts`] gave.
    pub fn from_parts((chain, tag, out): (Chain, u64, Vec<u64>)) -> Self {
        Self {
            d: Duplex::on_chain(chain),
            tag,
            salt: NO_SALT,
            out,
            failed: false,
            block: Vec::new(),
            block_bits: 0,
        }
    }
    /// Appends a nonce to the block.
    pub fn pack_nonce(&mut self, nonce: u64, bits: usize) {
        assert!(bits < 64 && nonce >> bits == 0);
        let at = self.block_bits % 64;
        self.block_bits += bits;
        self.block.resize(self.block_bits.div_ceil(64), 0);
        let last = self.block.len() - 1;
        if at + bits > 64 {
            self.block[last - 1] |= nonce << at;
            self.block[last] |= nonce >> (64 - at)
        } else {
            self.block[last] |= nonce << at
        }
    }
    /// The proof: the block of nonces, then the words sent.
    pub fn into_outer_words(self) -> Vec<u64> {
        [self.block, self.out].concat()
    }
    fn put(&mut self, x: u64) -> u64 {
        #[cfg(feature = "cheat")]
        let x = crate::cheat::word(x);
        self.out.push(x);
        x
    }
    /// Absorbs and writes words.
    pub fn send(&mut self, w: &[u64]) {
        for &x in w {
            let x = self.put(x);
            self.d.absorb(x)
        }
    }
    /// Absorbs and writes elements. None straddles a call.
    pub fn send_e(&mut self, es: &[E]) {
        for e in es {
            self.d.room(ED);
            for &w in &e.0 {
                let x = self.put(w);
                self.d.absorb(x)
            }
        }
    }
    /// Absorbs and writes a list, limb-major.
    pub fn send_list(&mut self, es: &[E]) {
        self.d.boundary();
        for l in 0..ED {
            for blk in es.chunks(MSG) {
                for e in blk {
                    let x = self.put(e.0[l]);
                    self.d.absorb(x)
                }
                self.d.call()
            }
        }
    }
    /// Absorbs and writes digests.
    pub fn send_digests(&mut self, ds: &[Digest]) {
        self.d.boundary();
        for blk in ds.chunks(ARITY) {
            for dg in blk {
                for &w in &dg[..self.d.digest_words()] {
                    let x = self.put(w);
                    self.d.absorb(x)
                }
            }
            self.d.call()
        }
    }
    /// Writes words and absorbs none.
    pub fn hint(&mut self, w: &[u64]) {
        self.out.extend_from_slice(w)
    }
    /// `Boundary`.
    pub fn boundary(&mut self) {
        self.d.boundary()
    }
    /// Draws an element.
    pub fn chal(&mut self) -> E {
        self.d.chal()
    }
    /// Draws `n` elements.
    pub fn chals(&mut self, n: usize) -> Vec<E> {
        (0..n).map(|_| self.chal()).collect()
    }
    /// Draws a word.
    pub fn chal_k(&mut self) -> u64 {
        self.d.chal_k()
    }
    /// One draw and its repeated squares, `n` in all.
    pub fn power_point(&mut self, n: usize) -> Vec<E> {
        core::iter::successors(Some(self.chal()), |t| Some(t.sq())).take(n).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_key_of_a_proof_is_the_known_answer() {
        let known = [1, 2, 3, 4, 5, 6, 7, 8, 0, 65535, 7, 8];
        assert_eq!(statement_key(&Single, Strings::Outer, 24, &known)[0].swap_bytes(), 0xc4f5_825f_19ac_40d6);
    }

    #[test]
    fn a_grinding_value_counts_bits_and_eighths() {
        assert!(passes(0xff << 4, 4) && !passes(8, 4));
        assert!(passes(233 << 4, 4 + 64) && !passes(234 << 4, 4 + 64));
        assert_eq!((nonce_width(17), nonce_width(17 + 64)), (22, 23));
        #[cfg(any(feature = "wide", feature = "small"))]
        assert_eq!((outer_pow(3), outer_pow(5)), (16, 17));
    }

    #[test]
    fn draws_go_on_in_counted_buffers() {
        let mut t = Duplex::new(5);
        t.absorb(7);
        let mut input = call_input(&iv_transcript(5, &NO_SALT), &[7]);
        assert_eq!(t.squeeze(SQ)[..], p12(input)[..SQ]);
        input[CTR_LANE] ^= 1;
        assert_eq!(t.squeeze(SQ)[..], p12(input)[..SQ]);
    }

    #[cfg(all(feature = "wide", not(feature = "small")))]
    #[test]
    fn prover_and_verifier_draw_alike() {
        let (mut r, mut p) = (crate::outer::field::CheckRng::new(1), Prover::new(5));
        let (es, list) = (r.es(5), r.es(20));
        p.send(&[1, 2, 3]);
        p.send_e(&es);
        let mut drawn = p.chals(3);
        p.send_list(&list);
        p.send_digests(&[[4; HW], [5; HW], [6; HW]]);
        drawn.extend(p.chals(9));
        let mut c = super::super::context::Native::new();
        let mut v = Verifier::new_const(&mut c, &p.out, 5);
        v.read_ks(&mut c, 3);
        assert_eq!(v.read_es(&mut c, 5), es);
        let mut again = v.chals(&mut c, 3);
        assert_eq!(v.read_list(&mut c, 20), list);
        v.read_digests(&mut c, 3);
        again.extend(v.chals(&mut c, 9));
        assert_eq!((again, v.consumed()), (drawn, p.out.len()));
    }
}

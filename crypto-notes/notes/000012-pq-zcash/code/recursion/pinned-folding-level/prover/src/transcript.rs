//! The Fiat-Shamir transcript of the baseline, with the whole output blocks of D1 as an option.
use crate::block::upper_output;
use prover::circuit::*;
use prover::hash::*;
pub use prover::verify::Rd;

pub struct Transcript {
    pub st: Dv,
    last: Vec<Kv>,
    step: u64,
    squeezed: u64,
    tag: u64,
    level: Kv,
    whole: bool,
}
impl Transcript {
    /// level is the recursion level, below 16, which enters every tweak
    pub fn new(key: Dv, tag: u64, sid: u64, level: &Kv, whole: bool) -> Transcript {
        Transcript { st: key, last: vec![], step: 0, squeezed: 0, tag: tweak(tag, 0, 0, sid), level: level.scale(1 << 28), whole }
    }
    pub fn level(&self) -> &Kv {
        &self.level
    }
    pub fn next_tweak(&self) -> u64 {
        (self.tag | self.step + 1) ^ self.level.v()
    }
    /// absorbs up to eight words
    pub fn step(&mut self, c: &mut Cx, m: Vec<In>) -> Vec<Kv> {
        let n = m.len();
        let mut it = m.into_iter();
        (self.step, self.squeezed) = (self.step + 1, 0);
        let t = c.ck(self.tag | self.step).xor(&self.level);
        let (iv, o) = c.h(&t, &std::array::from_fn(|i| if i < 4 { In::Wire(&self.st[i]) } else { it.next().unwrap_or(In::Zero) }));
        (self.st, self.last) = (o, iv.to_vec());
        iv[4..4 + n].to_vec()
    }
    pub fn fresh(&mut self, c: &mut Cx, w: &[u64]) -> Vec<Kv> {
        w.chunks(8).flat_map(|ch| self.step(c, ch.iter().map(|&v| In::New(v)).collect())).collect()
    }
    pub fn wired(&mut self, c: &mut Cx, w: &[Kv]) {
        for ch in w.chunks(8) {
            self.step(c, ch.iter().map(In::Wire).collect());
        }
    }
    pub fn elems(&mut self, c: &mut Cx, r: &mut Rd, n: usize) -> Vec<Fv> {
        self.fresh(c, &r.n(3 * n)).chunks(3).map(Fv::pack).collect()
    }
    /// absorbs words with a nonce in the last slot of the last call
    pub fn with_nonce(&mut self, c: &mut Cx, w: &[u64], nonce: u64) -> Vec<Kv> {
        let cut = w.len() - w.len() % 8;
        let mut v = self.fresh(c, &w[..cut]);
        let slot = |i| if i == 7 { In::New(nonce) } else { w.get(cut + i).map_or(In::Zero, |x| In::New(*x)) };
        v.extend(self.step(c, (0..8).map(slot).collect()));
        v.truncate(w.len());
        v
    }
    pub fn challenge(&self) -> Fv {
        Fv::pack(&self.st)
    }
    /// The next output block on the last input: four words, or eight if whole is asked for and D1 is on.
    pub fn more(&mut self, c: &mut Cx, whole: bool) -> Vec<Kv> {
        self.squeezed += 1;
        let t = c.ck(self.tag | self.squeezed << 40 | self.step).xor(&self.level);
        let input = std::array::from_fn(|i| In::Wire(&self.last[i]));
        if !(whole && self.whole) {
            return c.h(&t, &input).1.to_vec();
        }
        // control bit 63 makes cur the upper half of the output
        let value = |i: usize| self.last[i].v();
        let upper = c.digest(&upper_output(t.v(), &std::array::from_fn(value), &std::array::from_fn(|i| value(4 + i))));
        let (lf, bit63) = (c.ck(LF), c.ck(64));
        let lower = c.compress(&t, &lf, &input, Some((&upper, bit63))).1;
        [lower, upper].concat()
    }
    /// at least n challenge words: the state, then further output blocks
    pub fn squeeze(&mut self, c: &mut Cx, n: usize) -> Vec<Kv> {
        let mut w = self.st.to_vec();
        while w.len() < n {
            let whole = n - w.len() > 4;
            w.extend(self.more(c, whole));
        }
        w
    }
}

//! The inner transcript on the verifier's side, in any context.
use super::super::context::Ctx;
use super::super::hash::CAP0;
use super::super::hash::IV_LANE;
use super::super::hash::TAG_BOUND;
use super::*;

/// Reads a proof under the inner transcript. In a circuit each flush is one call. The caller has bounded the
/// tag below `2^16`.
pub struct Verifier<'a, C: Ctx> {
    /// The capacity lanes of `cv`.
    pub(super) cap: Vec<C::V>,
    /// The message words of the last call.
    pub(super) inp_msg: Vec<C::V>,
    pub(super) inp_cap: Vec<C::V>,
    /// The current buffer.
    pub(super) buf: Vec<C::V>,
    pub(super) open: Option<usize>,
    pub(super) pend: Vec<C::V>,
    pub(super) called: bool,
    pub(super) s: usize,
    pub(super) j: u64,
    pub(super) proof: &'a [u64],
    pub(super) pos: usize,
    /// Calls made so far.
    pub calls: usize,
    /// The tag, which the proof's trees take too.
    pub tag: C::V,
}
impl<'a, C: Ctx> Verifier<'a, C> {
    /// `Init(tag)` under the context's salt.
    pub fn new(c: &mut C, proof: &'a [u64], tag: &C::V) -> Self {
        let mut cap = vec![c.zero(); 8];
        if let Some(salt) = c.salt() {
            for (i, x) in salt.iter().enumerate() {
                cap[super::super::hash::salt_lane(i) - CAP0] = x.clone()
            }
        }
        cap[IV_LANE - CAP0] = c.add(tag, &c.ck(super::super::hash::TRANSCRIPT_WORD));
        Verifier {
            cap,
            inp_msg: Vec::new(),
            inp_cap: Vec::new(),
            buf: Vec::new(),
            open: None,
            pend: Vec::new(),
            called: false,
            s: 0,
            j: 0,
            proof,
            pos: 0,
            calls: 0,
            tag: tag.clone(),
        }
    }
    /// The same with a constant tag.
    pub fn new_const(c: &mut C, proof: &'a [u64], tag: u64) -> Self {
        assert!(tag < TAG_BOUND);
        let t = c.ck(tag);
        Self::new(c, proof, &t)
    }
    /// Words read so far, those past the end of the proof among them. The caller compares this with the
    /// proof's length.
    pub fn consumed(&self) -> usize {
        self.pos
    }
    /// One word that is not absorbed; zero past the end.
    pub fn hint(&mut self) -> u64 {
        self.pos += 1;
        self.proof.get(self.pos - 1).copied().unwrap_or(0)
    }
    /// `n` such words.
    pub fn hints(&mut self, n: usize) -> Vec<u64> {
        (0..n).map(|_| self.hint()).collect()
    }
    /// The next `n` words in place; fewer if the proof ends early.
    pub fn hint_slice(&mut self, n: usize) -> &'a [u64] {
        let r = self.rest();
        self.pos += n;
        &r[..n.min(r.len())]
    }
    /// The words not read yet.
    pub fn rest(&self) -> &'a [u64] {
        &self.proof[self.pos.min(self.proof.len())..]
    }
    pub(super) fn call(&mut self, c: &mut C) {
        let id = match self.open.take() {
            Some(i) => i,
            None => c.open_call(),
        };
        for l in 0..8 {
            c.slot_fix(id, CAP0 + l, &self.cap[l])
        }
        let out = c.run_call(id);
        self.calls += 1;
        self.inp_msg = core::mem::take(&mut self.pend);
        self.inp_cap = core::mem::replace(&mut self.cap, out.cap);
        self.buf = out.o.to_vec();
        (self.s, self.j, self.called) = (0, 0, true);
    }
    pub(super) fn slot(&mut self, c: &mut C) -> (usize, usize) {
        if self.pend.len() == MSG {
            self.call(c)
        }
        let id = match self.open {
            Some(i) => i,
            None => {
                let i = c.open_call();
                self.open = Some(i);
                i
            }
        };
        (id, self.pend.len())
    }
    /// Absorbs a word that the circuit holds.
    pub fn absorb(&mut self, c: &mut C, w: &C::V) {
        let (id, i) = self.slot(c);
        c.slot_fix(id, i, w);
        self.pend.push(w.clone())
    }
    /// Absorbs a free word and returns it.
    pub fn absorb_free(&mut self, c: &mut C, m: u64) -> C::V {
        let (id, i) = self.slot(c);
        let v = c.slot_free(id, i, m);
        self.pend.push(v.clone());
        v
    }
    /// `Boundary`.
    pub fn boundary(&mut self, c: &mut C) {
        if !self.pend.is_empty() {
            self.call(c)
        }
    }
    /// Flushes if fewer than `k` words are free in the pending call.
    pub fn room(&mut self, c: &mut C, k: usize) {
        if self.pend.len() + k > MSG {
            self.call(c)
        }
    }
    /// `ReadK`.
    pub fn read_k(&mut self, c: &mut C) -> C::V {
        let m = self.hint();
        self.absorb_free(c, m)
    }
    /// `n` times `ReadK`.
    pub fn read_ks(&mut self, c: &mut C, n: usize) -> Vec<C::V> {
        (0..n).map(|_| self.read_k(c)).collect()
    }
    /// `16 n` words in a loop named `site`. The witness run may record the loop in one pass.
    pub fn read_calls(&mut self, c: &mut C, site: &'static str, n: usize) -> Vec<C::V> {
        if n > 0
            && self.pend.len() == MSG
            && let Some(open) = self.open
            && let Some(words) = self.proof.get(self.pos..self.pos + MSG * n)
            && let Some(done) = c.record_calls(site, words, &self.cap, open)
        {
            let v: Vec<C::V> = words.iter().map(|&x| c.ck(x)).collect();
            let last = core::mem::replace(&mut self.pend, v[MSG * (n - 1)..].to_vec());
            self.inp_msg = if n == 1 { last } else { v[MSG * (n - 2)..MSG * (n - 1)].to_vec() };
            (self.inp_cap, self.cap) = (done.cap_in, done.out.cap);
            self.buf = done.out.o.to_vec();
            (self.open, self.calls) = (Some(done.open), self.calls + n);
            (self.s, self.j, self.called) = (0, 0, true);
            self.pos += MSG * n;
            return v;
        }
        c.each(site, n, |c, _| self.read_ks(c, MSG)).concat()
    }
    /// `ReadE`.
    pub fn read_e(&mut self, c: &mut C) -> C::V {
        self.room(c, ED);
        let w = self.read_ks(c, ED);
        c.join(&w)
    }
    /// `n` times `ReadE`.
    pub fn read_es(&mut self, c: &mut C, n: usize) -> Vec<C::V> {
        (0..n).map(|_| self.read_e(c)).collect()
    }
    /// `ReadList(n)`.
    pub fn read_list(&mut self, c: &mut C, n: usize) -> Vec<C::V> {
        self.boundary(c);
        let w: Vec<Vec<C::V>> = c.each("limb", ED, |c, _| {
            c.each("list", n.div_ceil(MSG), |c, b| {
                let x = self.read_ks(c, MSG.min(n - b * MSG));
                self.call(c);
                x
            })
            .concat()
        });
        (0..n).map(|i| c.join(&w.iter().map(|l| l[i].clone()).collect::<Vec<_>>())).collect()
    }
    /// `ReadDigests(n)`.
    pub fn read_digests(&mut self, c: &mut C, n: usize) -> Vec<[C::V; HW]> {
        self.boundary(c);
        c.each("digests", n.div_ceil(ARITY), |c, b| {
            let v: Vec<[C::V; HW]> = (0..ARITY.min(n - b * ARITY))
                .map(|_| {
                    let d = self.read_ks(c, HW);
                    core::array::from_fn(|i| d[i].clone())
                })
                .collect();
            self.call(c);
            v
        })
        .concat()
    }
    /// `Squeeze(n)`.
    pub fn squeeze(&mut self, c: &mut C, n: usize) -> Vec<C::V> {
        assert!((1..=SQ).contains(&n));
        if !self.pend.is_empty() || !self.called {
            self.call(c)
        } else if self.s + n > SQ && self.j == 31 {
            panic!("a run of squeezes leaves its class of 32 calls")
        } else if self.s + n > SQ {
            self.j += 1;
            let id = c.open_call();
            for (l, w) in self.inp_msg.iter().enumerate() {
                c.slot_fix(id, l, w)
            }
            for l in 0..8 {
                let x = if CAP0 + l == CTR_LANE {
                    c.add(&self.inp_cap[l], &c.ck(self.j))
                } else {
                    self.inp_cap[l].clone()
                };
                c.slot_fix(id, CAP0 + l, &x);
            }
            self.buf = c.run_call(id).o.to_vec();
            self.calls += 1;
            self.s = 0;
        }
        self.s += n;
        self.buf[self.s - n..self.s].to_vec()
    }
    /// `ChalE`.
    pub fn chal(&mut self, c: &mut C) -> C::V {
        let w = self.squeeze(c, ED);
        c.join(&w)
    }
    /// `n` times `ChalE`.
    pub fn chals(&mut self, c: &mut C, n: usize) -> Vec<C::V> {
        (0..n).map(|_| self.chal(c)).collect()
    }
    /// `ChalW`.
    pub fn chal_k(&mut self, c: &mut C) -> C::V {
        self.squeeze(c, 1).pop().unwrap()
    }
    /// Squeezes the words of a digest.
    pub fn digest(&mut self, c: &mut C) -> Vec<C::V> {
        self.squeeze(c, HW)
    }
    /// `Grind(bits)`, with one AND slot.
    pub fn grind(&mut self, c: &mut C, bits: usize) {
        if bits == 0 {
            return;
        }
        self.read_k(c);
        let w = self.chal_k(c);
        assert!(bits < 64, "whole bits of grinding");
        let m = c.and(&w, &c.ck(mask(bits)));
        c.assert_zero_k(&m, "grinding");
    }
}

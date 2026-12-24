//! Small gadgets. Words are elements of GF(2^64), so multiplying by a power of x shifts a word while nothing overflows.
use crate::hash::*;
use base::chk;
use prover::{
    circuit::*,
    field::{kinv, kmul, F},
};

pub struct Gx<'a> {
    pub c: &'a mut Cx,
    /// products a * b = c of words, checked three to a gate
    queue: Vec<[Kv; 3]>,
    pub meter: Vec<(&'static str, usize)>,
    mark: usize,
}
/// One use of a shared hash call: active if gate = 1, with its tweak and the inputs that it fixes.
pub struct Use<'a> {
    pub gate: &'a Kv,
    pub tweak: Kv,
    pub wires: Vec<Option<Kv>>,
}
pub fn some(parts: &[&[Kv]]) -> Vec<Option<Kv>> {
    parts.concat().into_iter().map(Some).collect()
}
pub fn free(n: usize) -> Vec<Option<Kv>> {
    vec![None; n]
}
pub fn zero() -> Kv {
    Kv::default()
}
pub fn zeros(n: usize) -> Vec<Kv> {
    vec![zero(); n]
}
pub fn dv(w: &[Kv]) -> Dv {
    std::array::from_fn(|i| w[i].clone())
}
pub fn sum(w: &[&Kv]) -> Kv {
    w.iter().fold(zero(), |s, x| s.xor(x))
}
/// x >> s, for a word whose low s bits are zero
pub fn shr(x: &Kv, s: u32) -> Kv {
    x.scale(kinv(1 << s))
}
fn pack(w: &[Kv]) -> Fv {
    let mut v = w.to_vec();
    v.resize(3, zero());
    Fv::pack(&v)
}

impl<'a> Gx<'a> {
    pub fn new(c: &'a mut Cx) -> Gx<'a> {
        let mark = c.n.hash;
        Gx { c, queue: vec![], meter: vec![], mark }
    }
    pub fn finish(mut self) -> Vec<(&'static str, usize)> {
        self.flush();
        self.meter
    }
    fn product(&mut self, a: &Kv, b: &Kv, c: &Kv) {
        self.queue.push([a.clone(), b.clone(), c.clone()]);
        if self.queue.len() == 3 {
            self.flush();
        }
    }
    fn flush(&mut self) {
        let queue = std::mem::take(&mut self.queue);
        let at = |i: usize, x: &Kv| pack(&[&zeros(i)[..], &[x.clone()]].concat());
        let right: Vec<Fv> = queue.iter().enumerate().map(|(i, q)| at(i, &q[1])).collect();
        let out = pack(&queue.iter().map(|q| q[2].clone()).collect::<Vec<_>>());
        self.c.dot_eq(&queue.iter().zip(&right).map(|(q, r)| (q[0].f(), r)).collect::<Vec<_>>(), &out);
    }
    /// Charges the calls made since the last mark to a line of the count.
    pub fn count(&mut self, line: &'static str) {
        let n = self.c.n.hash - self.mark;
        self.mark = self.c.n.hash;
        match self.meter.iter_mut().find(|m| m.0 == line) {
            Some(m) => m.1 += n,
            None => self.meter.push((line, n)),
        }
    }
    pub fn k(&self, v: u64) -> Kv {
        self.c.ck(v)
    }
    pub fn word(&mut self, v: u64) -> Kv {
        self.c.word(v)
    }
    pub fn words(&mut self, v: &[u64]) -> Vec<Kv> {
        v.iter().map(|x| self.c.word(*x)).collect()
    }
    pub fn bit(&mut self, v: bool) -> Kv {
        let b = self.word(v as u64);
        self.product(&b, &b, &b);
        b
    }
    /// v, unless a test has set a hint under this name
    pub fn hinted(&self, name: &str, v: bool) -> bool {
        base::hint(name, &[v as u64])[0] == 1
    }
    pub fn not(&self, b: &Kv) -> Kv {
        b.xor(&self.k(1))
    }
    pub fn mul(&mut self, a: &Kv, b: &Kv) -> Kv {
        let c = self.word(kmul(a.v(), b.v()));
        self.product(a, b, &c);
        c
    }
    pub fn bits(&mut self, w: &Kv, n: usize) -> Vec<Kv> {
        let bits: Vec<Kv> = (0..n).map(|i| self.bit(w.v() >> i & 1 == 1)).collect();
        let all = bits.iter().enumerate().fold(zero(), |s, (i, b)| s.xor(&b.scale(1 << i)));
        self.eq("bits", &[all], &[w.clone()]);
        bits
    }
    /// Two bits, not both set, for a position 0, 1 or 2.
    pub fn trit(&mut self, p: u8) -> (Kv, Kv) {
        let (a, b) = (self.bit(p == 1), self.bit(p == 2));
        self.product(&a, &b, &zero());
        (a, b)
    }
    /// n bits of which at most the one at index 'at' is set, from a binary index; none is set if at = None.
    pub fn choice(&mut self, at: Option<usize>, n: usize) -> Vec<Kv> {
        let code = at.map_or(0, |i| i + 1);
        let mut table = vec![self.k(1)];
        for j in 0..(n + 1).next_power_of_two().trailing_zeros() {
            let b = self.bit(code >> j & 1 == 1);
            let hi: Vec<Kv> = table.iter().map(|t| if j == 0 { b.clone() } else { self.mul(t, &b) }).collect();
            table = table.iter().zip(&hi).map(|(t, h)| t.xor(h)).chain(hi.clone()).collect();
        }
        for t in &table[n + 1..] {
            self.c.eqk(t, &zero());
        }
        table[1..=n].to_vec()
    }
    /// The row whose selector is set, or zeros.
    pub fn pick(&mut self, sel: &[Kv], rows: &[Vec<Kv>]) -> Vec<Kv> {
        let out: Vec<u64> =
            (0..rows[0].len()).map(|j| sel.iter().zip(rows).fold(0, |s, (b, r)| s ^ kmul(b.v(), r[j].v()))).collect();
        let out = self.words(&out);
        for j in (0..out.len()).step_by(3) {
            let end = out.len().min(j + 3);
            let packed: Vec<Fv> = rows.iter().map(|r| pack(&r[j..end])).collect();
            self.c.dot_eq(&sel.iter().zip(&packed).map(|(b, r)| (b.f(), r)).collect::<Vec<_>>(), &pack(&out[j..end]));
        }
        out
    }
    /// y if b, else x
    pub fn sel(&mut self, b: &Kv, x: &[Kv], y: &[Kv]) -> Vec<Kv> {
        base::sel(self.c, b, x, y)
    }
    pub fn sel1(&mut self, b: &Kv, x: &Kv, y: &Kv) -> Kv {
        self.mul(b, &x.xor(y)).xor(x)
    }
    pub fn eq(&mut self, name: &'static str, x: &[Kv], y: &[Kv]) {
        assert!(x.len() <= y.len());
        chk(self.c, name, |c| {
            for (a, b) in x.iter().zip(y) {
                c.eqk(a, b);
            }
        });
    }
    pub fn eq_if(&mut self, name: &'static str, g: &Kv, x: &[Kv], y: &[Kv]) {
        assert!(x.len() <= y.len());
        chk(self.c, name, |c| base::eq_if(c, g, x, y));
    }
    pub fn zero_if(&mut self, name: &'static str, g: &Kv, x: &[Kv]) {
        self.eq_if(name, g, x, &zeros(x.len()));
    }
    pub fn implies(&mut self, name: &'static str, g: &Kv, b: &Kv) {
        let n = self.not(b);
        self.zero_if(name, g, &[n]);
    }
    /// If g, the digest is not zero.
    pub fn nonzero_if(&mut self, name: &'static str, g: &Kv, d: &[Kv]) {
        let (lo, hi) = (pack(&d[..3]), d[3].f().clone());
        let (a, b) = if g.v() == 0 {
            (F::ZERO, F::ZERO)
        } else if lo.v.is_zero() {
            (F::ZERO, hi.v.inv())
        } else {
            (lo.v.inv(), F::ZERO)
        };
        let (a, b) = (self.c.elem(a), self.c.elem(b));
        chk(self.c, name, |c| c.dot_eq(&[(&a, &lo), (&b, &hi)], g.f()));
    }
    pub fn and(&mut self, x: &Kv, m: u64) -> Kv {
        base::andc(self.c, x, m)
    }
    pub fn below(&mut self, name: &'static str, x: &Kv, bits: u32) {
        let h = self.and(x, !0 << bits);
        self.eq(name, &[h], &[zero()]);
    }
    /// x + y + carry, which must not overflow
    pub fn add(&mut self, x: &Kv, y: &Kv, carry: &Kv) -> Kv {
        let (s, o, _) = self.c.alu(x, y, carry);
        self.eq("overflow", &[o], &[zero()]);
        s
    }
    /// (x - y mod 2^64, [x >= y])
    pub fn sub(&mut self, x: &Kv, y: &Kv) -> (Kv, Kv) {
        let (f, one) = (self.k(!0), self.k(1));
        let (s, o, _) = self.c.alu(x, &y.xor(&f), &one);
        (s, o)
    }
    pub fn le_if(&mut self, name: &'static str, g: &Kv, x: &Kv, y: &Kv) {
        let ge = self.sub(y, x).1;
        self.implies(name, g, &ge);
    }
    /// 2^(the number with these bits)
    pub fn pow2(&mut self, bits: &[Kv]) -> Kv {
        let f: Vec<Kv> = bits.iter().enumerate().map(|(i, b)| self.k(1).xor(&b.scale(1 ^ 1 << (1 << i)))).collect();
        f[1..].iter().fold(f[0].clone(), |p, x| self.mul(&p, x))
    }
    /// One call; inputs given as None are fresh words taken from 'fresh'. Returns the inputs and the output.
    pub fn call(&mut self, t: &Kv, wires: &[Option<Kv>], fresh: &[u64]) -> ([Kv; 12], Dv) {
        assert!(wires.len() <= 12);
        let mut next = fresh.iter();
        let input: [In; 12] = std::array::from_fn(|i| match wires.get(i) {
            Some(Some(w)) => In::Wire(w),
            Some(None) => In::New(*next.next().unwrap_or(&0)),
            None => In::Zero,
        });
        self.c.h(t, &input)
    }
    pub fn hash(&mut self, t: u64, parts: &[&[Kv]]) -> Dv {
        let t = self.k(t);
        self.call(&t, &some(parts), &[]).1
    }
    /// A call shared by several rules, of which at most one is active. Inputs past a use's list are zero.
    /// A test can replace the inputs by a hint under the check's name.
    pub fn shared(&mut self, name: &'static str, uses: &[Use], fresh: &[u64]) -> ([Kv; 12], Dv) {
        let (mut t, mut value, idle) = (self.k(app(IDLE, 0)), [0; 12], self.k(app(IDLE, 0)));
        for u in uses {
            assert!(u.wires.len() <= 12);
            let d = u.tweak.xor(&idle);
            t = t.xor(&self.mul(u.gate, &d));
            if u.gate.v() == 1 {
                let mut next = fresh.iter();
                for (v, w) in value.iter_mut().zip(&u.wires) {
                    *v = w.as_ref().map_or_else(|| *next.next().unwrap_or(&0), |x| x.v());
                }
            }
        }
        let (input, out) = self.call(&t, &free(12), &base::hint(name, &value));
        for u in uses {
            let fixed = (0..12).filter_map(|i| match u.wires.get(i) {
                Some(None) => None,
                w => Some((input[i].clone(), w.cloned().flatten().unwrap_or_default())),
            });
            let (x, y): (Vec<Kv>, Vec<Kv>) = fixed.unzip();
            self.eq_if(name, u.gate, &x, &y);
        }
        (input, out)
    }
    /// The chain H_dom; returns its input words and its digest.
    pub fn chain(&mut self, dom: u64, wires: &[Option<Kv>], fresh: &[u64]) -> (Vec<Kv>, Dv) {
        let (n, mut s, mut used, mut all) = (wires.len().div_ceil(8), dv(&zeros(4)), 0, vec![]);
        for (i, b) in wires.chunks(8).enumerate() {
            let t = self.k(link(dom, i, i + 1 == n));
            let (input, out) = self.call(&t, &[&some(&[&s])[..], b].concat(), &fresh[used.min(fresh.len())..]);
            used += b.iter().filter(|w| w.is_none()).count();
            all.extend_from_slice(&input[4..4 + b.len()]);
            s = out;
        }
        (all, s)
    }
    pub fn chain_of(&mut self, dom: u64, parts: &[&[Kv]]) -> Dv {
        self.chain(dom, &some(parts), &[]).1
    }
    /// Climbs a ternary tree of fixed domain; returns the digits and the root.
    pub fn climb(&mut self, dom: u64, leaf: &Dv, path: &base::Path, depth: usize) -> (Vec<(Kv, Kv)>, Dv) {
        let (mut cur, mut digits) = (leaf.clone(), vec![]);
        for j in 0..depth {
            let (p, s) = path.get(j).cloned().unwrap_or_default();
            let (d, t) = (self.trit(p), self.k(app(dom, j as u64 + 1)));
            cur = self.c.node(&t, &cur, &d.0, &d.1, [&s[0], &s[1]]);
            digits.push(d);
        }
        (digits, cur)
    }
    /// If g, the tag lies strictly between two adjacent keys of the leaf, which holds three.
    pub fn between(&mut self, g: &Kv, leaf: &[Kv], upper: bool, tag: &Dv) {
        let b = self.bit(upper);
        let ends = self.sel(&b, &leaf[..8], &leaf[4..]);
        let (lo, hi) = (self.c.less(&ends[..4], tag), self.c.less(tag, &ends[4..]));
        self.implies("absent.low", g, &lo);
        self.implies("absent.high", g, &hi);
    }
}

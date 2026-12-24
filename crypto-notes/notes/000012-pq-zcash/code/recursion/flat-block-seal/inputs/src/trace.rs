//! Reads the verifier's circuit, as the merge prover records it, into definitions: what is an input, and what is computed from what.
use prover::{block::*, circuit::*, field::*, hash::LF, verify::*};

/// A sum of 64-bit words (or bits) with coefficients in GF(2^192), sorted by variable.
pub type Form = Vec<(u32, F)>;

#[derive(Clone, Copy, PartialEq, Eq, Debug, PartialOrd, Ord)]
pub enum Kind { Statement, Proof, Sum, Quotient, CallOutput, Product, Monomial }

#[derive(Clone, PartialEq)]
pub enum Def { Unknown, One, Input(Kind), Out, Wired(Form), Bit(u32, u32), Row(usize) }

/// out = sum of products + sum of squares + rest. With no out, the row is a check that this is zero.
#[derive(Clone, Default, PartialEq)]
pub struct Row { pub products: Vec<(Form, Form)>, pub squares: Vec<Form>, pub rest: Form, pub out: Vec<u32>, pub width: usize, pub monomial: bool }

/// The points and coefficients of the two matrix claims.
#[derive(Clone, PartialEq)]
pub struct ClaimForms { pub y: [Form; 2], pub alpha: [Form; 2], pub z: Form, pub xw: Vec<Form>, pub rl: Vec<Form>, pub coef: Vec<Form>, pub xg: Vec<Form>, pub rw: Vec<Form>, pub id: Vec<Form> }

#[derive(Clone)]
pub struct Trace {
    pub one: u32,
    pub def: Vec<Def>,
    pub rows: Vec<Row>,
    /// Key, message and counter of each call.
    pub calls: Vec<Vec<Form>>,
    /// The six selector bits of each call, which copy a digest into the call's input.
    pub select: Vec<Vec<Form>>,
    /// Bits of a word that must be zero.
    pub zero_bits: Vec<(u32, u64)>,
    pub claims: ClaimForms,
    /// Values of all variables in the traced run.
    pub value: Vec<u64>,
}

const PACK: [F; 3] = [F::ONE, F::Y, F::Y2];
pub fn var(call: usize, word: usize) -> u32 { (256 * (call + 1) + word) as u32 }
fn in_k(f: &Form) -> bool { f.iter().all(|e| e.1 .0[1] | e.1 .0[2] == 0) }
pub fn normal(mut f: Form) -> Form {
    f.sort_by_key(|e| e.0);
    let mut o: Form = vec![];
    for e in f {
        match o.last_mut() {
            Some(l) if l.0 == e.0 => l.1 += e.1,
            _ => o.push(e),
        }
    }
    o.retain(|e| !e.1.is_zero());
    o
}

impl Trace {
    fn subst(&self, f: &[(u32, F)]) -> Form {
        normal(f.iter().flat_map(|&(v, c)| match &self.def[v as usize] {
            Def::Wired(g) => g.iter().map(|e| (e.0, e.1 * c)).collect(),
            _ => vec![(v, c)],
        }).collect())
    }
    pub fn is_bit(&self, v: u32) -> bool {
        match self.def[v as usize] { Def::One | Def::Bit(..) => true, Def::Row(r) => self.rows[r].width == 1, _ => false }
    }
    /// Number of bits in the value of a form.
    pub fn width(&self, f: &Form) -> usize {
        if f.iter().all(|e| self.is_bit(e.0) && e.1 == F::ONE) { 1 } else if in_k(f) { 64 } else { 192 }
    }
    pub fn get(&self, val: &[u64], v: u32) -> u64 {
        if let Def::Bit(w, i) = self.def[v as usize] { val[w as usize] >> i & 1 } else { val[v as usize] }
    }
    pub fn eval(&self, val: &[u64], f: &Form) -> F {
        f.iter().fold(F::ZERO, |s, e| s + e.1.mulk(self.get(val, e.0)))
    }
    pub fn eval_row(&self, val: &[u64], r: &Row) -> F {
        let p = r.products.iter().fold(self.eval(val, &r.rest), |s, (a, b)| s + self.eval(val, a) * self.eval(val, b));
        r.squares.iter().fold(p, |s, a| s + self.eval(val, a).sq())
    }
    /// Adds a row. Products with a constant and squares are linear over GF(2), and are set apart.
    pub fn push_row(&mut self, pairs: Vec<(Form, Form)>, mut rest: Form, out: Vec<u32>, monomial: bool) {
        let mut r = Row { out, monomial, ..Row::default() };
        let constant = |f: &Form| f.len() == 1 && f[0].0 == self.one;
        for (a, b) in pairs {
            if a.is_empty() || b.is_empty() { continue; }
            if constant(&a) || constant(&b) {
                let (k, f) = if constant(&a) { (a[0].1, b) } else { (b[0].1, a) };
                rest.extend(f.iter().map(|e| (e.0, e.1 * k)));
            } else if a == b { r.squares.push(a) } else { r.products.push((a, b)) }
        }
        r.rest = normal(rest);
        let forms = r.products.iter().flat_map(|p| [&p.0, &p.1]).chain(&r.squares).chain([&r.rest]);
        r.width = forms.map(|f| self.width(f)).max().unwrap();
        assert!(match r.out.len() { 0 | 3 => true, 1 => r.width <= 64, _ => false });
        if r.out.len() == 3 { r.width = 192; }
        for v in &r.out { self.def[*v as usize] = Def::Row(self.rows.len()); }
        self.rows.push(r);
    }
    /// A new row a * b + rest, with fresh variables.
    pub fn fresh(&mut self, a: &Form, b: &Form, rest: Form) -> Form {
        let p = self.eval(&self.value, a) * self.eval(&self.value, b) + self.eval(&self.value, &rest);
        let n = if self.width(a).max(self.width(b)) == 1 { 1 } else { 3 };
        let out: Vec<u32> = (0..n).map(|i| { self.def.push(Def::Unknown); self.value.push(p.0[i]); self.def.len() as u32 - 1 }).collect();
        self.push_row(vec![(a.clone(), b.clone())], rest, out.clone(), true);
        out.iter().zip(PACK).map(|(v, c)| (*v, c)).collect()
    }

    /// Runs the verifier on (x, proof) in the prover's recording mode. Returns the trace and the verifier's verdict.
    pub fn new(wallet: &Circuit, x: &[u64; 8], proof: &[u64]) -> (Trace, bool) {
        let host = Shape::parse("12,52,1,0,0,0,400,6,14,39,19,5,13,24,21");
        let mut c = Cx::new(Mode::Setup, &host);
        let key = c.digest(&wallet.vk);
        let xs: [Kv; 7] = std::array::from_fn(|i| if i < 5 { c.word(x[1 + i]) } else { Kv::default() });
        let id = c.bits(&xs[4], 0, 8);
        let k = verify_in(&mut c, wallet, key.clone(), &xs, proof);
        let (n, ok) = (c.n.hash, c.ok);
        assert_eq!(c.n.alu, 0);
        let (wit, ci) = c.finish();
        let m = ci.unwrap().top;
        let st = host.stride();
        let value = (0..256 << host.nb).map(|v| if v & 255 < st { wit.w[(v >> 8) * st + (v & 255)] } else { 0 }).collect();
        let none = ClaimForms { y: Default::default(), alpha: Default::default(), z: vec![], xw: vec![], rl: vec![], coef: vec![], xg: vec![], rw: vec![], id: vec![] };
        let mut t = Trace { one: host.one(), def: vec![Def::Unknown; 256 << host.nb], rows: vec![], calls: vec![], select: vec![], zero_bits: vec![], claims: none, value };
        t.def[t.one as usize] = Def::One;
        for w in key.iter().chain(&xs[..5]) { t.def[w.f().lc()[0].0 as usize] = Def::Input(Kind::Statement); }
        for w in k.v1.iter().chain(&k.v2) { t.def[w.f().lc()[0].0 as usize] = Def::Input(Kind::Sum); }
        for b in 0..n { for w in 0..4 { t.def[var(b, J_OUT + w) as usize] = Def::Out; } }

        // Rows b * b = b mark bits.
        let lane: Vec<usize> = (0..m[0].ptr.len()).collect();
        let is_bool = |r: usize| { let a = m[0].row(r); a.len() == 1 && a[0].1 == F::ONE && a == m[1].row(r) && a == m[2].row(r) };
        let mut boolean = vec![false; t.def.len()];
        for &r in &lane { if is_bool(r) { boolean[m[0].row(r)[0].0 as usize] = true; } }
        let lane: Vec<usize> = lane.into_iter().filter(|r| !is_bool(*r)).collect();

        // A linear row is three equations over GF(2^64). Each splits a word into bits, wires an input of a call, or is a check.
        let mut linear = vec![];
        for r in 0..m[3].ptr.len() {
            for i in 0..3 {
                let e: Form = m[3].row(r).iter().map(|e| (e.0, F::k(e.1 .0[i]))).filter(|e| !e.1.is_zero()).collect();
                let open = |v: u32| t.def[v as usize] == Def::Unknown;
                if e.is_empty() || e.len() == 1 && e[0].0 < 256 && open(e[0].0) { continue; } // padding, and the host's unused public words
                if e.iter().any(|x| boolean[x.0 as usize] && open(x.0)) {
                    let (bits, w): (Form, Form) = e.iter().partition(|x| boolean[x.0 as usize]);
                    assert!(w.len() == 1 && w[0].1 == F::ONE && matches!(t.def[w[0].0 as usize], Def::Out | Def::Input(_)));
                    let mut mask = !0;
                    for (b, c) in bits {
                        assert!(t.def[b as usize] == Def::Unknown && c.0[0].is_power_of_two() && mask & c.0[0] != 0);
                        mask ^= c.0[0];
                        t.def[b as usize] = Def::Bit(w[0].0, c.0[0].trailing_zeros());
                    }
                    if mask != 0 { t.zero_bits.push((w[0].0, mask)); }
                    continue;
                }
                let slot = |v: u32| (J_T..J_OUT).contains(&(v as usize & 255)) && v >= 256;
                let pivot = e.iter().filter(|x| slot(x.0) && open(x.0)).max_by_key(|x| x.0 >> 8);
                match pivot {
                    Some(&(p, c)) if e.iter().all(|x| t.def[x.0 as usize] != Def::Out || x.0 >> 8 < p >> 8) => {
                        assert!(c == F::ONE);
                        let rest: Form = e.iter().filter(|x| x.0 != p).cloned().collect();
                        t.def[p as usize] = Def::Wired(t.subst(&rest));
                    }
                    _ => linear.push(e),
                }
            }
        }
        assert!((0..t.def.len()).all(|v| !boolean[v] || matches!(t.def[v], Def::Bit(..))));
        for b in 0..n { for w in J_M..J_CUR { let d = &mut t.def[var(b, w) as usize]; if *d == Def::Unknown { *d = Def::Input(Kind::Proof); } } }

        // Product rows, in an order in which each defines its fresh words. Dot rows go first whenever they can.
        let (mut p, mut q) = (0, 0);
        while p < lane.len() || q < m[S_DC].ptr.len() {
            let open = |t: &Trace, f: &Form| -> Form { f.iter().filter(|e| t.def[e.0 as usize] == Def::Unknown).cloned().collect() };
            let packed = |f: &Form| -> Option<Vec<u32>> { PACK.iter().map(|c| f.iter().find(|e| e.1 == *c).map(|e| e.0)).collect::<Option<Vec<_>>>().filter(|_| f.len() == 3) };
            if q < m[S_DC].ptr.len() {
                let pairs: Vec<_> = (0..8).map(|i| (t.subst(m[S_DA + i].row(q)), t.subst(m[S_DB + i].row(q)))).collect();
                let c = t.subst(m[S_DC].row(q));
                if let (true, Some(o)) = (pairs.iter().all(|x| open(&t, &x.0).is_empty() && open(&t, &x.1).is_empty()), packed(&open(&t, &c))) {
                    t.push_row(pairs, c.into_iter().filter(|e| !o.contains(&e.0)).collect(), o, false);
                    q += 1;
                    continue;
                }
            }
            let [a, b, c] = [0, 1, 2].map(|s| t.subst(m[s].row(lane[p])));
            p += 1;
            if let Some(quotient) = packed(&open(&t, &a)) { for v in quotient { t.def[v as usize] = Def::Input(Kind::Quotient); } }
            assert!(open(&t, &a).is_empty() && open(&t, &b).is_empty());
            let u = open(&t, &c);
            let o = match u.len() { 0 => vec![], 1 => { assert!(u[0].1 == F::ONE); vec![u[0].0] } _ => packed(&u).unwrap() };
            t.push_row(vec![(a, b)], c.into_iter().filter(|e| !o.contains(&e.0)).collect(), o, false);
        }
        for e in linear { let f = t.subst(&e); t.push_row(vec![], f, vec![], false); }

        // Calls. The control word holds the constant length and flags, the bit 1, and six selector bits.
        for b in 0..n {
            let w = |j: usize| t.subst(&[(var(b, j), F::ONE)]);
            let input: Vec<Form> = (J_K..J_K + 4).chain(J_M..J_M + 8).chain([J_T]).map(w).collect();
            let ctl = w(J_LF);
            for e in &ctl { assert!(t.is_bit(e.0) && e.1 .0[0] & !(63 << (CTL + 1)) == if e.0 == t.one { LF | 1 << CTL } else { 0 }); }
            let sel: Vec<Form> = (0..6).map(|h| ctl.iter().filter(|e| e.1 .0[0] >> (CTL + 1 + h) & 1 == 1).map(|e| (e.0, F::ONE)).collect()).collect();
            let cur: Vec<Form> = (0..4).map(|i| w(J_CUR + i)).collect();
            assert!((0..4).all(|i| matches!(t.def[var(b, J_CUR + i) as usize], Def::Wired(_)) == sel.iter().any(|s| !s.is_empty())));
            for i in 0..12 { if !sel[i / 2].is_empty() { t.push_row(vec![(sel[i / 2].clone(), normal([&input[i][..], &cur[i % 4]].concat()))], vec![], vec![], false); } }
            t.calls.push(input);
            t.select.push(sel);
        }
        let rows = t.rows.iter().flat_map(|r| r.products.iter().flat_map(|p| [&p.0, &p.1]).chain(&r.squares).chain([&r.rest]));
        assert!(rows.chain(t.calls.iter().flatten()).flatten().all(|e| !matches!(t.def[e.0 as usize], Def::Unknown | Def::Wired(_))));
        let s = |f: &Fv| t.subst(f.lc());
        let all = |v: &[Fv]| v.iter().map(s).collect::<Vec<_>>();
        t.claims = ClaimForms { y: [s(&Fv::pack(&k.v1)), s(&Fv::pack(&k.v2))], alpha: [s(&k.alpha[0]), s(&k.alpha[1])], z: s(&k.z), xw: all(&k.xw), rl: all(&k.rl),
            coef: all(&k.coef), xg: all(&k.xg), rw: all(&k.rw), id: id.iter().map(|b| s(b.f())).collect() };
        (t, ok)
    }

    pub fn same_circuit(&self, o: &Trace) -> bool {
        self.def == o.def && self.rows == o.rows && self.calls == o.calls && self.zero_bits == o.zero_bits && self.claims == o.claims
    }

    /// The projection: the proof is read from the calls' fresh inputs in order, without copied digests and unused slots of a tree.
    pub fn project(&self, val: &[u64]) -> Vec<u64> {
        let mut p = vec![];
        for (b, (input, sel)) in self.calls.iter().zip(&self.select).enumerate() {
            let t = self.eval(val, &input[12]).0[0];
            let short = t >> 54 & 15 == prover::hash::T_NODE && t >> 40 & 3 == 2;
            for i in 0..12 {
                let fresh = self.def[var(b, if i < 4 { J_K + i } else { J_M + i - 4 }) as usize] == Def::Input(Kind::Proof);
                if fresh && self.eval(val, &sel[i / 2]).is_zero() && !(short && i >= 8) { p.push(val[input[i][0].0 as usize]); }
            }
        }
        p
    }
}

//! A circuit file as a system of equations in the words of a table.
use std::collections::HashMap;

/// An element of F = K[y]/(y^3 + y + 1), where K = GF(2)[x]/(x^64 + x^4 + x^3 + x + 1).
pub type F = [u64; 3];
pub fn kmul(mut a: u64, mut b: u64) -> u64 {
    let mut r = 0;
    while b != 0 {
        r ^= a & 0u64.wrapping_sub(b & 1);
        a = a << 1 ^ 0x1b & 0u64.wrapping_sub(a >> 63);
        b >>= 1;
    }
    r
}
pub fn kinv(a: u64) -> u64 {
    let s = (0..62).fold(a, |s, _| kmul(kmul(s, s), a));
    kmul(s, s)
}
pub fn fmul(a: F, b: F) -> F {
    let mut t = [0; 5];
    for i in 0..3 {
        for j in 0..3 {
            t[i + j] ^= kmul(a[i], b[j]);
        }
    }
    [t[0] ^ t[3], t[1] ^ t[3] ^ t[4], t[2] ^ t[4]]
}
pub fn fadd(a: F, b: F) -> F {
    [a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2]]
}

/// A linear form. Word 0 is the constant 1.
pub type Form = Vec<(u32, F)>;
pub fn tidy(f: &mut Form) {
    f.sort_unstable_by_key(|e| e.0);
    let mut o: Form = Vec::with_capacity(f.len());
    for e in f.iter() {
        match o.last_mut() {
            Some(l) if l.0 == e.0 => l.1 = fadd(l.1, e.1),
            _ => o.push(*e),
        }
    }
    o.retain(|e| e.1 != [0; 3]);
    *f = o;
}
pub fn over_k(f: &Form) -> bool {
    f.iter().all(|e| e.1[1] | e.1[2] == 0)
}
/// The coefficient of y^j.
pub fn part(f: &Form, j: usize) -> Form {
    f.iter().filter(|e| e.1[j] != 0).map(|e| (e.0, [e.1[j], 0, 0])).collect()
}
pub fn constant(f: &Form) -> Option<F> {
    match f[..] {
        [] => Some([0; 3]),
        [(0, c)] => Some(c),
        _ => None,
    }
}

/// The sum of the products equals c.
#[derive(Clone, Default)]
pub struct Eq {
    pub ps: Vec<(Form, Form)>,
    pub c: Form,
    pub k: bool,
}
impl Eq {
    pub fn words(&self) -> impl Iterator<Item = u32> + '_ {
        self.ps.iter().flat_map(|p| p.0.iter().chain(&p.1)).chain(&self.c).map(|e| e.0)
    }
    /// A row in which every product has a factor over K is three equations over K.
    fn split(mut self, o: &mut Vec<Eq>) {
        self.ps.retain(|p| !p.0.is_empty() && !p.1.is_empty());
        if let [(a, b)] = &self.ps[..] {
            // (f0 + f1 y + f2 y^2)^2 = f0^2 + f2^2 y + (f1^2 + f2^2) y^2 tests three bits at once
            let (f, mut c) = ([0, 1, 2].map(|j| part(a, j)), [part(&self.c, 1), part(&self.c, 2)].concat());
            tidy(&mut c);
            if a == b && !over_k(a) && [part(&self.c, 0), c, part(&self.c, 1)] == f {
                return o.extend(f.into_iter().filter(|f| !f.is_empty()).map(|f| Eq {
                    ps: vec![(f.clone(), f.clone())],
                    c: f,
                    k: true,
                }));
            }
        }
        if !self.ps.iter().all(|p| over_k(&p.0) || over_k(&p.1)) {
            return o.push(self);
        }
        for j in 0..3 {
            let ps =
                self.ps.iter().map(|(a, b)| if over_k(b) { (part(a, j), b.clone()) } else { (a.clone(), part(b, j)) });
            let e =
                Eq { ps: ps.filter(|p| !p.0.is_empty() && !p.1.is_empty()).collect(), c: part(&self.c, j), k: true };
            if !e.ps.is_empty() || !e.c.is_empty() {
                o.push(e);
            }
        }
    }
}

#[derive(Clone)]
pub struct Circuit {
    pub id: u64,
    /// the block of the statement, the number of blocks, and the words of a block from 166 on
    pub zb: usize,
    pub cap: usize,
    pub cw: usize,
    pub eqs: Vec<Eq>,
    pub entries: usize,
    pub stored: usize,
    pub rows: [usize; 3],
}
impl Circuit {
    pub fn wide(&self) -> bool {
        self.cw > 42
    }
    /// The number of word j of block u.
    pub fn word(&self, u: usize, j: usize) -> u32 {
        if (u, j) == (self.zb, 168) { 0 } else { (1 + u * self.cw + j - 166) as u32 }
    }
    /// Block and word.
    pub fn place(&self, w: u32) -> (usize, usize) {
        if w == 0 { (self.zb, 168) } else { ((w as usize - 1) / self.cw, (w as usize - 1) % self.cw + 166) }
    }
    /// Eight words of header, then 64 sparse lists (section 4 of the page on the relations).
    pub fn read(path: &str) -> Circuit {
        let b = std::fs::read(path).expect("a circuit file");
        let w: Vec<u64> = b.chunks_exact(8).map(|x| u64::from_le_bytes(x.try_into().unwrap())).collect();
        let (kb, tb) = (w[4] as usize, w[5] as usize);
        let mut c = Circuit {
            id: w[0],
            zb: w[1] as usize,
            cap: w[7] as usize,
            cw: w[3] as usize,
            eqs: vec![],
            entries: 0,
            stored: 0,
            rows: [0; 3],
        };
        let (mut at, mut lists) = (8, vec![]);
        for s in 0..64 {
            let (r, n) = (w[at] as usize, w[at + 1] as usize);
            lists.push((r, at + 2));
            at += 2 + r + 4 * n;
            c.stored += n;
            c.entries += n << if s < 32 { kb } else { 0 };
        }
        assert!(at == w.len());
        let base = |s: usize| lists[s].0 << kb;
        let row = |s: usize, y: usize| -> Form {
            let (l, y, shift) = if y < base(s) { (s, y >> kb, y & ((1 << kb) - 1)) } else { (32 + s, y - base(s), 0) };
            let (r, p) = lists[l];
            if y >= r {
                return vec![];
            }
            let (a, z) = (if y == 0 { 0 } else { w[p + y - 1] as usize }, w[p + y] as usize);
            let entry = |e: &[u64]| {
                let (u, j) = (e[0] as usize >> 8, e[0] as usize & 255);
                let u = if u >= tb { u + shift } else { u };
                assert!(
                    u >= c.zb && u < c.cap && j >= 166 && j < 166 + c.cw,
                    "an entry outside the words 166.. of the blocks after the zone"
                );
                (c.word(u, j), [e[1], e[2], e[3]])
            };
            w[p + r + 4 * a..p + r + 4 * z].chunks_exact(4).map(entry).collect()
        };
        let rows = |s: &[usize]| s.iter().map(|&s| base(s) + lists[32 + s].0).max().unwrap();
        let sums: Vec<usize> = [8].into_iter().chain(16..32).collect();
        let (n, mut eqs) = ([rows(&[0, 1, 2]), rows(&[3]), rows(&sums)], vec![]);
        assert!((0..32).all(|s| s < 4 || s == 8 || s >= 16 || rows(&[s]) == 0));
        (0..n[0]).for_each(|y| Eq { ps: vec![(row(0, y), row(1, y))], c: row(2, y), k: false }.split(&mut eqs));
        (0..n[1]).for_each(|y| Eq { ps: vec![], c: row(3, y), k: false }.split(&mut eqs));
        (0..n[2]).for_each(|y| {
            Eq { ps: (0..8).map(|i| (row(16 + i, y), row(24 + i, y))).collect(), c: row(8, y), k: false }
                .split(&mut eqs)
        });
        (c.eqs, c.rows) = (eqs, n);
        c
    }
}

/// A word as its class plus a constant. Class 0 stands for zero here, so (0, c) is the constant c.
pub type Val = (u32, u64);
pub struct Classes {
    up: Vec<Val>,
}
impl Classes {
    pub fn new(n: usize) -> Classes {
        Classes { up: (0..n as u32).map(|i| (i, (i == 0) as u64)).collect() }
    }
    pub fn find(&mut self, w: u32) -> Val {
        let (p, o) = self.up[w as usize];
        if p == w {
            return (p, o);
        }
        let (r, q) = if p == 0 { (0, 0) } else { self.find(p) };
        self.up[w as usize] = (r, o ^ q);
        (r, o ^ q)
    }
    /// a = b
    pub fn join(&mut self, a: Val, b: Val) -> bool {
        if a.0 == b.0 {
            return false;
        }
        let (hi, lo) = if a.0 > b.0 { (a, b) } else { (b, a) };
        self.up[hi.0 as usize] = (lo.0, hi.1 ^ lo.1);
        true
    }
    fn rewrite(&mut self, f: &mut Form) {
        let mut c = [0; 3];
        for e in f.iter_mut().filter(|e| e.0 != 0) {
            let (r, o) = self.find(e.0);
            if o != 0 {
                c = fadd(c, fmul(e.1, [o, 0, 0]));
            }
            *e = if r == 0 { (0, [0; 3]) } else { (r, e.1) };
        }
        f.push((0, c));
        tidy(f);
    }
    /// Merges words that the linear equations make equal up to a constant, and returns the other equations.
    pub fn reduce(&mut self, mut eqs: Vec<Eq>, mut more: impl FnMut(&mut Classes) -> bool) -> Vec<Eq> {
        loop {
            let (mut changed, mut o) = (false, Vec::with_capacity(eqs.len()));
            let mut seen: HashMap<Form, u32> = HashMap::new();
            for mut e in eqs {
                e.ps.iter_mut().for_each(|p| (self.rewrite(&mut p.0), self.rewrite(&mut p.1)).0);
                let (fixed, ps): (Vec<_>, Vec<_>) =
                    e.ps.into_iter().partition(|p| constant(&p.0).or(constant(&p.1)).is_some());
                for (a, b) in fixed {
                    let (s, f) = if let Some(s) = constant(&a) { (s, b) } else { (constant(&b).unwrap(), a) };
                    e.c.extend(f.iter().map(|x| (x.0, fmul(s, x.1))));
                }
                e.ps = ps;
                self.rewrite(&mut e.c);
                if !e.ps.is_empty() {
                    o.push(e);
                    continue;
                }
                for c in (0..3).map(|j| part(&e.c, j)).filter(|c| !c.is_empty()) {
                    let k = if c[0].0 == 0 { c[0].1[0] } else { 0 };
                    let v: Vec<_> = c.iter().filter(|x| x.0 != 0).collect();
                    match v[..] {
                        [] => {}
                        [x] if x.1[0] == 1 || k == 0 => {
                            let a = self.find(x.0);
                            changed |= self.join(a, (0, k));
                        }
                        [x, y] if x.1[0] == 1 && y.1[0] == 1 => {
                            let (a, b) = (self.find(x.0), self.find(y.0));
                            changed |= self.join(a, (b.0, b.1 ^ k));
                        }
                        _ => {
                            // x = f and y = f give x = y
                            let mut again = false;
                            for x in v.iter().filter(|x| x.1[0] == 1 && v.len() <= 12) {
                                let rest: Form = c.iter().filter(|y| y.0 != x.0).copied().collect();
                                let y = *seen.entry(rest).or_insert(x.0);
                                let (a, b) = (self.find(x.0), self.find(y));
                                again |= self.join(a, b);
                            }
                            changed |= again;
                            o.push(Eq { ps: vec![], c, k: true });
                        }
                    }
                }
            }
            changed |= more(self);
            eqs = o;
            if !changed {
                return eqs;
            }
        }
    }
}

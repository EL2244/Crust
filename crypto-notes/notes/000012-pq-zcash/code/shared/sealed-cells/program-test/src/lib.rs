//! The program test of F.6 of notes/systems/standard-parts-design.md: a second interpreter for the seal's programs,
//! compared with the second verifier on junk proofs. It links no prover and no compiler.
use reference::{blake::compress, field::*, shape::Shape, verify::*};

/// Pairs (word, coefficient), as a range of the program's text.
type Form = std::ops::Range<usize>;
const NONE: usize = u32::MAX as usize;
struct Product {
    at: [usize; 3],
    a: [usize; 3],
    b: [usize; 3],
}
pub struct Program<'a> {
    text: &'a [u64],
    calls: Vec<&'a [u64]>,
    aux: usize,
    forms: Vec<Form>,
    products: Vec<Product>,
    linear: Vec<Form>,
    exports: Vec<Form>,
    reads: Vec<u64>,
    places: Vec<&'a [u64]>,
    /// (constraint, product), sorted, and where each constraint starts
    of: Vec<(usize, usize)>,
    start: Vec<usize>,
}

/// What a run of the interpreter leaves.
pub struct Trace {
    pub words: Vec<u64>,
    /// the value of each constraint
    pub values: Vec<u64>,
    /// constraints that belong to no site, in the program's order
    pub checks: Vec<u64>,
    pub divisions: Vec<(F, F)>,
    pub exports: Vec<F>,
    /// the constraint of each site and the value that its shift should give
    pub sites: Vec<(usize, u64)>,
    /// each word that is cut into bits, plus the sum of its bits as committed
    pub sums: Vec<u64>,
}
/// Which sites to shift, and the seed of the shifts.
#[derive(Clone, Copy, PartialEq)]
pub enum Shift {
    None,
    Words(u64),
    Bits(u64),
}

pub fn stream(seed: u64) -> impl FnMut() -> u64 {
    let mut n = 0;
    let mut block = [0; 16];
    move || {
        if n % 8 == 0 {
            block = compress(&[seed as u32, (seed >> 32) as u32, 0, 0, 0, 0, 0, 0], &[0; 16], n / 8, 0, 0);
        }
        n += 1;
        let i = (n as usize - 1) % 8;
        block[2 * i] as u64 | (block[2 * i + 1] as u64) << 32
    }
}

impl<'a> Program<'a> {
    pub fn parse(w: &'a [u64]) -> Option<Program<'a>> {
        let mut at = 8usize;
        let mut take = |n: u64| {
            let r = at..at.checked_add(usize::try_from(n).ok()?)?;
            at = r.end;
            w.get(r.clone()).map(|s| (s, r))
        };
        let h: Vec<usize> = w.get(..8)?.iter().map(|x| *x as usize).collect();
        if h.iter().any(|x| *x > w.len()) {
            return None;
        }
        let calls = (0..h[0]).map(|_| Some(take(8)?.0)).collect::<Option<Vec<_>>>()?;
        let mut forms = |n: usize| {
            (0..n)
                .map(|_| {
                    let l = take(1)?.0[0];
                    Some(take(l.checked_mul(2)?)?.1)
                })
                .collect::<Option<Vec<Form>>>()
        };
        let (linear, forms, exports) = {
            let f = forms(h[2])?;
            (forms(h[4])?, f, forms(3 * h[5])?)
        };
        let products = (0..h[3])
            .map(|_| {
                let q = take(9)?.0;
                let t = |i: usize| [q[i] as usize, q[i + 1] as usize, q[i + 2] as usize];
                Some(Product { at: t(0), a: t(3), b: t(6) })
            })
            .collect::<Option<Vec<_>>>()?;
        let mut reads = take(6)?.0.to_vec();
        for _ in 0..5 + 4 * h[7].min(2) {
            let n = take(1)?.0[0];
            reads.push(n);
            reads.extend(take(n.checked_mul(2)?)?.0);
        }
        let places = (0..h[6])
            .map(|_| {
                let (k, r) = take(1)?;
                Some(&w[r.start..take(*[2, 2, 1, 2, 2, 4, 4].get(k[0] as usize)?)?.1.end])
            })
            .collect::<Option<Vec<_>>>()?;
        let mut of: Vec<(usize, usize)> = products
            .iter()
            .enumerate()
            .flat_map(|(i, q)| q.at.into_iter().filter(|a| *a != NONE).map(move |a| (a, i)))
            .collect();
        of.sort_unstable();
        of.dedup();
        let mut start = vec![0; h[4] + 1];
        for x in &of {
            *start.get_mut(x.0.checked_add(1)?)? += 1;
        }
        for i in 0..h[4] {
            start[i + 1] += start[i];
        }
        let p = Program { text: w, calls, aux: h[1], forms, products, linear, exports, reads, places, of, start };
        // words that only pad the table are free for the sealer, so no form may read them
        let known = |i: u64| p.committed(i as usize).is_some() || (p.first_public() as u64..=p.one() as u64).contains(&i);
        let inside =
            p.forms.iter().chain(&p.linear).chain(&p.exports).all(|f| w[f.clone()].chunks(2).all(|e| known(e[0])))
                && h[4] <= 1 << 16
                && p.products.iter().all(|q| q.a.iter().chain(&q.b).all(|f| *f == NONE || *f < h[2]));
        (inside && at == w.len() && p.calls.iter().copied().flatten().all(|x| x >> 32 == 0)).then_some(p)
    }
    fn first_aux(&self) -> usize {
        20 * self.calls.len().next_multiple_of(128)
    }
    fn first_public(&self) -> usize {
        self.first_aux() + self.aux.next_multiple_of(2048)
    }
    fn one(&self) -> usize {
        self.first_public() + 8
    }
    fn committed(&self, i: usize) -> Option<usize> {
        (i < 20 * self.calls.len() || (self.first_aux()..self.first_aux() + self.aux).contains(&i)).then_some(i)
    }
    pub fn words(&self) -> usize {
        self.one() + 1
    }
    pub fn constraints(&self) -> usize {
        self.linear.len()
    }
    fn form(&self, f: &Form, w: &[u64]) -> u64 {
        self.text[f.clone()]
            .chunks_exact(2)
            .fold(0, |s, e| s ^ if e[1] == 1 { w[e[0] as usize] } else { kmul(e[1], w[e[0] as usize]) })
    }
    fn element(&self, x: &[usize; 3], w: &[u64]) -> F {
        F(x.map(|f| if f == NONE { 0 } else { self.form(&self.forms[f], w) }))
    }
    fn product(&self, q: &Product, w: &[u64]) -> F {
        self.element(&q.a, w) * self.element(&q.b, w)
    }
    /// kept: products already computed, whose factors are final if the program is in order
    fn value(&self, c: usize, w: &[u64], mut kept: Option<&mut Vec<Option<F>>>) -> u64 {
        self.of[self.start[c]..self.start[c + 1]].iter().fold(self.form(&self.linear[c], w), |s, (_, i)| {
            let q = &self.products[*i];
            let y = match &mut kept {
                Some(k) => *k[*i].get_or_insert_with(|| self.product(q, w)),
                None => self.product(q, w),
            };
            (0..3).filter(|j| q.at[*j] == c).fold(s, |s, j| s ^ y.0[j])
        })
    }
    /// The value of every constraint on arbitrary words.
    pub fn values(&self, w: &[u64]) -> Vec<u64> {
        let mut o: Vec<u64> = self.linear.iter().map(|f| self.form(f, w)).collect();
        for q in &self.products {
            let y = self.product(q, w);
            for j in 0..3 {
                if q.at[j] != NONE {
                    o[q.at[j]] ^= y.0[j];
                }
            }
        }
        o
    }
    /// The exported elements on arbitrary words.
    pub fn exports(&self, w: &[u64]) -> Vec<F> {
        self.exports.chunks(3).map(|f| F([0, 1, 2].map(|j| self.form(&f[j], w)))).collect()
    }
    /// Fills in the words through the list of places. None if a place, a constraint, a bit, a word of a hint or a word of the proof is used twice, or a word of the proof not at all.
    pub fn run(&self, public: &[u64; 8], proof: &[u64], hints: &[F; 4], shift: Shift) -> Option<Trace> {
        let mut w = vec![0; self.words()];
        let (mut set, mut read, mut owned) =
            (vec![false; w.len()], vec![false; proof.len()], vec![false; self.linear.len()]);
        let (mut sites, mut divisions, mut sums) = (vec![], vec![], Vec::<(usize, u64)>::new());
        w[self.first_public()..self.one()].copy_from_slice(public);
        w[self.one()] = 1;
        let mut rnd = stream(match shift {
            Shift::Words(s) | Shift::Bits(s) => s,
            _ => 0,
        });
        let (words, bits) = (matches!(shift, Shift::Words(_)), matches!(shift, Shift::Bits(_)));
        let once = |v: &mut [bool], i: usize| (!std::mem::replace(v.get_mut(i)?, true)).then_some(());
        let (committed, mut hinted) = (|i: usize| self.committed(i), [false; 12]);
        let (mut true_bit, mut cut, mut kept) =
            (vec![None; w.len()], vec![0u64; w.len()], vec![None; self.products.len()]);
        for p in &self.places {
            let p: Vec<usize> = p.iter().map(|x| *x as usize).collect();
            match p[..] {
                [0, word, i] => {
                    once(&mut read, i)?;
                    once(&mut set, committed(word)?)?;
                    w[word] = proof[i];
                }
                [1, word, i] => {
                    once(&mut hinted, i)?;
                    once(&mut set, committed(word)?)?;
                    w[word] = hints.get(i / 3)?.0[i % 3];
                }
                [2, q] => {
                    let (k, x): (Vec<u32>, _) = (self.calls.get(q)?.iter().map(|x| *x as u32).collect(), &w[20 * q..]);
                    if k[..4] != [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a] {
                        return None;
                    }
                    let half = |i: usize| (x[i / 2] >> (32 * (i % 2))) as u32;
                    let o = compress(
                        &std::array::from_fn(half),
                        &std::array::from_fn(|i| half(8 + i)),
                        k[4] as u64 | (k[5] as u64) << 32,
                        k[6],
                        k[7],
                    );
                    for i in 0..8 {
                        once(&mut set, 20 * q + 12 + i)?;
                        w[20 * q + 12 + i] = o[2 * i] as u64 | (o[2 * i + 1] as u64) << 32;
                    }
                }
                [3, word, at] => {
                    once(&mut owned, at)?;
                    once(&mut set, committed(word)?)?;
                    let d = if words { rnd() } else { 0 };
                    w[word] = self.value(at, &w, Some(&mut kept)) ^ d;
                    sites.push((at, d));
                }
                [4, i, first] => {
                    let q = self.products.get(i)?;
                    let (x, den) = match first {
                        1 => (q.a, q.b),
                        0 => (q.b, q.a),
                        _ => return None,
                    };
                    let (den, d) = (self.element(&den, &w), F([0; 3].map(|_| if words { rnd() } else { 0 })));
                    for j in 0..3 {
                        once(&mut owned, q.at[j])?;
                    }
                    let num = F(q.at.map(|c| self.value(c, &w, None)));
                    for j in 0..3 {
                        let [word, 1] = self.text[self.forms.get(x[j])?.clone()] else { return None };
                        let word = word as usize;
                        once(&mut set, committed(word)?)?;
                        w[word] = (num * den.inv() + d).0[j];
                        sites.push((q.at[j], (d * den).0[j]));
                    }
                    divisions.push((num, den));
                }
                [5, word, of, bit, at] => {
                    once(&mut owned, at)?;
                    once(&mut set, committed(word)?)?;
                    let (b, d) = (w.get(of)?.checked_shr(bit as u32)? & 1, if bits { rnd() } else { 0 });
                    w[word] = b ^ d;
                    if cut[of] >> bit & 1 == 1 {
                        return None;
                    }
                    cut[of] |= 1 << bit;
                    if sums.last().is_none_or(|s| s.0 != of) {
                        sums.push((of, w[of]));
                    }
                    sums.last_mut()?.1 ^= kmul(w[word], 1 << bit);
                    true_bit[word] = Some(b as usize);
                    sites.push((at, kmul(d, d) ^ d));
                }
                [6, q, bit, i, at] => {
                    let b = (*true_bit.get(bit)?)?;
                    self.calls.get(q)?;
                    for j in 0..4 {
                        let (child, sibling, d) =
                            (20 * q + 4 + 4 * b + j, 20 * q + 8 - 4 * b + j, if words { rnd() } else { 0 });
                        once(&mut read, i.checked_add(j)?)?;
                        once(&mut owned, at.checked_add(j)?)?;
                        once(&mut set, committed(child)?)?;
                        once(&mut set, committed(sibling)?)?;
                        w[sibling] = proof[i + j];
                        w[child] = self.value(at + j, &w, None) ^ d;
                        if !bits {
                            sites.push((at + j, d));
                        }
                    }
                }
                _ => return None,
            }
        }
        if !read.iter().all(|x| *x) || !(0..w.len()).all(|i| committed(i).is_some() == set[i]) {
            return None;
        }
        let values = self.values(&w);
        let checks = values.iter().zip(&owned).filter(|x| !x.1).map(|x| *x.0).collect();
        let exports = self.exports(&w);
        Some(Trace { words: w, values, checks, divisions, exports, sites, sums: sums.iter().map(|s| s.1).collect() })
    }
}

/// What the test needs besides the program.
pub struct Subject {
    pub shape: Shape,
    pub gen: u64,
    pub id: u64,
    pub length: usize,
}
/// What the second verifier says that a program must return.
pub struct Expected {
    pub checks: Vec<u64>,
    pub divisions: Vec<(F, F)>,
    pub exports: Vec<F>,
    pub reads: Vec<u64>,
    pub accepts: bool,
}
impl Subject {
    pub fn new(shape: Shape, gen: u64, id: u64) -> Subject {
        Subject { length: length(&shape), shape, gen, id }
    }
    pub fn expected(&self, public: &[u64; 8], proof: &[u64], hints: &[F; 4]) -> Expected {
        let (sh, one) = (&self.shape, F::ONE);
        let keys = Keys::registry(self.gen, sh.dom, 0, public[4..].try_into().unwrap());
        let o = run(
            sh,
            keys,
            &[public[0], public[1], public[2], public[3], self.id, 0, 0],
            proof,
            Hints::Given(*hints),
            &Options::default(),
        );
        let mut checks = vec![];
        for (l, v) in sh.levels.iter().enumerate() {
            checks.push(o.grinding[l]);
            checks.extend(vec![0; (v.g + v.t * v.d).div_ceil(64) - 1]);
            checks.extend(o.roots[l]);
        }
        checks.extend(o.closing.0);
        let p: Vec<(F, F)> = (0..4).map(|i| (o.alpha.frob(i), one + o.alpha.frob(i))).collect();
        let mut divisions = vec![(one, o.s6)];
        if sh.region.is_some() {
            divisions.extend(&p);
        }
        divisions.extend(o.rp.iter().map(|x| (one + *x, *x)));
        divisions.extend((0..64).map(|i| (o.s6, o.z + F::k(omega(i)))));
        let mut exports = [
            vec![one],
            lagrange(o.z),
            o.sums.clone(),
            vec![o.alpha, o.alpha.square()],
            o.factors.clone(),
            hints[..if sh.region.is_some() { 4 } else { 2 }].to_vec(),
        ]
        .concat();
        let mut monomials = |x: &[F]| -> Vec<u64> {
            x.chunks(4)
                .flat_map(|g| {
                    let first = exports.len() as u64;
                    exports.extend(
                        (0..1 << g.len())
                            .map(|m| (0..g.len()).filter(|i| m >> i & 1 == 1).map(|i| g[i]).product::<F>()),
                    );
                    [first, g.len() as u64]
                })
                .collect()
        };
        let mut points: Vec<Vec<u64>> =
            [&o.xz[..8], &o.rl, &o.xz[6..], &o.point[..8], &o.point[8..]].map(&mut monomials).to_vec();
        if let Some(r) = sh.region {
            let row: Vec<F> =
                p.iter().map(|x| x.0 * x.1.inv()).chain(o.xq[..4].iter().chain(&o.xq[10..]).copied()).collect();
            let more = [&o.xz[8..8 + r.s], &o.rs[..r.s], &o.xq[4..10], &row].map(&mut monomials);
            points.extend([
                [&points[0][..], &more[0]].concat(),
                [&points[1][..], &more[1]].concat(),
                more[2].clone(),
                more[3].clone(),
            ]);
        }
        let reads = [1, 65, 129, 131, 163, 0]
            .into_iter()
            .chain(points.iter().flat_map(|p| [&[p.len() as u64 / 2], &p[..]].concat()))
            .collect();
        Expected { checks, divisions, exports, reads, accepts: o.accepts() }
    }
    /// (public words, proof, hints) from a seed
    pub fn junk(&self, seed: u64) -> ([u64; 8], Vec<u64>, [F; 4]) {
        let mut r = stream(seed);
        ([0; 8].map(|_| r()), (0..self.length).map(|_| r()).collect(), [0; 4].map(|_| F([0; 3].map(|_| r()))))
    }
}
/// The value test on one input.
pub fn agrees(p: &Program, t: &Trace, e: &Expected) -> bool {
    t.sites.iter().all(|s| t.values[s.0] == 0)
        && t.checks == e.checks
        && t.divisions == e.divisions
        && t.exports == e.exports
        && p.reads == e.reads
}
/// The site test, in two runs. A bit has two constraints: its own, and the one that sums the bits of its word.
pub fn sites(p: &Program, s: &Subject, seed: u64) -> bool {
    let (x, proof, hints) = s.junk(seed);
    let is_sum: Vec<bool> = s
        .shape
        .levels
        .iter()
        .flat_map(|v| [vec![true; (v.g + v.t * v.d).div_ceil(64)], vec![false; 4]].concat())
        .collect();
    [Shift::Words(!seed), Shift::Bits(!seed)].iter().all(|k| {
        p.run(&x, &proof, &hints, *k).is_some_and(|t| {
            t.sites.iter().all(|s| t.values[s.0] == s.1)
                && t.checks.iter().zip(&is_sum).filter(|c| *c.1).map(|c| *c.0).eq(t.sums)
        })
    })
}
/// Junk proofs with the second verifier's values.
pub struct Trials(pub Vec<(([u64; 8], Vec<u64>, [F; 4]), Expected)>);
impl Trials {
    pub fn new(s: &Subject, seed: u64, n: u64) -> Trials {
        Trials(
            (0..n)
                .map(|i| {
                    let j = s.junk(seed + i);
                    let e = s.expected(&j.0, &j.1, &j.2);
                    (j, e)
                })
                .collect(),
        )
    }
    /// Both tests.
    pub fn pass(&self, program: &[u64], s: &Subject, seed: u64) -> bool {
        Program::parse(program).is_some_and(|p| {
            self.0.iter().all(|(j, e)| p.run(&j.0, &j.1, &j.2, Shift::None).is_some_and(|t| agrees(&p, &t, e)))
                && sites(&p, s, seed)
        })
    }
}

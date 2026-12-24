//! Programs: the wallet-proof verifier compiled to a list of BLAKE3 calls, auxiliary words and quadratic constraints (F.1).
//!
//! The compiler records the in-circuit verifier once, as the tower's circuits do, and rewrites what a hash block does there:
//! counters, lengths and flags become constants of the calls, and the choice of a child on a Merkle path becomes four constraints.
use crate::layout::{CALLS, WORDS};
use prover::{block::*, circuit::*, fast::Pv, field::*, hash::*, second, verify::*};
use std::collections::HashMap;

/// A sum of words with coefficients in k0.
pub type Form = Vec<(u32, u64)>;
/// Words of a call: chaining value, message, and the two halves of its output.
pub const PER_CALL: usize = 20;
/// Public words: the statement St and reg.
pub const PUBLIC: usize = 8;
/// No form, or no constraint.
pub const NONE: u32 = !0;

/// A product of two elements of E, by the forms of their coordinates, added to the constraints of up to three coordinates.
#[derive(Clone, PartialEq, Debug)]
pub struct Product {
    pub at: [u32; 3],
    pub a: [u32; 3],
    pub b: [u32; 3],
}

/// The positions in the list of exports of what accumulation reads. A point is a list of groups (first export, number of arguments);
/// a group of n arguments exports its 2^n monomials.
pub type Point = Vec<(usize, usize)>;
#[derive(Clone, PartialEq, Debug, Default)]
pub struct Reads {
    pub lag: usize,
    pub s: usize,
    pub alpha: usize,
    pub coef: usize,
    pub v: usize,
    pub one: usize,
    pub xw: Point,
    pub rl: Point,
    pub xg: Point,
    pub word: Point,
    pub block: Point,
    /// x, y, lane, row of the region's claims
    pub region: Option<[Point; 4]>,
    /// the point of a wallet proof's own accumulator, whose value follows v1 and v2
    pub carried: Option<Point>,
}

/// A word of the proof, a hint, the output of a call, or a site with its own constraints.
#[derive(Clone, PartialEq, Debug)]
pub enum Place {
    Proof {
        word: u32,
        index: u32,
    },
    Hint {
        word: u32,
        index: u32,
    },
    Call(u32),
    Value {
        word: u32,
        at: u32,
    },
    Quotient {
        product: u32,
        first: bool,
    },
    Bit {
        word: u32,
        of: u32,
        bit: u32,
        at: u32,
    },
    /// the message of a call: the child and the sibling, whose first word in the proof is index; at is the first of four constraints
    Select {
        call: u32,
        bit: u32,
        index: u32,
        at: u32,
    },
}

#[derive(Clone, PartialEq, Debug, Default)]
pub struct Program {
    /// IV, counter, length and flags of each call
    pub calls: Vec<[u32; 8]>,
    pub aux: usize,
    pub forms: Vec<Form>,
    pub products: Vec<Product>,
    /// the linear part of each constraint
    pub linear: Vec<Form>,
    /// three forms each
    pub exports: Vec<[Form; 3]>,
    pub reads: Reads,
    /// how each word arises, in the order of a run
    pub places: Vec<Place>,
    /// (position in the recording, word)
    recorded: Vec<(u32, u32)>,
}

const ROOM: &str = "12,52,1,0,0,1,432,6,11,68,19,5,12,17,19@1";
fn monomials(c: &mut Cx, x: &[Fv], out: &mut Vec<Fv>) -> Point {
    x.chunks(4)
        .map(|g| {
            let first = out.len();
            out.push(c.cf(F::ONE));
            for (i, a) in g.iter().enumerate() {
                for j in 0..1 << i {
                    let m = if j == 0 { a.clone() } else { c.mul(&out[first + j].clone(), a) };
                    out.push(m);
                }
            }
            (first, g.len())
        })
        .collect()
}
/// A kind of wallet proof. With an accumulator of acc elements, which precede the proof, the slot's first public words are the root and not St.
#[derive(Clone)]
pub struct Wallet {
    pub circuit: Circuit,
    pub rank: u64,
    pub acc: usize,
}
/// What one run of the verifier leaves for accumulation.
pub struct Run {
    pub public: Vec<Kv>,
    pub exports: Vec<Fv>,
    pub reads: Reads,
    pub claims: Claims,
    /// the gates up to the end of the verifier
    pub count: Count,
}
/// The verifier V0 with its hints, followed by the words that put the weights in product form.
pub fn run(c: &mut Cx, w: &Wallet, reg: &Dg, st: &Dg, proof: &[u64]) -> Run {
    let (s, key, ci) = (c.digest(st), c.digest(reg), &w.circuit);
    let (mut statement, mut acc) = (s.clone(), vec![]);
    if w.acc > 0 {
        let (k, head) = (c.cd(&base::kdom("agg")), [c.ck(ci.id), c.ck(w.rank)]);
        let (m, d) = c
            .kh(&k, base::ins(&[base::A::W(&head), base::A::W(&key), base::A::W(&s), base::A::N(&proof[..3 * w.acc])]));
        (statement, acc) = (d, m[10..].chunks(3).map(Fv::pack).collect());
    }
    let x = std::array::from_fn(|i| if i < 4 { statement[i].clone() } else { c.ck([ci.id, w.rank, 0][i - 4]) });
    let k = verify_in(c, ci, key.clone(), &x, &proof[3 * w.acc..]);
    let (mut e, mut r, count) = (vec![c.cf(F::ONE)], Reads::default(), c.n.clone());
    r.lag = e.len();
    for i in 0..64 {
        let d = k.z.add(&c.cf(F::k(omega(i))));
        e.push(c.div_by(&k.s6, &d, k.mv[0].uh[i as usize]));
    }
    let mut put = |v: &[Fv]| {
        e.extend_from_slice(v);
        e.len() - v.len()
    };
    (r.s, r.alpha, r.coef) = (put(&k.s), put(&k.alpha), put(&k.coef));
    r.v = put(&[Fv::pack(&k.v1), Fv::pack(&k.v2)]);
    if let Some(q) = &k.reg {
        put(&[Fv::pack(&q.v3), Fv::pack(&q.product.as_ref().unwrap().v4)]);
    }
    if let Some((v, point)) = acc.split_last() {
        put(&[v.clone()]);
        r.carried = Some(monomials(c, point, &mut e));
    }
    (r.xw, r.rl, r.xg) = (monomials(c, &k.xw, &mut e), monomials(c, &k.rl, &mut e), monomials(c, &k.xg, &mut e));
    (r.word, r.block) = (monomials(c, &k.rw[..8], &mut e), monomials(c, &k.rw[8..], &mut e));
    if let Some(q) = &k.reg {
        let p = q.product.as_ref().unwrap();
        let x = [r.xw.clone(), monomials(c, &q.x[8..], &mut e)].concat();
        let y = [r.rl.clone(), monomials(c, &q.y[8..], &mut e)].concat();
        r.region = Some([x, y, monomials(c, &p.lane, &mut e), monomials(c, &p.row, &mut e)]);
    }
    Run { public: [s, key].concat(), exports: e, reads: r, claims: k, count }
}

fn coordinates(lc: &[(u32, F)]) -> [Form; 3] {
    std::array::from_fn(|j| lc.iter().filter(|e| e.1 .0[j] != 0).map(|e| (e.0, e.1 .0[j])).collect())
}
fn tidy(mut f: Form) -> Form {
    f.sort();
    let mut o: Form = vec![];
    for e in f {
        match o.last_mut() {
            Some(l) if l.0 == e.0 => l.1 ^= e.1,
            _ => o.push(e),
        }
    }
    o.retain(|e| e.1 != 0);
    o
}

impl Program {
    pub fn tiles(&self) -> usize {
        self.calls.len().div_ceil(CALLS)
    }
    pub fn quarters(&self) -> usize {
        self.aux.div_ceil(WORDS)
    }
    pub fn first_aux(&self) -> usize {
        PER_CALL * CALLS * self.tiles()
    }
    pub fn first_public(&self) -> usize {
        self.first_aux() + WORDS * self.quarters()
    }
    /// The word that is 1 in a live slot.
    pub fn one(&self) -> usize {
        self.first_public() + PUBLIC
    }
    pub fn words(&self) -> usize {
        self.one() + 1
    }

    /// Also returns the numbers of the verifier's gates that were compiled.
    pub fn compile(ci: &Wallet) -> (Program, Count) {
        assert!(!ci.circuit.sh.wide() && (ci.acc == 0 || ci.circuit.reg.is_none()));
        let sh = Shape::parse(ROOM);
        let mut c = Cx::new(Mode::Setup, &sh);
        let marks = prg(&[0; 4], 0, 1 << 15);
        ORDER.set(Some(vec![]));
        let run = run(&mut c, ci, &[0; 4], &[0; 4], &marks);
        let (ncalls, one, order) = (c.n.hash, sh.one(), ORDER.take().unwrap());
        let all = c.n.clone();
        let (values, m) = c.finish();
        let m = m.unwrap().top;
        assert!(all.alu == 0 && m[0].ptr.len() == all.mul && m[S_DC].ptr.len() == all.dot);
        // linear equations, one for each coordinate; those on counters, controls and selected children define them
        let mut eqs: Vec<Form> = (0..m[3].ptr.len())
            .flat_map(|i| coordinates(m[3].row(i)))
            .filter(|f| !f.is_empty() && !f.iter().any(|e| e.0 > one && e.0 < one + 8))
            .collect();
        let take = |eqs: &mut Vec<Form>, pick: &dyn Fn(u32) -> bool| -> HashMap<u32, Form> {
            let mut o = HashMap::new();
            eqs.retain(|f| match f.iter().find(|e| pick(e.0)) {
                Some(e) => {
                    assert!(
                        e.1 == 1 && o.insert(e.0, f.iter().filter(|x| x.0 != e.0).cloned().collect::<Form>()).is_none()
                    );
                    false
                }
                None => true,
            });
            o
        };
        let control = take(&mut eqs, &|v| v >= 256 && [J_T, J_LF].contains(&(v as usize & 255)));
        let constant = |f: &Form| f.iter().find(|e| e.0 == one).map_or(0, |e| e.1);
        let (mut p, mut select, mut long) = (Program::default(), vec![], vec![false; ncalls + 1]);
        for b in 1..=ncalls {
            let (t, lf) = (&control[&((256 * b + J_T) as u32)], &control[&((256 * b + J_LF) as u32)]);
            let (tc, lc) = (constant(t), constant(lf));
            assert!(t.iter().all(|e| e.0 == one));
            p.calls.push([
                IV[0],
                IV[1],
                IV[2],
                IV[3],
                tc as u32,
                (tc >> 32) as u32,
                lc as u32 & 255,
                (lc >> 32) as u32 & 255,
            ]);
            let bit: Form = lf.iter().filter(|e| e.0 != one).cloned().collect();
            match (lc >> CTL, &bit[..]) {
                (1, []) => {}
                (129, []) => long[b] = true,
                (25, [(v, k)]) if *k == 120 << CTL => select.push((b, *v)),
                _ => panic!("unknown control word"),
            }
        }
        let chosen: std::collections::HashSet<usize> = select.iter().map(|s| s.0).collect();
        let child =
            take(&mut eqs, &|v| chosen.contains(&(v as usize >> 8)) && (J_CUR..J_OUT).contains(&(v as usize & 255)));
        // number the words
        let public: Vec<u32> = run.public.iter().map(|k| k.f().lc()[0].0).collect();
        let is_call = |v: u32| {
            let (b, j) = (v as usize >> 8, v as usize & 255);
            b > 0 && b <= ncalls && j < J_X && (j < J_CUR || j >= J_OUT || long[b])
        };
        let mut aux: Vec<u32> = m
            .iter()
            .flat_map(|s| s.ent.iter().map(|e| e.0))
            .filter(|v| {
                let j = *v as usize & 255;
                !is_call(*v) && !public.contains(v) && !child.contains_key(v) && (j >= J_CUR || *v >= 256) && j >= J_M
            })
            .collect();
        aux.sort();
        aux.dedup();
        p.aux = aux.len();
        let word = |v: u32| -> u32 {
            let (b, j) = (v as usize >> 8, v as usize & 255);
            (if v == one {
                p.one()
            } else if let Some(i) = public.iter().position(|x| *x == v) {
                p.first_public() + i
            } else if is_call(v) {
                PER_CALL * (b - 1)
                    + if j < J_K {
                        4 + j - J_M
                    } else if j < J_CUR {
                        j - J_K
                    } else if j < J_OUT {
                        16 + j - J_CUR
                    } else {
                        12 + j - J_OUT
                    }
            } else {
                p.first_aux() + aux.binary_search(&v).unwrap()
            }) as u32
        };
        let map = |f: &Form| tidy(f.iter().map(|e| (word(e.0), e.1)).collect());
        let three = |lc: &[(u32, F)]| coordinates(lc).map(|f| map(&f));
        // gates: sums of products of elements of E
        let mut gates: Vec<(Vec<([Form; 3], [Form; 3])>, [Form; 3])> = vec![];
        for i in 0..m[0].ptr.len() {
            gates.push((vec![(three(m[0].row(i)), three(m[1].row(i)))], three(m[2].row(i))));
        }
        for i in 0..m[S_DC].ptr.len() {
            gates.push((
                (0..8).map(|k| (three(m[S_DA + k].row(i)), three(m[S_DB + k].row(i)))).collect(),
                three(m[S_DC].row(i)),
            ));
        }
        for (b, bit) in &select {
            for w in 0..4 {
                let (lo, hi) = ((PER_CALL * (b - 1) + 4 + w) as u32, (PER_CALL * (b - 1) + 8 + w) as u32);
                let cur = tidy([map(&child[&((256 * b + J_CUR + w) as u32)]), vec![(lo, 1)]].concat());
                gates.push((
                    vec![([vec![(word(*bit), 1)], vec![], vec![]], [vec![(lo, 1), (hi, 1)], vec![], vec![]])],
                    [cur, vec![], vec![]],
                ));
            }
        }
        let recorded: Vec<(u32, u32)> = aux
            .iter()
            .chain(&public)
            .chain([&one])
            .copied()
            .chain((1..=ncalls).flat_map(|b| (J_M..J_CUR).map(move |j| (256 * b + j) as u32)))
            .map(|v| (((v as usize >> 8) * (sh.words() - J_IO) + (v as usize & 255) - J_IO) as u32, word(v)))
            .collect();
        let (linear, exports): (Vec<Form>, Vec<[Form; 3]>) =
            (eqs.iter().map(map).collect(), run.exports.iter().map(|e| three(e.lc())).collect());
        let known = |v: &u32| is_call(*v) && *v as usize & 255 >= J_M || aux.binary_search(v).is_ok();
        let order: Vec<(u32, u64)> = order
            .iter()
            .filter(|v| known(v))
            .map(|v| (word(*v), values.w[(*v as usize >> 8) * sh.words() + (*v as usize & 255)]))
            .collect();
        let select: Vec<(usize, u32)> = select.iter().map(|s| (s.0 - 1, word(s.1))).collect();
        (p.linear, p.exports, p.recorded, p.reads) = (linear, exports, recorded, run.reads);
        let mut ids: HashMap<Form, u32> = HashMap::new();
        let mut id = |f: &Form, forms: &mut Vec<Form>| {
            if f.is_empty() {
                NONE
            } else {
                *ids.entry(f.clone()).or_insert_with(|| {
                    forms.push(f.clone());
                    forms.len() as u32 - 1
                })
            }
        };
        for (prods, c) in gates {
            let mut used = [0, 1, 2].map(|j| !c[j].is_empty());
            let prods: Vec<_> = prods
                .iter()
                .map(|(a, b)| (a.each_ref().map(|f| id(f, &mut p.forms)), b.each_ref().map(|f| id(f, &mut p.forms))))
                .filter(|x| x.0 != [NONE; 3] && x.1 != [NONE; 3])
                .collect();
            for (a, b) in &prods {
                for u in 0..3 {
                    for v in 0..3 {
                        if a[u] != NONE && b[v] != NONE {
                            for j in [&[0][..], &[1], &[2], &[0, 1], &[1, 2]][u + v] {
                                used[*j] = true;
                            }
                        }
                    }
                }
            }
            let at = [0, 1, 2].map(|j| {
                if used[j] {
                    p.linear.push(c[j].clone());
                    p.linear.len() as u32 - 1
                } else {
                    NONE
                }
            });
            p.products.extend(prods.into_iter().map(|(a, b)| Product { at, a, b }));
        }
        p.choose_first();
        p.place(&order, &marks, &select);
        p.prune();
        (p, run.count)
    }
    /// Order each product so that few forms are first factors, and number those first.
    fn choose_first(&mut self) {
        let mut count = vec![0.; self.forms.len()];
        for q in &self.products {
            for f in q.a.iter().chain(&q.b) {
                if *f != NONE {
                    count[*f as usize] += 1.;
                }
            }
        }
        let mut first = vec![false; count.len()];
        for q in &mut self.products {
            let cost = |x: &[u32; 3]| {
                x.iter().filter(|f| **f != NONE && !first[**f as usize]).map(|f| 1. / count[*f as usize]).sum::<f64>()
            };
            if cost(&q.b) < cost(&q.a) {
                std::mem::swap(&mut q.a, &mut q.b);
            }
            for f in q.a {
                if f != NONE {
                    first[f as usize] = true;
                }
            }
        }
        let mut order: Vec<usize> = (0..first.len()).collect();
        order.sort_by_key(|i| !first[*i]);
        let mut new = vec![0; order.len()];
        for (n, o) in order.iter().enumerate() {
            new[*o] = n as u32;
        }
        self.forms = order.iter().map(|i| self.forms[*i].clone()).collect();
        for q in &mut self.products {
            for f in q.a.iter_mut().chain(&mut q.b) {
                if *f != NONE {
                    *f = new[*f as usize];
                }
            }
        }
    }
    /// order: the words as a run on the proof marks allocates them, with their values.
    fn place(&mut self, order: &[(u32, u64)], marks: &[u64], select: &[(usize, u32)]) {
        let mut time = vec![0; self.words()];
        for (i, w) in order.iter().enumerate() {
            time[w.0 as usize] = i + 1;
        }
        let last = |f: &Form| f.iter().map(|e| time[e.0 as usize]).max().unwrap_or(0);
        let mut in_products = vec![0; self.linear.len()];
        let (mut square, mut quotient) = (HashMap::new(), HashMap::new());
        let single = |f: u32| {
            (f != NONE && self.forms[f as usize].len() == 1 && self.forms[f as usize][0].1 == 1)
                .then(|| self.forms[f as usize][0].0)
        };
        for (i, q) in self.products.iter().enumerate() {
            let t =
                q.a.iter().chain(&q.b).filter(|f| **f != NONE).map(|f| last(&self.forms[*f as usize])).max().unwrap();
            for a in q.at.iter().filter(|a| **a != NONE) {
                in_products[*a as usize] = in_products[*a as usize].max(t);
            }
            if let (true, Some(w), NONE) = (q.a == q.b, single(q.a[0]), q.a[1]) {
                square.insert(w, q.at[0]);
            }
            for (first, x) in [(true, q.a), (false, q.b)] {
                if let [Some(a), Some(_), Some(c)] = x.map(single) {
                    if time[c as usize] == t {
                        quotient.entry(a).or_insert((i as u32, first));
                    }
                }
            }
        }
        let (mut solves, mut sums) = (HashMap::new(), HashMap::new());
        for (i, f) in self.linear.iter().enumerate() {
            if let Some(e) = f.iter().find(|e| time[e.0 as usize] == last(f) && last(f) > in_products[i] && e.1 == 1) {
                solves.entry(e.0).or_insert(i as u32);
            }
            if let (0, Some(of)) = (in_products[i], f.iter().find(|e| !square.contains_key(&e.0))) {
                for e in f.iter().filter(|e| square.contains_key(&e.0)) {
                    sums.entry(e.0).or_insert((of.0, e.1.trailing_zeros()));
                }
            }
        }
        let mut index: HashMap<u64, u32> = marks.iter().enumerate().map(|(i, m)| (*m, i as u32)).collect();
        let hints: Vec<u32> = self.exports[self.reads.v..][..2 + 2 * self.reads.region.is_some() as usize]
            .iter()
            .flatten()
            .map(|f| f[0].0)
            .collect();
        let (mut done, first) = (vec![false; time.len()], self.linear.len() - 4 * select.len());
        for (i, &(word, v)) in order.iter().enumerate() {
            let (call, k) = (word as usize / PER_CALL, word as usize % PER_CALL);
            let inside = (word as usize) < self.first_aux();
            if done[word as usize] {
                continue;
            }
            let mut fill = |w: &mut dyn Iterator<Item = usize>| {
                for w in w {
                    done[w] = true;
                }
            };
            self.places.push(if inside && k >= 12 {
                fill(&mut (PER_CALL * call + 12..PER_CALL * (call + 1)));
                Place::Call(call as u32)
            } else if let (true, Ok(s)) = (inside && k == 4, select.binary_search_by_key(&call, |s| s.0)) {
                fill(&mut (word as usize..word as usize + 8));
                let sibling: Vec<u32> = order[i..i + 8].iter().filter_map(|x| index.remove(&x.1)).collect();
                Place::Select { call: call as u32, bit: select[s].1, index: sibling[0], at: (first + 4 * s) as u32 }
            } else if let Some(index) = index.remove(&v) {
                Place::Proof { word, index }
            } else if let Some(h) = hints.iter().position(|h| *h == word) {
                Place::Hint { word, index: h as u32 }
            } else if let (Some(at), Some(s)) = (square.get(&word), sums.get(&word)) {
                Place::Bit { word, of: s.0, bit: s.1, at: *at }
            } else if let Some(at) = solves.get(&word) {
                Place::Value { word, at: *at }
            } else if let Some(&(product, first)) = quotient.get(&word) {
                fill(&mut order[i..i + 3].iter().map(|x| x.0 as usize));
                Place::Quotient { product, first }
            } else {
                continue;
            }); // a word of a pinned level, which the program test does not cover
        }
    }
    /// Drop auxiliary words that nothing reads, with their constraints.
    fn prune(&mut self) {
        for p in &mut self.places {
            if let Place::Quotient { product, .. } = p {
                *product = self.products[*product as usize].at[0];
            }
        }
        let mut of = vec![vec![]; self.linear.len()];
        for q in &self.products {
            for a in q.at {
                if a != NONE {
                    of[a as usize].extend(q.a.iter().chain(&q.b).filter(|f| **f != NONE));
                }
            }
        }
        let (mut keep, mut live, aux) =
            (vec![true; of.len()], vec![false; self.words()], self.first_aux()..self.first_public());
        let optional = |p: &Place| match *p {
            Place::Value { word, at } if aux.contains(&(word as usize)) => Some((word as usize, at as usize)),
            _ => None,
        };
        for (_, at) in self.places.iter().filter_map(optional) {
            keep[at] = false;
        }
        let mark = |c: usize, live: &mut [bool]| {
            for e in of[c].iter().flat_map(|f: &u32| &self.forms[*f as usize]).chain(&self.linear[c]) {
                live[e.0 as usize] = true;
            }
        };
        for c in (0..keep.len()).filter(|c| keep[*c]) {
            mark(c, &mut live);
        }
        for e in self.exports.iter().flatten().flatten() {
            live[e.0 as usize] = true;
        }
        for (w, at) in self.places.iter().rev().filter_map(optional) {
            if live[w] {
                keep[at] = true;
                mark(at, &mut live);
            }
        }
        let number = |k: &[bool]| -> Vec<u32> {
            k.iter()
                .scan(0, |n, k| {
                    *n += *k as u32;
                    Some(if *k { *n - 1 } else { NONE })
                })
                .collect()
        };
        let (at, new) = (number(&keep), number(&live[aux.clone()]));
        let old = aux.end;
        self.aux = live[aux.clone()].iter().filter(|x| **x).count();
        let public = self.first_public();
        let word = |w: u32| {
            let i = w as usize;
            if i < aux.start {
                w
            } else if i >= old {
                (i - old + public) as u32
            } else if new[i - aux.start] == NONE {
                NONE
            } else {
                aux.start as u32 + new[i - aux.start]
            }
        };
        for q in &mut self.products {
            q.at = q.at.map(|a| if a == NONE { a } else { at[a as usize] });
        }
        self.products.retain(|q| q.at != [NONE; 3]);
        let mut used = vec![false; self.forms.len()];
        for q in &self.products {
            for f in q.a.iter().chain(&q.b).filter(|f| **f != NONE) {
                used[*f as usize] = true;
            }
        }
        let form = number(&used);
        let quotient: HashMap<u32, u32> = self.products.iter().enumerate().map(|(i, q)| (q.at[0], i as u32)).collect();
        let (mut k, mut u) = (keep.iter(), used.iter());
        self.linear.retain(|_| *k.next().unwrap());
        self.forms.retain(|_| *u.next().unwrap());
        for q in &mut self.products {
            for f in q.a.iter_mut().chain(&mut q.b).filter(|f| **f != NONE) {
                *f = form[*f as usize];
            }
        }
        for e in self.forms.iter_mut().chain(&mut self.linear).chain(self.exports.iter_mut().flatten()).flatten() {
            e.0 = word(e.0);
        }
        for r in &mut self.recorded {
            r.1 = word(r.1);
        }
        self.recorded.retain(|r| r.1 != NONE);
        self.places.retain(|p| optional(p).is_none_or(|x| keep[x.1]));
        for p in &mut self.places {
            match p {
                Place::Proof { word: w, .. } | Place::Hint { word: w, .. } => *w = word(*w),
                Place::Value { word: w, at: a } => (*w, *a) = (word(*w), at[*a as usize]),
                Place::Quotient { product, .. } => *product = quotient[&at[*product as usize]],
                Place::Bit { word: w, of, at: a, .. } => (*w, *of, *a) = (word(*w), word(*of), at[*a as usize]),
                Place::Select { bit, at: a, .. } => (*bit, *a) = (word(*bit), at[*a as usize]),
                Place::Call(_) => {}
            }
        }
    }
    /// Number of forms that are first factors.
    pub fn firsts(&self) -> usize {
        self.products.iter().flat_map(|q| q.a).filter(|f| *f != NONE).max().map_or(0, |f| f as usize + 1)
    }

    /// The program as words.
    pub fn encode(&self) -> Vec<u64> {
        let mut o = vec![
            self.calls.len() as u64,
            self.aux as u64,
            self.forms.len() as u64,
            self.products.len() as u64,
            self.linear.len() as u64,
            self.exports.len() as u64,
            self.places.len() as u64,
            self.reads.region.is_some() as u64,
        ];
        o.extend(self.calls.iter().flatten().map(|x| *x as u64));
        for f in self.forms.iter().chain(&self.linear).chain(self.exports.iter().flatten()) {
            o.push(f.len() as u64);
            o.extend(f.iter().flat_map(|e| [e.0 as u64, e.1]));
        }
        o.extend(self.products.iter().flat_map(|q| [q.at, q.a, q.b].concat()).map(|x| x as u64));
        let r = &self.reads;
        o.extend([r.lag, r.s, r.alpha, r.coef, r.v, r.one].map(|x| x as u64));
        for p in [&r.xw, &r.rl, &r.xg, &r.word, &r.block].into_iter().chain(r.region.iter().flatten()).chain(&r.carried)
        {
            o.push(p.len() as u64);
            o.extend(p.iter().flat_map(|g| [g.0 as u64, g.1 as u64]));
        }
        o.extend(
            self.places
                .iter()
                .flat_map(|p| match *p {
                    Place::Proof { word, index } => vec![0, word, index],
                    Place::Hint { word, index } => vec![1, word, index],
                    Place::Call(q) => vec![2, q],
                    Place::Value { word, at } => vec![3, word, at],
                    Place::Quotient { product, first } => vec![4, product, first as u32],
                    Place::Bit { word, of, bit, at } => vec![5, word, of, bit, at],
                    Place::Select { call, bit, index, at } => vec![6, call, bit, index, at],
                })
                .map(|x| x as u64),
        );
        o
    }
    /// The program with these constraints left blank.
    pub fn blank(&self, at: &[u32]) -> Program {
        let mut p = self.clone();
        let at: std::collections::HashSet<_> = at.iter().collect();
        for c in &at {
            p.linear[**c as usize].clear();
        }
        for q in &mut p.products {
            for a in &mut q.at {
                if at.contains(a) {
                    *a = NONE;
                }
            }
        }
        p
    }
    /// Four groups of constraints: the selections, the divisions, three words of each root, and the sums of bits but the last of each level.
    pub fn groups(&self) -> [(&'static str, Vec<u32>); 4] {
        let (mut g, mut owned): ([Vec<u32>; 4], _) = (Default::default(), vec![false; self.linear.len()]);
        for p in &self.places {
            match *p {
                Place::Select { at, .. } => g[0].extend(at..at + 4),
                Place::Quotient { product, .. } => g[1].extend(self.products[product as usize].at),
                Place::Value { at, .. } | Place::Bit { at, .. } => owned[at as usize] = true,
                _ => {}
            }
        }
        for c in g[0].iter().chain(&g[1]) {
            owned[*c as usize] = true;
        }
        let checks: Vec<u32> = (0..owned.len() as u32).filter(|c| !owned[*c as usize]).collect();
        for run in checks[..checks.len() - 3]
            .chunk_by(|a, b| (self.linear[*a as usize].len() > 2) == (self.linear[*b as usize].len() > 2))
        {
            g[2 + (self.linear[run[0] as usize].len() > 2) as usize].extend(&run[..run.len() - 1]);
        }
        let [a, b, c, d] = g;
        [("selections", a), ("divisions", b), ("roots", c), ("bits", d)]
    }
    /// The three constraints of the verifier's last equation.
    pub fn closing(&self) -> [u32; 3] {
        let owned: std::collections::HashSet<u32> = self
            .places
            .iter()
            .filter_map(|p| match *p {
                Place::Value { at, .. } => Some(at),
                Place::Quotient { product, .. } => Some(self.products[product as usize].at[0]),
                _ => None,
            })
            .collect();
        self.products.iter().find(|q| q.at[2] != NONE && !q.at.iter().any(|a| owned.contains(a))).unwrap().at
    }
    /// What word i of the encoding belongs to.
    pub fn describe(&self, mut i: usize) -> &'static str {
        let size = |f: &[Form]| f.iter().map(|f| 1 + 2 * f.len()).sum::<usize>();
        let parts = [
            ("head", 8),
            ("call", 8 * self.calls.len()),
            ("form", size(&self.forms)),
            ("linear part", size(&self.linear)),
            ("export", size(self.exports.as_flattened())),
            ("product", 9 * self.products.len()),
        ];
        for (name, n) in parts {
            if i < n {
                return name;
            }
            i -= n;
        }
        "reads or places"
    }
    /// The value of every constraint on the words of a slot.
    pub fn values(&self, w: &[u64]) -> Vec<u64> {
        let at = |f: &Form| f.iter().fold(0, |s, e| s ^ kmul(e.1, w[e.0 as usize]));
        let (f, mut o): (Vec<u64>, Vec<u64>) =
            (self.forms.iter().map(at).collect(), self.linear.iter().map(at).collect());
        let e = |x: &[u32; 3]| F(x.map(|i| if i == NONE { 0 } else { f[i as usize] }));
        for q in &self.products {
            let y = e(&q.a) * e(&q.b);
            for j in 0..3 {
                if q.at[j] != NONE {
                    o[q.at[j] as usize] ^= y.0[j];
                }
            }
        }
        o
    }
}

/// A wallet proof run through its program: the words of its slot, the exported values, and the partial sums of its matrix claims.
pub struct Slot {
    pub words: Vec<u64>,
    pub exports: Vec<F>,
    pub tables: Vec<Pv>,
    /// the weights u3 and u4
    pub second: Vec<second::Weight>,
    pub ok: bool,
}
/// shift: errors added to the hints v1, v3, v4 and v2 (tests).
pub fn witness(p: &Program, ci: &Wallet, reg: &Dg, st: &Dg, proof: &[u64], shift: [F; 4]) -> Slot {
    thread_local!(static BUF: std::cell::RefCell<Vec<u64>> = const { std::cell::RefCell::new(vec![]) });
    let mut c = Cx::compact(&Shape::parse(ROOM), BUF.take());
    [c.hint, c.hint3, c.hint4, c.hint2] = shift;
    let run = run(&mut c, ci, reg, st, proof);
    let w = c.finish().0;
    let mut words = vec![0; p.words()];
    for (from, to) in &p.recorded {
        words[*to as usize] = w.w[*from as usize];
    }
    for (x, k) in words.chunks_mut(PER_CALL).zip(&p.calls) {
        let o = compress64(
            x[..4].try_into().unwrap(),
            x[4..12].try_into().unwrap(),
            k[4] as u64 | (k[5] as u64) << 32,
            k[6] as u64 | (k[7] as u64) << 32,
        );
        x[12..].copy_from_slice(o.as_flattened());
    }
    BUF.set(w.w);
    let k = run.claims;
    let second = k.reg.map_or(vec![], |q| {
        let p = q.product.unwrap();
        let u3 = second::Weight {
            lr: k.mv[0].uh.clone(),
            lc: vals(&k.s),
            row: vals(&q.x),
            blk: vals(&q.y[8..]),
            word: vals(&q.y[..8]),
            sel: [k.alpha[0].v, k.alpha[1].v, F::ONE, F::ZERO],
            kept: None,
            product: None,
        };
        let u4 = second::Weight {
            product: p.g,
            lr: eq_table(&vals(&p.lane), F::ONE),
            row: vals(&p.row),
            sel: [F::ZERO, F::ZERO, F::ZERO, F::ONE],
            ..u3.clone()
        };
        vec![second::Weight { kept: Some((q.a, q.g)), ..u3 }, u4]
    });
    let [a, b] = k.mv;
    Slot { words, exports: vals(&run.exports), tables: vec![a, b], second, ok: w.ok }
}

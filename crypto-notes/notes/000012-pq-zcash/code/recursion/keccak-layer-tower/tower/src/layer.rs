//! One layer: the protocols of Sections C and K, made non-interactive as a hidden layer or as the last layer (Section E).
//! Messages are numbered from 0: the word, z or y_0, the front end's, those that pack the witness, and those that open it.
use crate::{
    bits::*,
    commit::*,
    encode::*,
    field::*,
    keccak::{self, State},
    params::Fields,
    relation::*,
    rounds::*,
    seeds,
    sha::Digest,
    sorted::{self, Sorted},
    stream::Stream,
    transcript::*,
    tree::*,
};

pub enum Test {
    Poly(Poly),
    Pin(Pin),
}
pub struct Layer {
    pub index: u8,
    pub last: bool,
    pub p: Fields,
    pub x: Ext,
    pub test: Test,
    pub r: usize,
    pub q: usize,
    pub trees: Vec<u32>,
    pub n: u64,
    lam: f64,
    chain: bool,
    pub seeded: bool,
    sorted: Option<sorted::Shape>,
    pub keccak: usize,
}
#[derive(Clone, Debug)]
pub struct Info {
    pub bits: usize,
    pub clear: bool,
    pub grind: Grind,
    /** seeded layers: zero bits, seed bits, and whether the raw seed is the challenge */
    pub seed: (u32, usize, bool),
}
/// what the parties share in one run
pub struct Context {
    pub id: Digest,
    pub start: State,
    pub statement: Vec<u8>,
}
/// the opening of a hidden layer
pub struct Opening {
    pub cap: Vec<Digest>,
    pub nodes: Vec<[Digest; 5]>,
    pub columns: Vec<Vec<u8>>,
    pub msgs: Vec<Vec<u8>>,
    pub nonces: Vec<u64>,
}
/// the system of Lemma 6, with the digests and positions that the next relation needs
pub struct Decision {
    pub info: Vec<Info>,
    pub mu: Vec<Vec<u8>>,
    pub msgs: Vec<Option<Vec<u8>>>,
    pub sponge: State,
    pub pos: Vec<u64>,
    pub rows: Vec<RowEq>,
    pub sums: Vec<Affine>,
}
/// faults that tests plant in the prover: `flip` is (layer, message, bit), a bit flipped before the message is sent
#[derive(Clone, Copy, Default)]
pub struct Fault {
    pub flip: Option<(u8, usize, usize)>,
}

fn log_binomial(n: f64, q: usize) -> f64 {
    (0..q).map(|i| ((n - i as f64) / (i + 1) as f64).log2()).sum()
}

impl Layer {
    pub fn new(tower: &Fields, p: &Fields, index: u8, last: bool) -> Layer {
        let x = Ext::new(p.num("L") as u32, p.num("D"));
        let (r, q, trees) = (p.num("r"), p.num("q"), p.trees());
        let test = match p.str("test") {
            "poly" => Test::Poly(Poly::new(&x, r, p.num("k"), p.num("eta"), p.num("e"))),
            _ => Test::Pin(Pin::new(&x, r, p.num("k1"), p.num("k2"), p.num("eta"), p.num("t"), p.has("mod").then(|| p.list("mod")))),
        };
        let n = if last { (trees.len() as u64) << trees[0] } else { Forest5::leaves(&trees) };
        assert!(n <= 1 << x.f.l && (last || r % 8 == 0) && (p.str("draw") == "subsets" || trees.len() == q && !last));
        let sorted = (last && tower.flag("sorted")).then(|| sorted::Shape::parse(trees.len(), p.num("blocks"), p.str("levels")));
        // Section E: at most five binary trees of one height; the numbering of 5-ary nodes needs depths that do not increase
        assert!(trees.windows(2).all(|w| w[0] == w[1] || !last && w[0] > w[1]) && trees.iter().all(|d| *d >= 1));
        assert!(!last || sorted.is_some() || trees.len() <= 5);
        assert!(sorted.as_ref().is_none_or(|s| s.leaves() as u64 == n && p.num("nodes") == 0));
        Layer {
            sorted,
            index,
            last,
            p: p.clone(),
            x,
            test,
            r,
            q,
            trees,
            n,
            lam: tower.real("lam"),
            chain: last && tower.flag("chain"),
            seeded: !last && tower.flag("seeds"),
            keccak: tower.num("keccak"),
        }
    }
    pub fn k(&self) -> usize {
        match &self.test {
            Test::Poly(t) => t.k,
            Test::Pin(t) => t.k(),
        }
    }
    fn elements(&self) -> usize {
        self.r * self.k() / self.x.d
    }
    /// log2 of the probability that all positions fall in a set of a
    fn gamma(&self, a: usize) -> f64 {
        if self.p.str("draw") == "subsets" {
            log_binomial(a as f64, self.q) - log_binomial(self.n as f64, self.q)
        } else {
            self.trees.iter().map(|d| (a as f64 / self.q as f64).log2() - *d as f64 * 5f64.log2()).sum()
        }
    }
    pub fn info<F: Front>(&self, front: &F) -> Vec<Info> {
        let (l, ks, k, p) = (self.x.f.l as usize, self.x.k.s as usize, self.k(), &self.p);
        assert!(
            front.elements(&self.x.k) <= self.elements(),
            "the witness has {} elements, the table {}",
            front.elements(&self.x.k),
            self.elements()
        );
        let g = |err: f64| (self.lam + (16f64 / 15.0).log2() + err).max(0.0);
        let mut o = vec![(0, false, p.real("g1"))];
        o.push(match &self.test {
            Test::Poly(t) => (t.eta * t.n0() * l, false, g(front.first().0.max(-(ks as f64)))),
            Test::Pin(t) => (t.k0.t * l, false, g(front.first().0)),
        });
        o.extend(front.rounds(&self.x.k).iter().map(|r| (r.bits, r.tail, g(r.err))));
        o.extend(frob_plan(ks, &p.list("kfrob")).iter().map(|(t, n)| ((t.div_ceil(*n) - 1) * ks, false, g(-(ks as f64)))));
        match &self.test {
            Test::Poly(_) => {
                o.last_mut().unwrap().0 += ks;
                o.push(((2 * k - 1) * l, false, g(self.gamma(2 * k - 2 + p.num("s0")))));
            }
            Test::Pin(t) => {
                // s_0 < D; the last layer leaves out one element of h and of y'
                let cut = self.last as usize * ks;
                o.push(((2 * t.k1 - 1) * l - cut, false, g(((2 * t.k1 + self.x.d - 3) as f64).log2() - ks as f64)));
                o.push((t.k2 * ks - cut, false, p.real("gproj")));
                o.push((t.eta * (k - 1) * l, false, g(self.gamma(p.num("a") - 1))));
            }
        }
        let n = o.len();
        let mut raw = vec![false, front.first_raw_degree().is_some()];
        raw.extend(front.rounds(&self.x.k).iter().map(|r| r.raw_degree.is_some()));
        let sigma = if self.seeded { p.list("sigma") } else { vec![] };
        assert!(!self.seeded || sigma.len() + 1 == n, "{n} rounds");
        o.into_iter()
            .enumerate()
            .map(|(i, (bits, tail, g))| {
                let rice = (i + 1 == n && p.has("rice")).then(|| p.num("rice") as u32);
                let g = if i + 1 == n { g.max(1e-6) } else { g }; // the last round always has a nonce
                let seed = match sigma.get(i) {
                    Some(s) => (p.list("gseed")[i] as u32, *s, raw.get(i) == Some(&true) && *s <= p.num("s").min(191)),
                    None => (0, 256, false),
                };
                Info {
                    bits,
                    seed,
                    clear: self.last || i > 0 && (tail || bits <= 256 && !self.seeded),
                    grind: Grind { g, rice, search: p.num("vs") as u32 },
                }
            })
            .collect()
    }
    /// for comparison with the certificate
    pub fn ground<F: Front>(&self, front: &F) -> Vec<(usize, f64, usize, u8)> {
        let info = self.info(front);
        info.iter()
            .enumerate()
            .map(|(i, r)| match i + 1 == info.len() {
                false if self.seeded => (r.bits, r.seed.0 as f64, r.seed.1, r.seed.2 as u8),
                false if self.chain && i > 0 => (r.bits, Chain::bits_ground(r.grind.g), 0, 0),
                _ => (r.bits, r.grind.g, 0, 0),
            })
            .collect()
    }
    fn positions(&self, mut c: Stream) -> Vec<u64> {
        let mut o = vec![];
        if self.p.str("draw") == "subsets" {
            while o.len() < self.q {
                let x = c.below(self.n);
                if !o.contains(&x) {
                    o.push(x);
                }
            }
        } else {
            let mut at = 0;
            for d in &self.trees {
                o.push(at + c.below(5u64.pow(*d)));
                at += 5u64.pow(*d);
            }
        }
        o
    }
    /// the node bound, or the honest prover's bound on siblings
    fn short_paths(&self, pos: &[u64]) -> bool {
        let b = self.p.num("nodes");
        if self.last {
            b == 0 || siblings2(self.trees.len(), self.trees[0], pos) <= b
        } else {
            nodes5(&self.trees, pos).len() <= b
        }
    }
    fn mu(&self, cx: &Context, i: usize, info: &Info, m: &[u8]) -> Vec<u8> {
        if info.clear {
            m.to_vec()
        } else {
            keccak::hash(&cx.start, m, &keccak::tag_msg(self.index, i as u8), self.keccak).to_vec()
        }
    }
    fn sponge<F: Front>(&self, cx: &Context, front: &F) -> State {
        if self.seeded {
            seeds::start(self.index, &cx.id, &cx.statement, &front.describe(), self.keccak)
        } else {
            [0; 25]
        }
    }
    fn position_bits(&self) -> u32 {
        64 - (self.n - 1).leading_zeros()
    }

    /// Writes the layer's part of the proof. A hidden layer returns its opening.
    pub fn prove<F: Front>(&self, cx: &Context, front: &F, w: &F::Wires, wire: &mut BitWriter, fault: Fault) -> Option<Opening> {
        let (x, info, q) = (&self.x, self.info(front), self.q);
        let (l, ks) = (x.f.l, x.k.s);
        let mut omega = front.packed(&x.k, w);
        omega.resize(self.elements(), 0);
        let (vals, pieces, mono, coef) = match &self.test {
            Test::Poly(t) => {
                let (v, c) = t.rows(x, &omega);
                (v, vec![], vec![], c)
            }
            Test::Pin(t) => {
                let (p, m, c) = t.rows(x, &omega);
                (vec![], p, m, c)
            }
        };
        let rows = Rows { f: &x.f, r: self.r, k: self.k(), coef };
        let mut tr = Transcript::new(self.index, &cx.id, &cx.statement, &front.describe());
        let sort = self.sorted.as_ref().map(|s| Sorted::build(&rows, s, &tr.cv));
        let two = (self.last && sort.is_none()).then(|| Forest2::build(&rows, self.trees.len(), self.trees[0], self.index));
        let five = (!self.last).then(|| Forest5::build(&rows, &self.trees, &cx.start, self.index, self.keccak));
        let cap = five.as_ref().map_or(vec![], |f| f.cap());
        let mu0 = match (&two, &sort) {
            (Some(t), _) => t.roots().concat(),
            (_, Some(t)) => t.cap(),
            _ => keccak::hash(&cx.start, &cap.concat(), &keccak::tag_cap(self.index), self.keccak).to_vec(),
        };
        let mut body = BitWriter::default();
        let (alpha, mut sponge, mut nonces) = (tr.cv, self.sponge(cx, front), vec![]);
        // a seeded round: the seed goes to the wire
        let mut seeded = |i: usize, m: &[u8], body: &mut BitWriter| {
            let (g, sigma, raw) = info[i].seed;
            let (nu, out) = seeds::absorb(&mut sponge, m, (i + 1 < info.len()).then_some(g), self.keccak);
            let d = seeds::seed(&out, g, sigma);
            nonces.push(nu);
            body.put_bits(&d, sigma);
            (seeds::expand(self.index, i, &alpha, &d, raw), d)
        };
        let mut c0 = if self.seeded {
            seeded(0, &cap.concat(), &mut body).0
        } else {
            if !self.last {
                body.put_bytes(&mu0);
            }
            tr.prove(&mu0, info[0].grind, &mut body, |_| true).1
        };
        let gs: Vec<f64> = info[1..info.len() - 1].iter().map(|i| i.grind.g).collect();
        let mut chain = self.chain.then(|| Chain::new(&tr, &gs));
        let mut msgs = vec![vec![]];
        let mut pos = vec![];
        // 'short' is what the last layer sends in place of the message
        let mut send = |mut m: Vec<u8>, short: Option<BitWriter>| -> Stream {
            let i = msgs.len();
            assert_eq!(m.len(), info[i].bits.div_ceil(8));
            if let Some((a, b, c)) = fault.flip {
                if (a, b) == (self.index, i) && info[i].bits > 0 {
                    let c = c % info[i].bits;
                    m[c / 8] ^= 1 << (c % 8);
                }
            }
            let mut mu = self.mu(cx, i, &info[i], &m);
            let end = i + 1 == info.len();
            if self.seeded {
                if info[i].clear {
                    body.put_bits(&m, info[i].bits);
                }
                let (mut c, d) = seeded(i, &m, &mut body);
                msgs.push(m);
                if end {
                    c = Transcript::last(self.index).prove(&d, info[i].grind, &mut body, |c| self.short_paths(&self.positions(c))).1;
                    pos = self.positions(c.clone());
                }
                return c;
            }
            if end {
                if let Some(c) = chain.take() {
                    mu = [c.close(&mut tr, &mut body), mu].concat();
                }
            }
            match short.filter(|_| self.last) {
                Some(s) => body.put_bits(&s.bytes, s.len),
                None if info[i].clear => body.put_bits(&m, info[i].bits),
                None => body.put_bytes(&mu),
            }
            msgs.push(m);
            if let Some(c) = &mut chain {
                return c.prove(&mu, info[i].grind.g);
            }
            let c = tr.prove(&mu, info[i].grind, &mut body, |c| !end || self.short_paths(&self.positions(c))).1;
            if end {
                pos = self.positions(c.clone());
            }
            c
        };
        let without_low = |z: &[u32], n: usize, mut s: BitWriter| {
            for p in z.chunks(n) {
                s.put_all(&p[q..], l);
            }
            Some(s)
        };
        let (mut u, mut first_quotient) = (vec![], vec![]);
        let first = match &self.test {
            Test::Poly(t) => {
                let z = t.combine(x, &rows.coef, &t.multipliers(x, &mut c0));
                let mut c = send(pack(&z, l), without_low(&z, t.n0(), BitWriter::default()));
                u = c.els(&x.k, self.r);
                c
            }
            Test::Pin(t) => {
                let (y, g) = t.pin(x, &mono, &t.sample(x, &mut c0).unwrap());
                first_quotient = g;
                send(pack(&y, l), None)
            }
        };
        let lin = front.prove(&x.k, w, first, &mut |m| send(m, None));
        let table = inverse_powers(&x.k, lin.theta());
        let mut fr = Frobenius::new(&x.k, &table, &lin.moments(&x.k, &omega[..front.elements(&x.k)]));
        let (plan, mut gamma) = (frob_plan(ks as usize, &self.p.list("kfrob")), 0);
        for (i, p) in plan.iter().enumerate() {
            let mut m = fr.message(*p);
            let (n, extra) = (m.len(), i + 1 == plan.len() && !u.is_empty());
            if extra {
                m.push(x.k.dot(&u, &omega.chunks(omega.len() / self.r).map(|a| a.iter().fold(0, |s, y| s ^ y)).collect::<Vec<_>>()));
            }
            let mut c = send(pack(&m, ks), None);
            fr.step(p.1, &c.els(&x.k, n));
            if extra {
                gamma = c.el(&x.k);
            }
        }
        let mut b = lin.pack(&x.k, &fr.images());
        drop(lin);
        b.resize(omega.len(), 0);
        let join = |v: &[El], p: &[u32]| {
            let mut s = BitWriter::default();
            s.put_all(v, ks);
            s.put_all(p, l);
            s
        };
        match &self.test {
            Test::Poly(t) => {
                for (row, u) in b.chunks_mut(t.points()).zip(&u) {
                    let g = x.k.mul(gamma, *u);
                    for y in row {
                        *y ^= g;
                    }
                }
                let (v, p) = t.open(x, &omega, &vals, &b);
                send(join(&v, &p).bytes, Some(join(&v[1..], &p[q..])));
            }
            Test::Pin(t) => {
                let (v, p) = t.fold(x, &omega, &pieces, &b);
                let cut = self.last as usize;
                let f = t.at_zeta(x, send(join(&v[cut..], &p).bytes, None).el(&x.k)).unwrap();
                let (y, g) = t.residue(x, &mono, &f, &t.weights(&f, &b));
                let g1 = t.projection(x, &mut send(pack(&y[..t.k2 - cut], ks), None));
                let z = t.respond(x, &g1, &first_quotient, &g);
                send(pack(&z, l), without_low(&z, t.k() - 1, BitWriter::default()));
            }
        }
        let cols: Vec<Vec<u32>> = pos.iter().map(|p| rows.column(*p as u32)).collect();
        let columns: Vec<Vec<u8>> = cols.iter().map(|c| column_bytes(c, l)).collect();
        if self.last {
            wire.put_all(&pos, self.position_bits());
            for c in &cols {
                wire.put_all(c, l);
            }
        }
        let at = wire.len;
        if let Some(t) = &two {
            wire.put_bytes(&t.open(&rows, &pos).concat());
        }
        if let Some(t) = &sort {
            t.open(&pos, &columns, wire).unwrap();
        }
        PATH_BITS.store((wire.len - at) as u64, std::sync::atomic::Ordering::Relaxed);
        wire.put_bits(&body.bytes, body.len);
        five.map(|f| Opening {
            cap,
            nodes: nodes5(&self.trees, &pos).iter().map(|(h, i)| f.children(*h, *i)).collect(),
            columns,
            msgs,
            nonces,
        })
    }

    /// Fills in the q lowest symbols of the polynomial in the first term of these q equations, so that they hold.
    fn complete(&self, eqs: &[RowEq], cols: &[Vec<u32>], msgs: &mut [Option<Vec<u8>>]) -> Option<()> {
        let (x, l) = (&self.x, self.x.f.l);
        let rhs: Vec<u32> = eqs
            .iter()
            .map(|e| {
                e.terms.iter().fold(x.f.dot(&e.col, &cols[e.query]), |s, t| {
                    s ^ match t {
                        Term::F { msg, off, co } => {
                            x.f.dot(co, &BitReader { bytes: msgs[*msg].as_ref().unwrap(), at: *off }.smalls(co.len(), l).unwrap())
                        }
                        Term::K { msg, off, co } => {
                            x.trace(x.k.dot(co, &BitReader { bytes: msgs[*msg].as_ref().unwrap(), at: *off }.els(co.len(), x.k.s).unwrap()))
                        }
                    }
                })
            })
            .collect();
        let low = x.f.solve(
            eqs.iter()
                .map(|e| match &e.terms[0] {
                    Term::F { co, .. } => co[..self.q].to_vec(),
                    _ => unreachable!(),
                })
                .collect(),
            &rhs,
        )?;
        let Term::F { msg, off, .. } = eqs[0].terms[0] else { unreachable!() };
        let m = msgs[msg].as_mut().unwrap();
        for (i, y) in low.iter().enumerate() {
            for b in 0..l as usize {
                let p = off + i * l as usize + b;
                m[p / 8] ^= ((y >> b & 1) as u8) << (p % 8);
            }
        }
        Some(())
    }

    /// Reads the layer's part of the proof. The last layer accepts or refuses; a hidden layer extends the statement and leaves its decision.
    pub fn verify<F: Front>(&self, cx: &mut Context, front: &F, wire: &mut BitReader) -> Option<Decision> {
        let (x, info, q) = (&self.x, self.info(front), self.q);
        let (l, ks, end) = (x.f.l, x.k.s, info.len() - 1);
        let (mut pos, mut cols) = (vec![], vec![]);
        let mut tr = Transcript::new(self.index, &cx.id, &cx.statement, &front.describe());
        let mu0 = if self.last {
            pos = wire.els(q, self.position_bits())?.iter().map(|p| *p as u64).collect();
            if (0..q).any(|i| pos[i] >= self.n || pos[..i].contains(&pos[i])) {
                return None;
            }
            cols = (0..q).map(|_| wire.smalls(self.r, l)).collect::<Option<_>>()?;
            let (t, h, columns) = (self.trees.len(), self.trees[0], cols.iter().map(|c| column_bytes(c, l)).collect::<Vec<_>>());
            if let Some(s) = &self.sorted {
                sorted::rebuild(s, &tr.cv, &pos, &columns, wire)?
            } else {
                let sent: Vec<Digest> = wire.get_bytes(32 * siblings2(t, h, &pos))?.chunks(32).map(|c| c.try_into().unwrap()).collect();
                roots_from(t, h, self.index, &pos, &columns, &sent).concat()
            }
        } else {
            wire.get_bits(info[0].seed.1)?
        };
        let (alpha, sponge) = (tr.cv, self.sponge(cx, front));
        let (nu, mut c0) = if self.seeded {
            (0, seeds::expand(self.index, 0, &alpha, &mu0, false))
        } else {
            tr.verify(&mu0, info[0].grind, wire, |_| true)?
        };
        let (mut mu, mut nus, mut msgs, mut ch) = (vec![mu0], vec![nu], vec![None], vec![]);
        // polynomials of n symbols whose q lowest are left at zero
        let read_short = |wire: &mut BitReader, mut s: BitWriter, count: usize, n: usize| {
            for _ in 0..count {
                s.put_all(&vec![0u32; q], l);
                s.put_all(&wire.smalls(n - q, l)?, l);
            }
            Some(s.bytes)
        };
        let (mut mult, mut sample) = (vec![], None);
        match &self.test {
            Test::Poly(t) => mult = t.multipliers(x, &mut c0),
            Test::Pin(t) => sample = Some(t.sample(x, &mut c0)?),
        }
        for i in 1..end + !self.last as usize {
            if self.seeded {
                msgs.push(if info[i].clear { Some(wire.get_bits(info[i].bits)?) } else { None });
                mu.push(wire.get_bits(info[i].seed.1)?);
                let (nu, c) = if i < end {
                    (0, seeds::expand(self.index, i, &alpha, &mu[i], info[i].seed.2))
                } else {
                    Transcript::last(self.index).verify(&mu[i], info[i].grind, wire, |c| self.short_paths(&self.positions(c)))?
                };
                nus.push(nu);
                ch.push(c);
                continue;
            }
            match &self.test {
                Test::Poly(t) if self.last && i == 1 => {
                    msgs.push(Some(read_short(wire, BitWriter::default(), t.eta, t.n0())?));
                    for e in t.equations_z(x, &mult, &pos, 1).chunks(q) {
                        self.complete(e, &cols, &mut msgs)?;
                    }
                    mu.push(msgs[1].clone()?);
                }
                _ if info[i].clear => {
                    mu.push(wire.get_bits(info[i].bits)?);
                    msgs.push(Some(mu[i].clone()));
                }
                _ => {
                    mu.push(wire.get_bytes(32)?);
                    msgs.push(None);
                }
            }
            if !self.chain {
                let (nu, c) = tr.verify(&mu[i], info[i].grind, wire, |c| i < end || self.short_paths(&self.positions(c)))?;
                nus.push(nu);
                ch.push(c);
            }
        }
        let mut state = vec![];
        if self.chain {
            let gs: Vec<f64> = info[1..end].iter().map(|i| i.grind.g).collect();
            (ch, state) = Chain::new(&tr, &gs).verify(&mut tr, &mu[1..], &gs, wire)?;
        }
        if !self.last {
            pos = self.positions(ch.pop()?);
            for (m, n) in mu.iter().zip(&nus) {
                cx.statement.extend(m);
                cx.statement.extend(n.to_le_bytes());
            }
            if self.seeded {
                for m in msgs.iter().flatten() {
                    cx.statement.extend(m);
                }
            }
        }
        let mut ch = ch.into_iter();
        let mut first = ch.next()?;
        let u = if let Test::Poly(_) = self.test { first.els(&x.k, self.r) } else { vec![] };
        let nf = front.rounds(&x.k).len();
        let (lin, mut y) = front.verify(&x.k, first, &msgs[2..2 + nf], ch.by_ref().take(nf).collect())?;
        y.hidden.splice(0..0, [vec![], vec![]]);
        let table = inverse_powers(&x.k, lin.theta());
        let mut fr = Frobenius::new(&x.k, &table, &[]);
        let (plan, mut gamma, mut at) = (frob_plan(ks as usize, &self.p.list("kfrob")), 0, 2 + nf);
        for (i, (t, n)) in plan.iter().enumerate() {
            let (mut c, a) = (ch.next()?, t.div_ceil(*n));
            let th = c.els(&x.k, a - 1);
            Frobenius::absorb(&x.k, &mut y, at, &msgs[at], *n, &th);
            fr.step(*n, &th);
            if i + 1 == plan.len() && !u.is_empty() {
                gamma = c.el(&x.k);
                y.absorb(at, &msgs[at], (a - 1) * ks as usize, 1, ks, |_, e| x.k.mul(e, gamma));
            }
            at += 1;
        }
        let mut b = lin.pack(&x.k, &fr.images());
        drop(lin);
        b.resize(self.elements(), 0);
        let (mut rows, mut sums) = (vec![], vec![]);
        match &self.test {
            Test::Poly(t) => {
                let j = t.points();
                for (row, u) in b.chunks_mut(j).zip(&u) {
                    let g = x.k.mul(gamma, *u);
                    for y in row {
                        *y ^= g;
                    }
                }
                let eqs = t.equations_open(x, &b, &pos, at);
                if self.last {
                    let v = wire.els(j - 1, ks)?;
                    let mut s = BitWriter::default();
                    s.put(v.iter().fold(y.konst, |s, e| s ^ e), ks);
                    s.put_all(&v, ks);
                    msgs.push(Some(read_short(wire, s, 1, t.k - 1)?));
                    self.complete(&eqs, &cols, &mut msgs)?;
                } else {
                    y.absorb(at, &msgs[at], 0, j, ks, |_, e| e);
                    sums.push(y);
                    rows = t.equations_z(x, &mult, &pos, 1);
                    rows.extend(eqs);
                }
            }
            Test::Pin(t) => {
                let (j, f) = (t.points(), t.at_zeta(x, ch.next()?.el(&x.k))?);
                let prepend = |e: El, m: &[u8], bits: usize| {
                    let mut s = BitWriter::default();
                    s.put(e, ks);
                    s.put_bits(m, bits);
                    s
                };
                if self.last {
                    let m = msgs[at].take()?;
                    let e = BitReader::new(&m).els(j - 1, ks)?.iter().fold(y.konst, |s, e| s ^ e);
                    msgs[at] = Some(prepend(e, &m, info[at].bits).bytes);
                }
                let mut top = Affine::default();
                top.absorb(at, &msgs[at], 0, j, ks, |i, e| f.maps[i].ap(e));
                top.absorb(at, &msgs[at], j * ks as usize, t.k1 - 1, l, |i, e| x.k.mul(x.embed(e as u32), f.quotient[i]));
                if self.last {
                    let mut s = BitWriter::default();
                    s.put_bits(msgs[at + 1].as_ref()?, info[at + 1].bits);
                    s.put(top.konst, ks);
                    msgs[at + 1] = Some(s.bytes);
                } else {
                    top.absorb(at + 1, &msgs[at + 1], (t.k2 - 1) * ks as usize, 1, ks, |_, e| e);
                    y.absorb(at, &msgs[at], 0, j, ks, |_, e| e);
                    sums = vec![y, top];
                }
                rows = t.equations(x, &sample?, &f, &t.weights(&f, &b), &t.projection(x, &mut ch.next()?), &pos, [1, at + 1, at + 2]);
                if self.last {
                    msgs.push(Some(read_short(wire, BitWriter::default(), t.eta, t.k() - 1)?));
                    for e in rows.chunks(q) {
                        self.complete(e, &cols, &mut msgs)?;
                    }
                }
            }
        }
        if self.last {
            tr.verify(&[state, msgs[end].take()?].concat(), info[end].grind, wire, |c| self.positions(c) == pos)?;
        }
        Some(Decision { info, mu, msgs, sponge, pos, rows, sums })
    }
}

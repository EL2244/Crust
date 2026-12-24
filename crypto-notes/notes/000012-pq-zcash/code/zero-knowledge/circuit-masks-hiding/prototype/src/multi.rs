//! Protocol M over F_p: GKR for the lookups, one zerocheck for all tables, and WHIR. Only the first table has terms,
//! all on one bus.
use crate::circuit::*;
use crate::expr::*;
use crate::field::*;
use crate::hash::*;
use crate::whir::*;
use std::ops::Range;

#[derive(Clone)]
pub struct Table {
    pub logh: usize,
    pub width: usize,
    pub next: Vec<usize>,
    pub constraints: Vec<Ex>,
    pub terms: Vec<Term>,
    pub pubs: Vec<Vec<F>>,
    /// A selector is 1 on the rows whose bits in the range all have the given value.
    pub sels: Vec<(Range<usize>, bool)>,
}
#[derive(Clone)]
pub struct Air {
    pub tables: Vec<Table>,
    pub keyed: bool,
}
impl Table {
    pub fn null(&self) -> bool {
        self.constraints.is_empty()
    }
    pub fn degree(&self) -> usize {
        self.constraints.iter().map(|&e| degree(e, &|_| 1)).max().unwrap_or(0)
    }
    pub fn selector(&self, s: usize) -> Vec<F> {
        let (r, bit) = &self.sels[s];
        (0..1usize << self.logh)
            .map(|x| F::new(r.clone().all(|i| (x >> (self.logh - 1 - i) & 1 == 1) == *bit) as u32))
            .collect()
    }
}
impl Air {
    pub fn plain(c: &Circuit) -> Air {
        Air {
            keyed: false,
            tables: vec![Table {
                logh: c.logn,
                width: c.width,
                next: vec![POS],
                constraints: c.constraints.clone(),
                terms: c.terms.clone(),
                pubs: c.pubs.clone(),
                sels: vec![(0..c.logn, false)],
            }],
        }
    }
    pub fn degree(&self) -> usize {
        self.tables.iter().map(|t| t.degree()).max().unwrap()
    }
    pub fn rounds(&self) -> usize {
        self.tables.iter().filter(|t| !t.null()).map(|t| t.logh).max().unwrap()
    }
    /// The offset of each table's first column in the vector of cells, taller tables first, and the vector's number of
    /// variables.
    pub fn offsets(&self) -> (Vec<usize>, usize) {
        let mut order: Vec<usize> = (0..self.tables.len()).collect();
        order.sort_by_key(|&i| usize::MAX - self.tables[i].logh);
        let (mut off, mut at) = (vec![0; order.len()], 0usize);
        for i in order {
            off[i] = at;
            at += self.tables[i].width << self.tables[i].logh
        }
        (off, at.next_power_of_two().trailing_zeros() as usize)
    }
    /// The claims of step 4, in the order in which their values are sent.
    pub fn claims(&self) -> Vec<Claim> {
        self.tables
            .iter()
            .zip(self.offsets().0)
            .flat_map(|(t, off)| {
                (0..t.width).map(|c| (c, false)).chain(t.next.iter().map(|&c| (c, true))).map(move |(c, next)| Claim {
                    offset: off + (c << t.logh),
                    logh: t.logh,
                    next,
                })
            })
            .collect()
    }
}
pub struct Key {
    pub air: Air,
    pub degree: usize,
    terms: Program,
    programs: Vec<Program>,
    cells: Vec<F>,
    tree: Tree,
    claims: Vec<Claim>,
    pub name: Vec<F>,
}
impl Key {
    pub fn new(air: Air) -> Key {
        let t = &air.tables[0];
        let mut cells = t.pubs.concat();
        cells.resize(cells.len().next_power_of_two(), F::ZERO);
        let tree = commit(&cells, None, None);
        let programs: Vec<Program> = air
            .tables
            .iter()
            .map(|t| {
                Program::new(
                    &t.constraints.iter().copied().chain(t.terms.iter().flat_map(|t| t.all())).collect::<Vec<_>>(),
                )
            })
            .collect();
        let shape = format!(
            "M {} {:?}",
            air.keyed,
            air.tables
                .iter()
                .zip(&programs)
                .map(|(t, p)| (t.logh, t.width, &t.next, &t.sels, t.terms.len(), p.describe()))
                .collect::<Vec<_>>()
        );
        let name =
            [tree.root().to_vec(), Rng::new(blake3::hash(shape.as_bytes()).as_bytes()).elements(DIGEST)].concat();
        let claims = (0..t.pubs.len()).map(|c| Claim { offset: c << t.logh, logh: t.logh, next: false }).collect();
        Key {
            degree: air.degree(),
            terms: Program::new(&t.terms.iter().flat_map(|t| t.all()).collect::<Vec<_>>()),
            programs,
            cells,
            tree,
            claims,
            name,
            air,
        }
    }
}

/// Columns during a sumcheck that binds the top variable first: over F, over E in lanes, and over E.
pub enum Cols {
    Base(Vec<Vec<V>>),
    Wide(Vec<Vec<EV>>),
    Narrow(Vec<Vec<E>>),
}
fn pack(v: &[E]) -> Vec<EV> {
    v.chunks(16).map(|c| EV::from(|k| c[k])).collect()
}
fn fold<T: Ring, X: Over<T>>(cols: &[Vec<T>], r: E) -> Vec<Vec<X>> {
    cols.iter()
        .map(|c| {
            let (lo, hi) = c.split_at(c.len() / 2);
            lo.iter().zip(hi).map(|(&a, &b)| X::base(a) + X::ext(r).times(b - a)).collect()
        })
        .collect()
}
/// The sums of w(x) f(X, x) at X = 0, 2, ..., degree.
fn sums<T: Ring, X: Over<T>>(cols: &[Vec<T>], w: &[X], degree: usize, mut f: impl FnMut(&[T]) -> X) -> Vec<X> {
    let (mut s, h) = (vec![X::zero(); degree], w.len());
    for j in 0..h {
        let mut at: Vec<T> = cols.iter().map(|c| c[j]).collect();
        s[0] = s[0] + w[j] * f(&at);
        let step: Vec<T> = cols.iter().map(|c| c[j + h] - c[j]).collect();
        for (a, &d) in at.iter_mut().zip(&step) {
            *a = *a + d
        }
        for x in 1..degree {
            for (a, &d) in at.iter_mut().zip(&step) {
                *a = *a + d
            }
            s[x] = s[x] + w[j] * f(&at)
        }
    }
    s
}
/// What a sumcheck sums, at each of the three representations.
pub trait Summand {
    fn at<T: Ring, X: Over<T>>(&self, v: &[T], regs: &mut (Vec<T>, Vec<T>, Vec<T>)) -> X;
}
impl Cols {
    pub fn base(cols: &[Vec<F>]) -> Cols {
        Cols::Base(cols.iter().map(|c| c.chunks(16).map(|x| V::from(|k| x[k])).collect()).collect())
    }
    fn ext(cols: &[&[E]]) -> Cols {
        if cols[0].len() >= 32 {
            Cols::Wide(cols.iter().map(|c| pack(c)).collect())
        } else {
            Cols::Narrow(cols.iter().map(|c| c.to_vec()).collect())
        }
    }
    pub fn round(&self, rest: &[E], degree: usize, f: &impl Summand) -> Vec<E> {
        let w = eq_table(rest);
        match self {
            Cols::Base(c) => {
                let mut r = Default::default();
                sums::<V, EV>(c, &pack(&w), degree, |v| f.at(v, &mut r)).iter().map(|x| x.sum()).collect()
            }
            Cols::Wide(c) => {
                let mut r = Default::default();
                sums::<EV, EV>(c, &pack(&w), degree, |v| f.at(v, &mut r)).iter().map(|x| x.sum()).collect()
            }
            Cols::Narrow(c) => {
                let mut r = Default::default();
                sums::<E, E>(c, &w, degree, |v| f.at(v, &mut r))
            }
        }
    }
    pub fn bind(&mut self, r: E) {
        let c = match self {
            Cols::Base(c) => fold::<V, EV>(c, r),
            Cols::Wide(c) => fold::<EV, EV>(c, r),
            Cols::Narrow(c) => {
                *c = fold::<E, E>(c, r);
                return;
            }
        };
        *self = if c[0].len() > 1 {
            Cols::Wide(c)
        } else {
            Cols::Narrow(c.iter().map(|x| (0..16).map(|k| x[0].lane(k)).collect()).collect())
        }
    }
    pub fn values(&self) -> Vec<E> {
        let Cols::Narrow(c) = self else { panic!() };
        c.iter().map(|x| x[0]).collect()
    }
}
/// The value at r of the round polynomial s with (1 - y) s(0) + y s(1) = claim and the given values at 0, 2, 3, ...
fn advance(claim: E, y: E, sent: &[E], r: E) -> Check<E> {
    ensure(y != E::ZERO, "challenges not good")?;
    let mut s = sent.to_vec();
    s.insert(1, (claim - (E::ONE - y) * s[0]) * y.inv());
    Ok(s.iter().enumerate().fold(E::ZERO, |a, (i, &v)| {
        a + (0..s.len())
            .filter(|&j| j != i)
            .fold(v, |m, j| m * (r - E::lift(F::new(j as u32))).scale(F::int(i as i64 - j as i64).inv()))
    }))
}
struct Fractions(E);
impl Summand for Fractions {
    fn at<T: Ring, X: Over<T>>(&self, v: &[T], _: &mut (Vec<T>, Vec<T>, Vec<T>)) -> X {
        X::base(v[0] * v[3] + v[1] * v[2]) + X::ext(self.0).times(v[2] * v[3])
    }
}
/// A table's constraints and, for the first table, the link, as one weighted sum of the outputs of its program.
pub struct Weighted<'a> {
    table: &'a Table,
    program: &'a Program,
    weights: Vec<E>,
    constant: E,
    inst: &'a [F],
}
impl Summand for Weighted<'_> {
    fn at<T: Ring, X: Over<T>>(&self, v: &[T], regs: &mut (Vec<T>, Vec<T>, Vec<T>)) -> X {
        let t = self.table;
        let (main, rest) = v.split_at(t.width);
        let (next, rest) = rest.split_at(t.next.len());
        let (public, sel) = rest.split_at(t.pubs.len());
        regs.0.resize(t.width, T::zero());
        for (&c, &x) in t.next.iter().zip(next) {
            regs.0[c] = x
        }
        self.program.run(&Row { main, next: &regs.0, public, sel, inst: self.inst }, &mut regs.1, &mut regs.2);
        regs.2.iter().zip(&self.weights).fold(X::ext(self.constant), |s, (&x, &w)| s + X::ext(w).times(x))
    }
}
/// The challenges of steps 2 and 3. The point zeta is the row part of the point at which GKR ends.
pub struct Batch {
    pub offset: E,
    pub beta: Vec<E>,
    pub alpha: E,
    pub alpha2: E,
    eta: [E; 2],
    term: Vec<E>,
    pub zeta: Vec<E>,
}
pub fn summands<'a>(key: &'a Key, b: &Batch, inst: &'a [F]) -> Vec<Weighted<'a>> {
    key.air
        .tables
        .iter()
        .zip(&key.programs)
        .zip(powers(b.alpha2, key.programs.len()))
        .map(|((t, program), a2)| {
            let mut weights: Vec<E> = powers(b.alpha, t.constraints.len()).iter().map(|&a| a * a2).collect();
            let mut constant = E::ZERO;
            for (term, &e) in t.terms.iter().zip(&b.term) {
                weights.push(e * b.eta[0]);
                weights.extend(b.beta[..term.tuple.len()].iter().map(|&x| -(x * e * b.eta[1])));
                constant = constant + e * b.eta[1] * b.offset
            }
            Weighted { table: t, program, weights, constant, inst }
        })
        .collect()
}
pub fn next_view(c: &[F]) -> Vec<F> {
    c[1..].iter().chain(c.last()).copied().collect()
}
pub fn columns(t: &Table, trace: &[Vec<F>]) -> Cols {
    Cols::base(
        &trace
            .iter()
            .cloned()
            .chain(t.next.iter().map(|&c| next_view(&trace[c])))
            .chain(t.pubs.iter().cloned())
            .chain((0..t.sels.len()).map(|s| t.selector(s)))
            .collect::<Vec<_>>(),
    )
}
pub fn cells(air: &Air, trace: &[Vec<Vec<F>>]) -> Vec<F> {
    let (off, m) = air.offsets();
    let mut v = vec![F::ZERO; 1 << m];
    for (t, o) in trace.iter().zip(off) {
        let all = t.concat();
        v[o..o + all.len()].copy_from_slice(&all)
    }
    v
}
/// What a run computed, for Test W and the coupling test.
pub struct Run {
    pub batch: Batch,
    pub r: Vec<E>,
    pub rounds: Vec<E>,
    pub opening: Opening,
}

pub fn prove(key: &Key, trace: &[Vec<Vec<F>>], inst: &[F], rng: Option<&mut Rng>, ch: &mut Prover) -> Check<Run> {
    let air = &key.air;
    let (t0, n, degree) = (&air.tables[0], air.rounds(), key.degree);
    // 1. Trace
    let cells = cells(air, trace);
    let tree = commit(&cells, rng, Some(ch));
    let (offset, beta) = (ch.challenge(), powers(ch.challenge(), t0.terms[0].tuple.len()));
    // 2. Lookups. A leaf is a term at a row, and each layer adds the two halves of the layer below.
    let bits = t0.terms.len().next_power_of_two().trailing_zeros() as usize;
    let (mut num, mut den) = (vec![E::ZERO; 1 << (bits + n)], vec![E::ONE; 1 << (bits + n)]);
    for r in (0..1 << n).step_by(16) {
        let v = key.terms.eval(&Row {
            main: &lanes(&trace[0], r, false),
            next: &[],
            public: &lanes(&t0.pubs, r, false),
            sel: &[],
            inst,
        });
        for (i, v) in v.chunks(1 + beta.len()).enumerate() {
            let d = v[1..].iter().zip(&beta).fold(offset.wide(), |a, (&x, b)| a - b.wide().times(x));
            for k in 0..16 {
                num[(i << n) + r + k] = E::lift(v[0].0[k]);
                den[(i << n) + r + k] = d.lane(k)
            }
        }
    }
    let mut layers = vec![(num, den)];
    while layers.last().unwrap().0.len() > 2 {
        let (a, b) = layers.last().unwrap();
        let h = a.len() / 2;
        let up =
            ((0..h).map(|x| a[x] * b[x + h] + a[x + h] * b[x]).collect(), (0..h).map(|x| b[x] * b[x + h]).collect());
        layers.push(up)
    }
    let mut point = vec![];
    for (a, b) in layers.iter().rev() {
        let h = a.len() / 2;
        let (mut c, mut r) = (Cols::ext(&[&a[..h], &a[h..], &b[..h], &b[h..]]), vec![]);
        let f = Fractions(if h > 1 { ch.challenge() } else { E::ZERO });
        for i in 0..point.len() {
            ch.send_ext(&c.round(&point[i + 1..], 2, &f));
            r.push(ch.challenge());
            c.bind(r[i])
        }
        ch.send_ext(&c.values());
        point = [vec![ch.challenge()], r].concat()
    }
    // 3. Zerocheck. Rounds before the last n carry only the link, which is constant in them, so nothing is sent.
    let batch = Batch {
        offset,
        beta,
        alpha: ch.challenge(),
        alpha2: ch.challenge(),
        eta: [ch.challenge(), ch.challenge()],
        term: eq_table(&point[..bits]),
        zeta: point[bits..].to_vec(),
    };
    let mut r = ch.challenges(air.tables.iter().map(|t| t.logh).max().unwrap() - n);
    let f = summands(key, &batch, inst);
    let mut cols: Vec<Cols> = air.tables.iter().zip(trace).map(|(t, c)| columns(t, c)).collect();
    let mut rounds = vec![];
    for i in 0..n {
        let active = |t: &Table| !t.null() && t.logh >= n - i;
        let mut s = vec![E::ZERO; degree];
        for (j, t) in air.tables.iter().enumerate() {
            if active(t) {
                for (a, b) in s.iter_mut().zip(cols[j].round(&batch.zeta[i + 1..], degree, &f[j])) {
                    *a = *a + b
                }
            }
        }
        ch.send_ext(&s);
        rounds.extend(s);
        let x = ch.challenge();
        r.push(x);
        for (j, t) in air.tables.iter().enumerate() {
            if active(t) {
                cols[j].bind(x)
            }
        }
    }
    // 4. Openings, and 5. WHIR on the trace and on the key
    for (t, c) in air.tables.iter().zip(&mut cols) {
        if t.null() {
            for &x in &r[r.len() - t.logh..] {
                c.bind(x)
            }
        }
        ch.send_ext(&c.values()[..t.width + t.next.len() + t.pubs.len()])
    }
    let opening = open(&cells, &tree, &air.claims(), &r, ch);
    open(&key.cells, &key.tree, &key.claims, &r, ch);
    Ok(Run { batch, r, rounds, opening })
}

pub fn verify(key: &Key, inst: &[F], ch: &mut Verifier) -> Check<()> {
    let air = &key.air;
    let (t0, n, degree, m) = (&air.tables[0], air.rounds(), key.degree, air.offsets().1);
    let trace = Commitment::receive(air.keyed, 1 << K, leaves0(m), ch)?;
    let (offset, beta) = (ch.challenge(), powers(ch.challenge(), t0.terms[0].tuple.len()));
    let bits = t0.terms.len().next_power_of_two().trailing_zeros() as usize;
    let (mut point, mut num, mut den) = (vec![], E::ZERO, E::ZERO);
    for layer in 0..bits + n {
        let eta = if layer > 0 { ch.challenge() } else { E::ZERO };
        let (mut claim, mut r) = (num + eta * den, vec![]);
        for &y in &point {
            let s = ch.recv_ext(2)?;
            let x = ch.challenge();
            claim = advance(claim, y, &s, x)?;
            r.push(x)
        }
        let v = ch.recv_ext(4)?;
        ensure(
            v[0] * v[3] + v[1] * v[2] + eta * v[2] * v[3] == claim && (layer > 0 || v[2] * v[3] != E::ZERO),
            "GKR layer",
        )?;
        let x = ch.challenge();
        (num, den) = (v[0] + x * (v[1] - v[0]), v[2] + x * (v[3] - v[2]));
        point = [vec![x], r].concat()
    }
    let batch = Batch {
        offset,
        beta,
        alpha: ch.challenge(),
        alpha2: ch.challenge(),
        eta: [ch.challenge(), ch.challenge()],
        term: eq_table(&point[..bits]),
        zeta: point[bits..].to_vec(),
    };
    let mut r = ch.challenges(air.tables.iter().map(|t| t.logh).max().unwrap() - n);
    let padding = batch.term[t0.terms.len()..].iter().fold(E::ZERO, |a, &b| a + b);
    let mut claim = batch.eta[0] * num + batch.eta[1] * (den - padding);
    for &y in &batch.zeta {
        let s = ch.recv_ext(degree)?;
        let x = ch.challenge();
        claim = advance(claim, y, &s, x)?;
        r.push(x)
    }
    let (mut values, mut public, mut last) = (vec![], vec![], E::ZERO);
    for (t, f) in air.tables.iter().zip(summands(key, &batch, inst)) {
        let mut v = ch.recv_ext(t.width + t.next.len() + t.pubs.len())?;
        values.extend(&v[..t.width + t.next.len()]);
        public.extend(&v[t.width + t.next.len()..]);
        let x = &r[r.len() - t.logh..];
        v.extend(
            t.sels
                .iter()
                .map(|(s, bit)| x[s.clone()].iter().fold(E::ONE, |a, &y| a * if *bit { y } else { E::ONE - y })),
        );
        if !t.null() {
            last = last + f.at::<E, E>(&v, &mut Default::default())
        }
    }
    ensure(last == claim, "constraints at r")?;
    check(&trace, m, &air.claims(), &values, &r, ch)?;
    let m = key.cells.len().trailing_zeros() as usize;
    check(&Commitment { key: None, root: key.tree.root(), w: 1 << K, n: leaves0(m) }, m, &key.claims, &public, &r, ch)?;
    ch.finish()
}

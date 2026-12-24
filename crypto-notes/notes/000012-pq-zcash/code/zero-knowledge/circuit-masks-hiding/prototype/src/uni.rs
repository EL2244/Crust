//! Protocol U for one table at rate 1/16: prover and verifier. They do not know which columns are masks.
use crate::circuit::*;
use crate::expr::*;
use crate::field::*;
use crate::hash::*;
use crate::ntt::*;

pub const QUERIES: usize = 56;
const FOLDS: [usize; 2] = [16, 16];
/// Bits of proof of work before (lambda, beta), gamma, each fold and the queries; see params.py.
const GRIND: [usize; 4] = [2, 15, 6, 21];
pub const HALF: usize = 3; // the selector X^(N/2) + 1; selector 4 + i is the i-th monomial
fn shift() -> F {
    F::new(3)
}

#[derive(Clone)]
pub struct Air {
    pub logn: usize,
    pub width: usize,
    pub pubs: Vec<Vec<F>>,
    pub constraints: Vec<Ex>,
    pub groups: Vec<Vec<Term>>,
    pub monomials: Vec<usize>,
    pub d: usize,
    pub keyed: bool,
}
impl Air {
    pub fn plain(c: &Circuit) -> Air {
        Air {
            logn: c.logn,
            width: c.width,
            pubs: c.pubs.clone(),
            constraints: c.constraints.clone(),
            groups: c.terms.chunks(2).map(|g| g.to_vec()).collect(),
            monomials: vec![],
            d: 2,
            keyed: false,
        }
    }
    pub fn tuple_width(&self) -> usize {
        self.groups.iter().flatten().map(|t| t.tuple.len()).max().unwrap()
    }
    /// The degree in X of a leaf.
    pub fn leaf_degree(&self, leaf: Node) -> usize {
        let n = 1 << self.logn;
        match leaf {
            Node::Sel(STEP) => 1,
            Node::Sel(HALF) => n / 2,
            Node::Sel(i) if i > HALF => self.monomials[i - HALF - 1],
            _ => n - 1,
        }
    }
    /// A bound on the true degree of everything that the quotient combines.
    pub fn true_degree(&self) -> usize {
        let deg = |e: Ex| degree(e, &|l| self.leaf_degree(l));
        let n = 1 << self.logn;
        let groups = self.groups.iter().map(|g| {
            let den: Vec<usize> = g.iter().map(|t| t.tuple.iter().map(|&e| deg(e)).max().unwrap()).collect();
            let all: usize = den.iter().sum();
            g.iter().zip(&den).map(|(t, d)| deg(t.count) + all - d).max().unwrap().max(n - 1 + all)
        });
        self.constraints.iter().map(|&e| deg(e)).chain(groups).chain([2 * n - 2]).max().unwrap()
    }
    /// The selectors at a point x outside the rows.
    fn selectors<X: Ring>(&self, x: X, inv: impl Fn(X) -> X, power: impl Fn(usize) -> X) -> Vec<X> {
        let (n, gi) = (1usize << self.logn, F::root(self.logn).inv());
        let z = (power(n) - X::one()).scale(F::new(n as u32).inv());
        let i = inv((x - X::one()) * (x - X::lift(gi)));
        let mut s = vec![
            z * i * (x - X::lift(gi)),
            (z * i * (x - X::one())).scale(gi),
            x - X::lift(gi),
            power(n / 2) + X::one(),
        ];
        s.extend(self.monomials.iter().map(|&k| power(k)));
        s
    }
    /// The selectors on the rows, as columns.
    pub fn row_selectors(&self) -> Vec<Vec<F>> {
        let (n, g) = (1usize << self.logn, F::root(self.logn));
        let unit = |r: usize| (0..n).map(|i| F::new((i == r) as u32)).collect::<Vec<_>>();
        let mut s = vec![
            unit(0),
            unit(n - 1),
            powers(g, n).iter().map(|&x| x - g.inv()).collect(),
            (0..n).map(|i| F::new(2 - 2 * (i as u32 % 2))).collect(),
        ];
        s.extend(self.monomials.iter().map(|&k| powers(pow(g, k as u64), n)));
        s
    }
}
pub struct Key {
    pub air: Air,
    pubs: Vec<Vec<F>>,
    tree: Tree,
    all: Program,
    terms: Program,
    pub name: Vec<F>,
}
impl Key {
    pub fn new(air: Air) -> Key {
        let pubs = interpolate(&air.pubs, F::ONE);
        let tree = Tree::commit(encode_cols(&pubs, 16 << air.logn, shift()), None, None);
        let t: Vec<Ex> = air.groups.iter().flatten().flat_map(|t| t.all()).collect();
        let all = Program::new(&[air.constraints.clone(), t.clone()].concat());
        let shape = format!(
            "U {} {} {:?} {} {} {:?} {}",
            air.logn,
            air.width,
            air.monomials,
            air.d,
            air.keyed,
            air.groups.iter().map(|g| g.iter().map(|t| (t.bus, t.tuple.len())).collect::<Vec<_>>()).collect::<Vec<_>>(),
            all.describe()
        );
        let name =
            [tree.root().to_vec(), Rng::new(blake3::hash(shape.as_bytes()).as_bytes()).elements(DIGEST)].concat();
        Key { pubs, tree, all, terms: Program::new(&t), air, name }
    }
}
/// The challenges of the lookup argument: powers of beta, offsets, and the inverse denominators of constant tuples.
pub struct Lookup {
    beta: Vec<E>,
    pub offset: Vec<E>,
    fixed: Vec<Vec<Option<E>>>,
}
impl Lookup {
    fn new(air: &Air, lambda: E, beta: E) -> Option<Lookup> {
        let w = air.tuple_width();
        let beta = powers(beta, w + 1);
        let offset: Vec<E> = (0..=air.groups.iter().flatten().map(|t| t.bus).max().unwrap())
            .map(|b| lambda + beta[w].scale(F::new(b as u32 + 1)))
            .collect();
        if !beta[1].generates() || !offset.iter().all(|a| a.generates()) {
            return None;
        }
        let fixed = air
            .groups
            .iter()
            .map(|g| {
                g.iter()
                    .map(|t| {
                        t.tuple
                            .iter()
                            .zip(&beta)
                            .try_fold(offset[t.bus], |a, (v, b)| Some(a - b.scale(v.constant()?)))
                            .filter(|&a| a != E::ZERO)
                            .map(|a| a.inv())
                    })
                    .collect()
            })
            .collect();
        Some(Lookup { beta, offset, fixed })
    }
    /// For each group: the sum of its constant terms, and the count and denominator of each other term.
    fn split<T: Ring, X: Over<T>>(&self, air: &Air, mut vals: &[T]) -> Vec<(X, Vec<(T, X)>)> {
        air.groups
            .iter()
            .zip(&self.fixed)
            .map(|(g, fixed)| {
                let (mut sum, mut rest) = (X::zero(), vec![]);
                for (t, f) in g.iter().zip(fixed) {
                    let (v, tail) = vals.split_at(1 + t.tuple.len());
                    vals = tail;
                    match f {
                        Some(i) => sum = sum + X::ext(*i).times(v[0]),
                        None => rest.push((
                            v[0],
                            v[1..]
                                .iter()
                                .zip(&self.beta)
                                .fold(X::ext(self.offset[t.bus]), |a, (&x, &b)| a - X::ext(b).times(x)),
                        )),
                    }
                }
                (sum, rest)
            })
            .collect()
    }
}
/// Gamma at one point: constraints, the definitions of the phi_c with denominators cleared, and the three rules of psi.
fn gamma<T: Ring, X: Over<T>>(
    air: &Air,
    lk: &Lookup,
    alpha: &[X],
    vals: &[T],
    sel: &[T],
    look: &[X],
    psi_next: X,
    theta: E,
) -> X {
    let (nc, k) = (air.constraints.len(), air.groups.len());
    let mut acc = vals[..nc].iter().zip(alpha).fold(X::zero(), |s, (&c, &a)| s + a.times(c));
    for (c, (sum, rest)) in lk.split::<T, X>(air, &vals[nc..]).into_iter().enumerate() {
        let (num, den) = rest.into_iter().fold((X::zero(), X::one()), |(n, d), (m, e)| (n * e + d.times(m), d * e));
        acc = acc + alpha[nc + c] * ((look[c] - sum) * den - num)
    }
    let (phi, psi) = (look[..k].iter().fold(X::zero(), |a, &b| a + b), look[k]);
    acc + alpha[nc + k] * psi.times(sel[FIRST])
        + alpha[nc + k + 1] * (psi_next - psi - phi).times(sel[STEP])
        + alpha[nc + k + 2] * (X::ext(theta) - psi - phi).times(sel[LAST])
}
fn split_coords(v: &[E]) -> Vec<Vec<F>> {
    (0..D).map(|i| v.iter().map(|e| e.0[i]).collect()).collect()
}
fn join<T: Ring>(v: &[T]) -> Vec<Ext<T>> {
    v.chunks(D).map(|c| Ext(std::array::from_fn(|i| c[i]))).collect()
}
/// The blind spot z* of the batch mask, if the remaining conditions of Good hold.
pub fn blind_spot(logn: usize, w: usize, z: E, gamma: E) -> Option<E> {
    let (g, kappa) = (F::root(logn), pow(gamma, w as u64));
    let outside =
        |x: E| x != E::ZERO && pow(x, 1 << logn) != E::ONE && pow(x.scale(shift().inv()), 16 << logn) != E::ONE;
    if !gamma.generates() || !outside(z) || kappa == -E::ONE {
        return None;
    }
    let s = z * (kappa + E::lift(g)) * (kappa + E::ONE).inv();
    (outside(s) && !z.orbit().contains(&s) && !z.scale(g).orbit().contains(&s)).then_some(s)
}
/// What a run computed, for the coupling test. Columns are given by their coefficients.
pub struct Run {
    pub main: Vec<Vec<F>>,
    pub look: Vec<Vec<F>>,
    pub quotient: Vec<Vec<F>>,
    pub batch: Vec<E>,
    pub offset: E,
    pub alpha: E,
    pub z: E,
    pub gamma: E,
    pub queries: Vec<F>,
    pub omega: Vec<F>,
}

/// One attempt. It stops at a pole or at challenges that are not good. The randomness is for the keys and salts.
pub fn prove(key: &Key, trace: &[Vec<F>], inst: &[F], mut rng: Option<&mut Rng>, ch: &mut Prover) -> Check<Run> {
    let air = &key.air;
    let (n, d, k, g) = (1usize << air.logn, air.d, air.groups.len(), F::root(air.logn));
    let commit = |c: &[Vec<F>], rng: Option<&mut Rng>, ch: &mut Prover| {
        Tree::commit(encode_cols(c, 16 * n, shift()), rng, Some(ch))
    };
    // 1. Trace
    let main = interpolate(trace, F::ONE);
    let main_tree = commit(&main, rng.as_deref_mut(), ch);
    ch.grind(GRIND[0]);
    let lk = Lookup::new(air, ch.challenge(), ch.challenge()).ok_or("challenges not good")?;
    // 2. Lookups
    let (mut sums, mut counts, mut dens, mut pole) = (vec![], vec![], vec![], false);
    for r in (0..n).step_by(16) {
        let vals = key.terms.eval(&Row {
            main: &lanes(trace, r, true),
            next: &lanes(trace, r + 1, true),
            public: &lanes(&air.pubs, r, true),
            sel: &[],
            inst,
        });
        for (sum, rest) in lk.split::<V, EV>(air, &vals) {
            sums.push((sum, rest.len()));
            for (m, e) in rest {
                pole |= (0..16).any(|l| m.0[l] != F::ZERO && e.lane(l) == E::ZERO);
                counts.push(m);
                dens.push(EV::from(|l| if m.0[l] == F::ZERO { E::ONE } else { e.lane(l) }))
            }
        }
    }
    ensure(!pole, "pole")?;
    invert_all(&mut dens, |x| EV::from(|l| x.lane(l).inv()));
    let mut phi = vec![vec![]; k];
    let mut it = counts.iter().zip(&dens);
    for (i, (sum, len)) in sums.into_iter().enumerate() {
        let v = it.by_ref().take(len).fold(sum, |a, (&m, &e)| a + e.times(m));
        phi[i % k].extend((0..16).map(|l| v.lane(l)))
    }
    let mut theta = E::ZERO;
    let psi: Vec<E> = (0..n)
        .map(|r| {
            let a = theta;
            theta = phi.iter().fold(theta, |s, c| s + c[r]);
            a
        })
        .collect();
    let look = interpolate(&phi.iter().chain([&psi]).flat_map(|c| split_coords(c)).collect::<Vec<_>>(), F::ONE);
    let look_tree = commit(&look, rng.as_deref_mut(), ch);
    ch.send_ext(&[theta]);
    let alpha = ch.challenge();
    ensure(alpha.generates(), "challenges not good")?;
    // 3. Quotient, on the d cosets of the rows that lanes 0, 16/d, ... of the code hold
    let (per, root) = (16 / d, F::root(air.logn + 4));
    let cosets: Vec<F> = (0..d).map(|j| shift() * pow(root, (j * per) as u64)).collect();
    let omega: Vec<F> = cosets.iter().map(|&s| pow(s, n as u64)).collect();
    let zinv = V::from(|l| (omega[l / per] - F::ONE).inv());
    let alphas: Vec<EV> = powers(alpha, air.constraints.len() + k + 3).iter().map(|a| a.wide()).collect();
    let start = |e: usize| V::from(|l| pow(cosets[l / per] * pow(g, (l % per) as u64), e as u64));
    let exps: Vec<usize> = [1, n, n / 2].iter().chain(&air.monomials).copied().collect();
    let mut pw: Vec<(V, F)> = exps.iter().map(|&e| (start(e), pow(g, (e * per) as u64))).collect();
    let mut inverses: Vec<V> = powers(pw[0].1, n / per)
        .iter()
        .map(|&s| {
            let x = pw[0].0.scale(s);
            (x - V::one()) * (x - V::lift(g.inv()))
        })
        .collect();
    invert_all(&mut inverses, |x| V::from(|l| x.0[l].inv()));
    let mut chunks = vec![vec![F::ZERO; n]; d * D];
    let (mut regs, mut vals) = (vec![], vec![]);
    for r in (0..n).step_by(per) {
        let pick = |c: &Code, r: usize| {
            (0..c.w).map(|j| V::from(|l| c.data[(r + l % per) % n * c.w + j].0[l / per * per])).collect::<Vec<V>>()
        };
        let sel = air.selectors(pw[0].0, |_| inverses[r / per], |e| pw[exps.iter().position(|&x| x == e).unwrap()].0);
        key.all.run(
            &Row {
                main: &pick(&main_tree.code, r),
                next: &pick(&main_tree.code, r + 1),
                public: &pick(&key.tree.code, r),
                sel: &sel,
                inst,
            },
            &mut regs,
            &mut vals,
        );
        let q = gamma::<V, EV>(
            air,
            &lk,
            &alphas,
            &vals,
            &sel,
            &join(&pick(&look_tree.code, r)),
            join(&pick(&look_tree.code, r + 1))[k],
            theta,
        )
        .times(zinv);
        for l in 0..16 {
            for i in 0..D {
                chunks[l / per * D + i][r + l % per] = q.0[i].0[l]
            }
        }
        for (x, s) in &mut pw {
            *x = x.scale(*s)
        }
    }
    let quotient: Vec<Vec<F>> = chunks.chunks(D).zip(&cosets).flat_map(|(c, &s)| interpolate(c, s)).collect();
    let quot_tree = commit(&quotient, rng, ch);
    let z = ch.challenge();
    // 4. Openings
    let (pz, pgz) = (powers(z, n), powers(z.scale(g), n));
    let opened = [
        (&key.pubs, z, &pz),
        (&main, z, &pz),
        (&main, z.scale(g), &pgz),
        (&look, z, &pz),
        (&look, z.scale(g), &pgz),
        (&quotient, z, &pz),
    ];
    for (m, _, p) in opened {
        ch.send_ext(&weigh(m, p))
    }
    ch.grind(GRIND[1]);
    let gamma = ch.challenge();
    blind_spot(air.logn, air.width, z, gamma).ok_or("challenges not good")?;
    // 5. Low-degree test. A leaf holds the parts P_l(y) of P(X) = sum of X^l P_l(X^16), which fix P on the 16 roots of
    //    y.
    let (mut batch, mut weight) = (vec![E::ZERO; n], E::ONE);
    for (m, x, _) in opened {
        let w: Vec<E> = m
            .iter()
            .map(|_| {
                let a = weight;
                weight = weight * gamma;
                a
            })
            .collect();
        let mut carry = E::ZERO;
        for (j, c) in combine(m, &w).into_iter().enumerate().skip(1).rev() {
            carry = carry * x + c;
            batch[j - 1] = batch[j - 1] + carry
        }
    }
    let (mut p, mut size, mut s, mut layers) = (batch.clone(), 16 * n, shift(), vec![]);
    for a in FOLDS {
        size /= a;
        s = pow(s, a as u64);
        layers.push(Tree::commit(
            encode(a * D, p.len() / a, |c, j| p[j * a + c / D].0[c % D], size, s),
            None,
            Some(ch),
        ));
        ch.grind(GRIND[2]);
        let b = powers(ch.challenge(), a);
        p = p.chunks(a).map(|c| dot(c, &b)).collect()
    }
    ch.send_ext(&p);
    ch.grind(GRIND[3]);
    let q = ch.queries(QUERIES, 16 * n);
    for t in [&key.tree, &main_tree, &look_tree, &quot_tree].into_iter().chain(&layers) {
        t.open(&reduce(&q, t.code.n), ch)
    }
    Ok(Run {
        main,
        look,
        quotient,
        batch,
        offset: lk.offset[0],
        alpha,
        z,
        gamma,
        omega,
        queries: q.iter().map(|&x| shift() * pow(root, x as u64)).collect(),
    })
}
pub fn reduce(q: &[usize], n: usize) -> Vec<usize> {
    let mut v: Vec<usize> = q.iter().map(|x| x % n).collect();
    v.sort();
    v.dedup();
    v
}

pub fn verify(key: &Key, inst: &[F], ch: &mut Verifier) -> Check<()> {
    let air = &key.air;
    let (n, d, k, g) = (1usize << air.logn, air.d, air.groups.len(), F::root(air.logn));
    let main = Commitment::receive(air.keyed, air.width, 16 * n, ch)?;
    ch.grind(GRIND[0])?;
    let lk = Lookup::new(air, ch.challenge(), ch.challenge()).ok_or("challenges not good")?;
    let look = Commitment::receive(air.keyed, D * (k + 1), 16 * n, ch)?;
    let theta = ch.recv_ext(1)?[0];
    ensure(theta == E::ZERO, "lookup total")?;
    let alpha = ch.challenge();
    let quot = Commitment::receive(air.keyed, D * d, 16 * n, ch)?;
    let z = ch.challenge();
    let pubs = Commitment { key: None, root: key.tree.root(), w: air.pubs.len(), n: 16 * n };
    let opened = [
        (0, pubs.w, z),
        (1, main.w, z),
        (1, main.w, z.scale(g)),
        (2, look.w, z),
        (2, look.w, z.scale(g)),
        (3, quot.w, z),
    ];
    let v: Vec<Vec<E>> = opened.iter().map(|o| ch.recv_ext(o.1)).collect::<Check<_>>()?;
    ensure(z.generates(), "z lies in F")?;
    let sel = air.selectors(z, |x| x.inv(), |e| pow(z, e as u64));
    let vals = key.all.eval(&Row { main: &v[1], next: &v[2], public: &v[0], sel: &sel, inst });
    let units: Vec<E> = (0..D).map(E::unit).collect();
    let joined = |v: &[E]| v.chunks(D).map(|c| dot(c, &units)).collect::<Vec<E>>();
    let root = F::root(air.logn + 4);
    let omega: Vec<F> = (0..d).map(|j| pow(shift() * pow(root, (j * 16 / d) as u64), n as u64)).collect();
    let zn = pow(z, n as u64);
    let q = joined(&v[5]).iter().enumerate().fold(E::ZERO, |s, (j, &c)| {
        s + (0..d).filter(|&i| i != j).fold(c, |a, i| a * (zn - E::lift(omega[i])).scale((omega[j] - omega[i]).inv()))
    });
    let alphas = powers(alpha, air.constraints.len() + k + 3);
    ensure(
        gamma::<E, E>(air, &lk, &alphas, &vals, &sel, &joined(&v[3]), joined(&v[4])[k], theta) == (zn - E::ONE) * q,
        "constraints at z",
    )?;
    ch.grind(GRIND[1])?;
    let gamma = ch.challenge();
    let (mut size, mut len, mut layers) = (16 * n, n, vec![]);
    for a in FOLDS {
        size /= a;
        len /= a;
        let c = Commitment::receive(false, a * D, size, ch)?;
        ch.grind(GRIND[2])?;
        layers.push((c, powers(ch.challenge(), a)))
    }
    let last = ch.recv_ext(len)?;
    ch.grind(GRIND[3])?;
    let q = ch.queries(QUERIES, 16 * n);
    let rows: Vec<_> = [&pubs, &main, &look, &quot].iter().map(|c| c.open(&q, ch)).collect::<Check<_>>()?;
    let folds: Vec<_> = layers
        .iter()
        .map(|(c, _)| {
            let at = reduce(&q, c.n);
            Ok((c.open(&at, ch)?, at))
        })
        .collect::<Check<_>>()?;
    let w = powers(gamma, opened.iter().map(|o| o.1).sum());
    let mut at = 0;
    let parts: Vec<(&[E], E)> = v
        .iter()
        .map(|v| {
            let w = &w[at..at + v.len()];
            at += v.len();
            (w, dot(w, v))
        })
        .collect();
    for (i, &pos) in q.iter().enumerate() {
        let mut x = shift() * pow(root, pos as u64);
        let inv = [(z - E::lift(x)).inv(), (z.scale(g) - E::lift(x)).inv()];
        let mut value = opened.iter().zip(&parts).fold(E::ZERO, |s, (o, (w, y))| {
            s + rows[o.0][i].iter().zip(*w).fold(*y, |a, (&f, w)| a - w.scale(f)) * inv[(o.2 != z) as usize]
        });
        for ((c, b), (leaves, at)) in layers.iter().zip(&folds) {
            let leaf = words(&leaves[at.binary_search(&(pos % c.n)).unwrap()]);
            ensure(horner::<E, E>(&leaf, E::lift(x)) == value, "fold")?;
            value = dot(&leaf, b);
            x = pow(x, b.len() as u64)
        }
        ensure(horner::<E, E>(&last, E::lift(x)) == value, "last polynomial")?
    }
    ch.finish()
}

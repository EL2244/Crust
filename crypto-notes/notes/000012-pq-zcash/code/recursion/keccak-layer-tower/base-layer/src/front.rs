//! The block front end (Section K, Lemma 12) over E = GF(2^192).
use crate::circuit::*;
use crate::low_rank::{LowRank, Theta};
use prover::block::*;
use prover::circuit::NS;
use prover::field::*;
use prover::verify::{cmul, dot};
use rayon::prelude::*;
use tower::field::{El, Gf};
use tower::relation::{Affine, Front, Linear, Round};
use tower::stream::Stream;

/// Arities of the inner digits (rows of a block) and of the outer digits (blocks), lowest first.
#[derive(Clone)]
pub struct Grid {
    pub inner: Vec<usize>,
    pub outer: Vec<usize>,
}

impl Grid {
    /// "14,14/11,11,11"
    pub fn parse(s: &str) -> Grid {
        let list = |x: &str| x.split(',').map(|a| a.parse().unwrap()).collect();
        let (i, o) = s.split_once('/').unwrap();
        Grid { inner: list(i), outer: list(o) }
    }
    fn cols(&self) -> usize {
        self.inner.iter().product()
    }
    fn rows(&self) -> usize {
        self.outer.iter().product()
    }
    fn arities(&self) -> impl Iterator<Item = usize> + '_ {
        self.inner.iter().chain(&self.outer).copied()
    }
}

/// The round to which a message belongs, with what a cheating prover in the tests wants to know.
pub enum Stage<'a> {
    Skip,
    /// the weights of the digit's values
    Digit(&'a [F]),
    /// the true right factor
    Tail(F),
}

/// The claim <A, w> = constant + sum coef * message, before the map Theta.
pub struct Reduced {
    pub coef: Vec<Vec<F>>,
    pub constant: F,
    pub claim: LowRank,
}

/// The block relation of one statement.
pub struct Instance<'a> {
    pub base: &'a BaseLayer,
    pub grid: Grid,
    pub public: Public,
    /// a digest of BaseLayer::encode and the registry's key
    pub circuit_digest: [u8; 32],
}

/// Lagrange basis of the points 0..n (as elements of the 64-bit subfield) at z
pub fn lagrange_int(n: usize, z: F) -> Vec<F> {
    let d: Vec<F> = (0..n).map(|i| z + F::k(i as u64)).collect();
    let mut pre = vec![F::ONE; n];
    for i in 1..n {
        pre[i] = pre[i - 1] * d[i - 1];
    }
    let mut suf = F::ONE;
    for i in (0..n).rev() {
        let den = (0..n).filter(|k| *k != i).fold(1, |s, k| kmul(s, (i ^ k) as u64));
        pre[i] = (pre[i] * suf).mulk(kinv(den));
        suf = suf * d[i];
    }
    pre
}

fn tensor(lo: &[F], hi: &[F]) -> Vec<F> {
    hi.iter().flat_map(|y| lo.iter().map(move |x| *x * *y)).collect()
}

/// the vanishing polynomial of the 64 points D
pub fn vanish(z: F) -> F {
    z + z.frob(2) + z.frob(4) + z.frob(6)
}

impl<'a> Instance<'a> {
    pub fn new(base: &'a BaseLayer, grid: Grid, public: Public, circuit_digest: [u8; 32]) -> Instance<'a> {
        let fits = (ROWS..=256).contains(&grid.cols()) && grid.rows() >= BLOCKS;
        assert!(fits && base.products.len() <= slots(grid.cols()).len() * grid.rows(), "the grid is too small");
        Instance { base, grid, public, circuit_digest }
    }

    /// the degree in rho of step 1
    pub fn first_degree(&self) -> usize {
        3 * self.grid.rows() + self.base.groups - 1
    }

    /// the first group of a public value
    pub fn first_public_group(&self) -> usize {
        self.base.groups - 1 - self.public.values.len()
    }

    pub fn powers(&self, rho: F) -> Vec<F> {
        let mut p = vec![F::ONE; self.first_degree() + 25];
        for i in 1..p.len() {
            p[i] = p[i - 1] * rho;
        }
        p
    }

    /// the weight of group g
    pub fn group_weights<'b>(&self, powers: &'b [F]) -> &'b [F] {
        &powers[3 * self.grid.rows()..]
    }

    /// (block, row) of the cell of every product
    fn cells(&self) -> impl Iterator<Item = (usize, usize, &Product)> {
        let s = slots(self.grid.cols());
        self.base.products.iter().enumerate().map(move |(q, p)| (q / s.len(), s[q % s.len()], p))
    }

    /// exponent steps of the digits' weights: 0 for an inner digit, 3 times the earlier outer arities for an outer one
    fn steps(&self) -> Vec<usize> {
        let mut below = 1;
        let outer = self.grid.outer.iter().map(|a| {
            below *= a;
            3 * below / a
        });
        self.grid.inner.iter().map(|_| 0).chain(outer).collect()
    }

    /// The honest messages. 'send' may alter a message, and returns its challenge. Returns the messages and challenges.
    pub fn messages(&self, w: &[u64], rho: F, send: &mut dyn FnMut(Stage, &mut Vec<F>) -> F) -> (Vec<Vec<F>>, Vec<F>) {
        let (b, st) = (self.base, self.base.stride());
        let (cols, rows) = (self.grid.cols(), self.grid.rows());
        let pw = self.powers(rho);
        let gw = self.group_weights(&pw);
        let (mut msgs, mut chals) = (vec![], vec![]);
        let mut post = |s: Stage, mut m: Vec<F>| {
            let z = send(s, &mut m);
            msgs.push(m);
            chals.push(z);
            z
        };

        // step 2: the left and right factors of eight blocks side by side, and the round over the 64 bit positions
        let mut ab = vec![0u64; BLOCKS.div_ceil(8) * 16 * RW];
        ab.par_chunks_mut(16 * RW).enumerate().for_each(|(g, o)| {
            let (mut x, mut y) = ([0; RW], [0; RW]);
            for q in 0..8 {
                trace(&mut w[(8 * g + q) * st..][..st].to_vec(), &mut x, &mut y);
                for j in 0..RW {
                    o[8 * j + q] = x[j];
                    o[8 * (RW + j) + q] = y[j];
                }
            }
        });
        let z = post(Stage::Skip, prover::prove::skip_msg(&ab, &pw));

        // the three tables at Z = z
        let at_z = LinMap::new(&lagrange(z));
        let omega: Vec<F> = (0..ROWS).map(|j| pw[j / 64].mulk(1 << (j % 64))).collect();
        let mut t = vec![[F::ZERO; 3]; rows * cols];
        t.par_chunks_mut(cols).take(BLOCKS).enumerate().for_each(|(i, c)| {
            for j in 0..ROWS {
                let o = i / 8 * 16 * RW + 8 * j + i % 8;
                let (x, y) = (ab[o], ab[o + 8 * RW]);
                c[j] = [at_z.word(0, x), at_z.word(0, y) * omega[j], at_z.word(0, x & y) * omega[j]];
            }
        });
        let word = |c: u32| w[(c as usize >> 8) * st + (c as usize & 255)];
        let eval = |f: Form| f.iter().fold(F::ZERO, |s, e| s + if e.0 == ONE { e.1 } else { e.1.mulk(word(e.0)) });
        let select: Vec<F> = b.sx.es.iter().map(|e| eval(e.1.lc())).collect();
        for (i, j, p) in self.cells() {
            let (x, y) = if p.slot == NS {
                let y = self.public.table.iter().zip(&select).fold(F::ZERO, |s, (t, e)| s + t.1[p.row] * *e);
                (eval(b.sx.ew[p.row].lc()), y)
            } else {
                (eval(b.factors(p).0), eval(b.factors(p).1))
            };
            t[i * cols + j][0] = x;
            t[i * cols + j][1] = y * gw_shift(&pw, rows, p.group, i);
        }
        t[0][2] += b.rhs().zip(gw).fold(F::ZERO, |s, (c, e)| s + eval(c) * *e);
        t[0][2] += dot(&self.public.values, &gw[self.first_public_group()..]);

        // step 3: one round for each digit
        let mut rest = cols;
        for (v, (a, step)) in self.grid.arities().zip(self.steps()).enumerate() {
            let inner = v < self.grid.inner.len();
            if inner {
                rest /= a;
            }
            // g[q a + s] = sum of weight * b'[q] * a'[s], then the sums of weight * c'[q]
            let g = t.par_chunks(a).enumerate().fold(
                || vec![Wide::zero(); a * a + a],
                |mut g, (h, c)| {
                    let e = pw[if inner { 3 * (h / rest) } else { step * a * h }];
                    for q in 0..a {
                        g[a * a + q].acc(c[q][2].wide(&e));
                        if !c[q][1].is_zero() {
                            let y = c[q][1] * e;
                            for s in 0..a {
                                g[q * a + s].acc(c[s][0].wide(&y));
                            }
                        }
                    }
                    g
                },
            );
            let g = g.reduce_with(|mut x, y| {
                x.iter_mut().zip(y).for_each(|(x, y)| x.acc(y));
                x
            });
            let g: Vec<F> = g.unwrap().iter().map(|x| x.red()).collect();
            let value = |i: usize| {
                let e = lagrange_int(a, F::k(i as u64));
                let inner: Vec<F> = g[..a * a].chunks(a).map(|x| dot(x, &e)).collect();
                dot(&e, &inner) + dot(&e, &g[a * a..])
            };
            let weights: Vec<F> = (0..a).map(|i| pw[step * i]).collect();
            let z = post(Stage::Digit(&weights), (1..2 * a - 1).into_par_iter().map(value).collect());
            let f = lagrange_int(a, z);
            let fold = |c: &[[F; 3]]| {
                std::array::from_fn(|k| {
                    let mut s = Wide::zero();
                    (0..a).for_each(|q| s.acc(c[q][k].wide(&f[q])));
                    s.red()
                })
            };
            t = t.par_chunks(a).map(fold).collect();
        }

        // step 4: the left factor in the clear
        post(Stage::Tail(t[0][1]), vec![t[0][0]]);
        (msgs, chals)
    }

    /// The verifier's side: the last claim from rho, the later challenges and the tail.
    pub fn reduce(&self, rho: F, chals: &[F], tail: F) -> Reduced {
        let b = self.base;
        let pw = self.powers(rho);
        let gw = self.group_weights(&pw);
        let (z, mu) = (chals[0], chals[chals.len() - 1]);

        // v as a form in the messages, and the Lagrange weights of rows and blocks
        let mut u = vanish(z);
        let mut coef = vec![vec![F::ZERO; 63]];
        for c in &mut coef[0] {
            *c = u;
            u = u * z;
        }
        let (mut row, mut alpha) = (vec![F::ONE], vec![F::ONE]);
        for (v, (a, step)) in self.grid.arities().zip(self.steps()).enumerate() {
            let f = lagrange_int(2 * a - 1, chals[1 + v]);
            coef.iter_mut().flatten().for_each(|c| *c = *c * f[0]);
            coef.push((1..2 * a - 1).map(|i| if i < a { f[i] + f[0] * pw[step * i] } else { f[i] }).collect());
            let f = lagrange_int(a, chals[1 + v]);
            if v < self.grid.inner.len() {
                row = tensor(&row, &f)
            } else {
                alpha = tensor(&alpha, &f)
            }
        }

        // the matrices' share, the same for all blocks
        let (at_z, mt) = (lagrange(z), mats());
        let mut sigma = vec![F::ZERO; 256 * 64];
        for j in 0..ROWS {
            let c = row[j] * pw[j / 64].mulk(1 << (j % 64));
            for (k, c) in [mu * row[j], tail * c, c].into_iter().enumerate() {
                for i in 0..64 {
                    let cols = &mt.col[k][mt.ptr[k][ix(j, i)] as usize..mt.ptr[k][ix(j, i) + 1] as usize];
                    if !cols.is_empty() {
                        let u = c * at_z[i];
                        cols.iter().for_each(|&q| sigma[(q as usize & 255) * 64 + (q as usize >> 8)] += u);
                    }
                }
            }
        }
        sigma.truncate(64 * WORDS);

        // the forms' share, one element for each word that they read
        let mut words = vec![F::ZERO; (WORDS - J_IO) * BLOCKS];
        let mut constant = mu * tail;
        let mut put = |f: Form, c: F| {
            for x in f {
                let u = cmul(&x.1, &c);
                if x.0 == ONE {
                    constant += u
                } else {
                    words[((x.0 as usize & 255) - J_IO) * BLOCKS + (x.0 as usize >> 8)] += u
                }
            }
        };
        let mut last = vec![];
        for (i, j, p) in self.cells() {
            let u = alpha[i] * row[j];
            let c = u * tail * gw_shift(&pw, self.grid.rows(), p.group, i);
            if p.slot == NS {
                put(b.sx.ew[p.row].lc(), u * mu);
                last.push(c);
            } else {
                put(b.factors(p).0, u * mu);
                put(b.factors(p).1, c);
            }
        }
        for (x, t) in b.sx.es.iter().zip(&self.public.table) {
            assert_eq!(x.0, t.0);
            put(x.1.lc(), dot(&last, &t.1));
        }
        let u = alpha[0] * row[0];
        b.rhs().zip(gw).for_each(|(c, g)| put(c, u * *g));
        constant += u * dot(&self.public.values, &gw[self.first_public_group()..]);
        alpha.truncate(BLOCKS);
        Reduced { coef, constant, claim: LowRank { alpha, sigma, words, theta: vec![] } }
    }
}

/// rho^(3 (N_c - block) + group)
fn gw_shift(pw: &[F], rows: usize, group: usize, block: usize) -> F {
    pw[3 * (rows - block) + group]
}

fn element(b: &[u8]) -> F {
    F(std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap())))
}

fn bytes(m: &[F]) -> Vec<u8> {
    m.iter().flat_map(|x| x.0).flat_map(u64::to_le_bytes).collect()
}

/// A challenge of steps 1 to 3: its top bit is set, and the rest is uniform or is the raw seed (at most 191 bits).
fn coin(s: &mut Stream) -> F {
    let mut b = [0u8; 24];
    match &s.raw {
        Some(seed) => b[..seed.len()].copy_from_slice(seed),
        None => b.copy_from_slice(s.bytes(24)),
    }
    b[23] |= 128;
    element(&b)
}

/// the challenge of step 4: an element of E and the map Theta
fn last_coin(s: &mut Stream, k: &Gf) -> (F, Vec<El>) {
    (element(s.bytes(24)), s.els(k, 192))
}

impl Front for Instance<'_> {
    type Wires = Vec<u64>;

    fn first(&self) -> (f64, f64) {
        let d = self.first_degree();
        ((d as f64).log2() - 191., ((d + 1) * 192) as f64)
    }

    fn first_raw_degree(&self) -> Option<usize> {
        Some(self.first_degree())
    }

    fn rounds(&self, k: &Gf) -> Vec<Round> {
        let round = |n: usize, d: usize| Round {
            bits: 192 * n,
            tail: false,
            err: (d as f64).log2() - 191.,
            family: ((d + 1) * 192) as f64,
            raw_degree: Some(d),
        };
        let mut r = vec![round(63, 126)];
        r.extend(self.grid.arities().map(|a| round(2 * a - 2, 2 * a - 2)));
        let err = (2f64.powi(-192) + 2f64.powi(-(k.s as i32))).log2();
        r.push(Round { bits: 192, tail: true, err, family: 384., raw_degree: None });
        r
    }

    fn elements(&self, k: &Gf) -> usize {
        BLOCKS * (64 * WORDS).div_ceil(k.s as usize)
    }

    fn packed(&self, k: &Gf, w: &Vec<u64>) -> Vec<El> {
        let (s, st) = (k.s as usize, self.base.stride());
        let per = (64 * WORDS).div_ceil(s);
        let mut out = vec![0; BLOCKS * per];
        out.par_chunks_mut(per).zip(w.par_chunks(st)).for_each(|(o, z)| {
            let word = |j: usize| if j < WORDS { z[j] as u128 } else { 0 };
            for (e, x) in o.iter_mut().enumerate() {
                let (j, sh) = (e * s / 64, (e * s % 64) as u32);
                let high = if sh > 0 { word(j + 2) << (128 - sh) } else { 0 };
                *x = ((word(j) | word(j + 1) << 64) >> sh | high) & k.mask;
            }
        });
        out
    }

    fn describe(&self) -> Vec<u8> {
        let mut o = self.circuit_digest.to_vec();
        o.extend([self.grid.inner.len() as u8, self.grid.outer.len() as u8]);
        o.extend(self.grid.arities().flat_map(|a| (a as u16).to_le_bytes()));
        o.extend(bytes(&self.public.values));
        self.public.table.iter().for_each(|t| o.extend(bytes(&t.1[..self.base.sx.ew.len()])));
        o
    }

    fn prove<'b>(&'b self, k: &Gf, w: &Vec<u64>, mut first: Stream, send: &mut dyn FnMut(Vec<u8>) -> Stream) -> Box<dyn Linear + 'b> {
        let rho = coin(&mut first);
        let mut theta = vec![];
        let (msgs, chals) = self.messages(w, rho, &mut |stage, m| {
            let mut s = send(bytes(m));
            match stage {
                Stage::Tail(_) => {
                    let z;
                    (z, theta) = last_coin(&mut s, k);
                    z
                }
                _ => coin(&mut s),
            }
        });
        let mut claim = self.reduce(rho, &chals, msgs[msgs.len() - 1][0]).claim;
        claim.theta = theta;
        Box::new(claim)
    }

    fn verify<'b>(&'b self, k: &Gf, mut first: Stream, msgs: &[Option<Vec<u8>>], mut chals: Vec<Stream>) -> Option<(Box<dyn Linear + 'b>, Affine)> {
        let (mu, theta) = last_coin(chals.last_mut()?, k);
        let mut z: Vec<F> = chals[..msgs.len() - 1].iter_mut().map(coin).collect();
        z.push(mu);
        let Reduced { coef, mut constant, mut claim } = self.reduce(coin(&mut first), &z, element(msgs.last()?.as_ref()?));
        let map = Theta::new(&theta);
        let mut hidden = vec![vec![]; msgs.len()];
        for (i, c) in coef.iter().enumerate() {
            match &msgs[i] {
                Some(m) => constant += dot(c, &m.chunks(24).map(element).collect::<Vec<_>>()),
                None => hidden[i] = c.iter().flat_map(|c| map.on_basis(*c)).collect(),
            }
        }
        claim.theta = theta;
        Some((Box::new(claim), Affine { konst: map.apply(&constant), hidden }))
    }
}

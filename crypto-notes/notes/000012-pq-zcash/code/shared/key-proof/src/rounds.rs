//! What prover and verifier share: the transcript, the challenges and the weights that they define.
use crate::field::*;
use crate::format::*;
use crate::hash::*;

/// A chain of keyed calls. n numbers the next call, and last is the latest answer.
#[derive(Clone)]
pub struct Transcript {
    pub kind: u64,
    pub n: usize,
    pub last: Block,
}

impl Transcript {
    pub fn new(kind: u64, n: usize, state: &Word) -> Transcript {
        Transcript { kind, n, last: pair(state, &[0; 4]) }
    }
    pub fn state(&self) -> Word {
        low(&self.last)
    }
    /// Absorbs all blocks but the last, which it returns.
    fn head(&mut self, m: &[u64]) -> Block {
        let full = (m.len() - 1) / 8;
        for b in m[..8 * full].chunks(8) {
            self.last = call(self.kind, self.n, 0, &self.state(), b.try_into().unwrap());
            self.n += 1;
        }
        std::array::from_fn(|i| m.get(8 * full + i).copied().unwrap_or(0))
    }
    pub fn absorb(&mut self, m: &[u64], nonce: u32) {
        let b = self.head(m);
        self.last = call(self.kind, self.n, nonce as usize, &self.state(), &b);
        self.n += 1;
    }
    /// Absorbs with the least nonce that gives the ground bits.
    pub fn grind(&mut self, m: &[u64], bits: u32) -> Option<u32> {
        let b = self.head(m);
        let (nonce, y) = grind(self.kind, self.n, &self.state(), &b, bits)?;
        (self.last, self.n) = (y, self.n + 1);
        Some(nonce)
    }
    /// For tests: absorbs with the least nonce that does not give them.
    pub fn skip(&mut self, m: &[u64], bits: u32) -> u32 {
        let b = self.head(m);
        let nonce = (0..).find(|&i| !ground(&call(self.kind, self.n, i, &self.state(), &b), bits)).unwrap();
        (self.last, self.n) = (call(self.kind, self.n, nonce, &self.state(), &b), self.n + 1);
        nonce as u32
    }
    pub fn coin(&self) -> E {
        E(self.last[4], self.last[5])
    }
    pub fn squeeze(&self, i: usize) -> Block {
        call(SQUEEZE, self.n - 1, i, &self.state(), &[0; 8])
    }
    pub fn coins(&self, n: usize) -> Vec<E> {
        let mut v: Vec<E> = (0..n.div_ceil(4)).flat_map(|i| elements(&self.squeeze(i))).collect();
        v.truncate(n);
        v
    }
    /// the points of the zero check; the seventh is fixed
    pub fn zero_check(&self) -> Vec<E> {
        let mut ta = self.coins(9);
        ta[6] = TAU6;
        ta
    }
    /// one column in each stratum
    pub fn positions(&self, s: &Shape) -> Vec<usize> {
        let y = self.squeeze(0);
        (0..s.t).map(|j| (j << s.d) + (y[j / 4] >> (16 * (j % 4))) as usize % (1 << s.d)).collect()
    }
}

pub fn elements(w: &[u64]) -> Vec<E> {
    w.chunks(2).map(|x| E(x[0], x[1])).collect()
}

pub fn limbs(e: &[E]) -> Vec<u64> {
    e.iter().flat_map(|x| [x.0, x.1]).collect()
}

/// the state after the message and the blinded key
pub fn head(fmt: &Format, f: &Word, u: &Word) -> Transcript {
    let mut t = Transcript::new(STEP, 0, &fmt.id);
    t.absorb(&pair(f, u), 0);
    t
}

/// z[i][e] = phi_e psi_e^i: the coefficients of the polynomial that multiplies row i
pub fn multipliers(s: &Shape, cap: &Transcript) -> Vec<Vec<E>> {
    let seeds = cap.coins(2 * s.r + 2);
    let mut z = vec![seeds.iter().step_by(2).copied().collect::<Vec<E>>()];
    for i in 0..s.w + 1 {
        let next = z[i].iter().zip(seeds.chunks(2)).map(|(a, s)| *a * s[1]).collect();
        z.push(next);
    }
    z
}

pub fn dot_k(a: &[E], k: &[u64]) -> E {
    let mut w = Wide::zero();
    for (x, y) in a.iter().zip(k) {
        w.mack(*x, *y);
    }
    w.red()
}

/// the two calls that hash a column of eight symbols
pub fn column_digest(f: &Word, x: usize, col: &[u64; 16]) -> Word {
    let y = call(COLUMN, 0, x, f, col[..8].try_into().unwrap());
    low(&call(COLUMN, 1, x, &low(&y), col[8..].try_into().unwrap()))
}

/// the running value after a plain round with the message (m0, m1) and the coin r
pub fn plain(s: E, m: &[E], r: E) -> E {
    m[0] + r * (s + m[1]) + r.sq() * m[1]
}

/// the message of a plain round on the tables a and b
pub fn plain_message(a: &[E], b: &[E]) -> [E; 2] {
    let (mut m0, mut m1) = (Wide::zero(), Wide::zero());
    for (a, b) in a.chunks_exact(2).zip(b.chunks_exact(2)) {
        m0.mac(a[0], b[0]);
        m1.mac(a[0] + a[1], b[0] + b[1]);
    }
    [m0.red(), m1.red()]
}

fn product(r: &[E]) -> E {
    r.iter().fold(E::ONE, |p, x| p * *x)
}

/// the weights of the pads of plain rounds
fn plain_pads(r: &[E]) -> Vec<E> {
    r.iter().fold(vec![], |l, &x| l.into_iter().map(|y| x * y).chain([E::ONE, x + x.sq()]).collect())
}

/// The challenges, by phase: zero check on rows, bits of a word, the product, bits of a symbol, switch to symbols, data rows.
#[derive(Clone, Default)]
pub struct Coins {
    pub ta: Vec<E>,
    pub rho: Vec<E>,
    pub s: Vec<E>,
    pub ab: [E; 2],
    pub th: E,
    pub r: Vec<E>,
    pub sg: Vec<E>,
    pub u: Vec<E>,
    pub be: E,
}

impl Coins {
    /// kernel[k][l]: the weight of bit l of a word that enters under kind k
    pub fn kernels(&self, fmt: &Format) -> Vec<[E; 64]> {
        let (es, t2) = (eq(&self.s), self.th.sq());
        let g: [[E; 64]; 3] = [
            std::array::from_fn(|l| (self.th * es[l]).mulk(1 << l)),
            std::array::from_fn(|l| t2 * es[l]),
            std::array::from_fn(|l| es[63].mulk(1 << l)),
        ];
        let kernel = |k: &Vec<crate::program::Piece>| {
            let mut v = [E::ZERO; 64];
            for q in k {
                for (l, v) in v.iter_mut().enumerate() {
                    let (p, o) = ((l + q.r as usize) % 64, (l + q.r as usize + 63) % 64);
                    if q.m0 >> p & 1 == 1 {
                        for a in 0..3 {
                            if q.f >> a & q.m1 >> p & 1 == 1 {
                                *v += g[a][p];
                            }
                        }
                        if q.f >> 3 & q.m2 >> o & 1 == 1 {
                            *v += g[2][o];
                        }
                    }
                }
            }
            v
        };
        fmt.program.kinds.iter().map(kernel).collect()
    }

    /// (word, kind, weight of its row) for every term of the program
    pub fn terms(&self, fmt: &Format) -> Vec<(usize, usize, E)> {
        let e = eq(&self.rho);
        fmt.program.rows.iter().zip(&e).flat_map(|(r, &e)| r.iter().map(move |t| (t.0, t.1, e))).collect()
    }

    /// The weight of each witness word once the six bit rounds are over.
    pub fn word_weights(&self, fmt: &Format, kernels: &[[E; 64]], terms: &[(usize, usize, E)]) -> Vec<E> {
        let e = eq(&self.r[..6]);
        let kappa: Vec<E> = kernels.iter().map(|k| dot(k, &e)).collect();
        let mut v = vec![Wide::zero(); fmt.program.nw];
        for &(i, k, e) in terms.iter().filter(|t| t.0 < fmt.program.nw) {
            v[i].mac(e, kappa[k]);
        }
        v.into_iter().map(Wide::red).collect()
    }

    /// mu[j]: the weight of symbol j
    pub fn mu(&self, words: &[E]) -> Vec<E> {
        words.chunks(2).map(|w| w[0] + self.r[6] * (w[0] + w[1])).collect()
    }

    /// The bits of a symbol at the point r are sum_k c[k] x^(2^-k).
    pub fn switch_start(&self) -> [E; 128] {
        let t = &tables().tower_root;
        let y: [E; 7] = std::array::from_fn(|i| E::ONE + self.r[(i + 3) % 7]);
        std::array::from_fn(|k| (0..7).fold(E::ONE, |c, i| c * (E::ONE + t[i][k] * y[i])))
    }

    /// z[k]: after the switch rounds, symbol j has the weight sum_k z[k] mu_j^(2^k)
    pub fn switch_end(&self) -> [E; 128] {
        let mut z = self.switch_start();
        // z[k] = c[k]^(2^k) times a factor that the coins alone define
        let mut factor = vec![E::ONE];
        for (b, &y) in self.sg.iter().enumerate() {
            for i in 0..1 << b {
                factor.push(y * factor[i].frob(1 << b));
            }
        }
        for k in 0..128 {
            z[k] = z[k].frob(k) * factor[k];
        }
        z
    }

    /// y[n]: the weight of pad n before the rounds on data rows. Pad n is symbol ns - 1 - n.
    pub fn pads(&self, s: &Shape) -> Vec<E> {
        let (ps, pr) = (product(&self.s), product(&self.r));
        let mut y = vec![E::ZERO; s.first_pad()];
        y.extend(self.ta.iter().zip(&self.rho).flat_map(|(&t, &r)| [t + r, t + r.sq()]).map(|x| pr * (ps * x)));
        y.extend(plain_pads(&self.s).into_iter().map(|x| pr * x));
        y.extend(plain_pads(&self.r));
        y.extend([pr * (self.ab[1] + self.th), pr * (self.ab[0] + self.th.sq()), pr]);
        y.extend([E::ONE; 7]);
        y.extend(&self.sg);
        y
    }

    /// the weights of the witness symbols
    pub fn symbol_weights(&self, mu: &[E]) -> Vec<E> {
        let map = linearized(&self.switch_end());
        mu.iter().map(|&x| map.at(x)).collect()
    }

    /// the weights of all symbols of the data rows
    pub fn data_weights(&self, s: &Shape, symbols: &[E], y: &[E]) -> Vec<E> {
        let pad = |j: usize| y.get(s.ns() - 1 - j).copied().unwrap_or_default();
        (0..s.w * s.m).map(|j| symbols.get(j).copied().unwrap_or_default() + pad(j)).collect()
    }

    /// column x of a table with w rows of m entries, at the point u
    pub fn over_rows(&self, s: &Shape, a: &[E]) -> Vec<E> {
        let e = eq(&self.u);
        (0..s.m).map(|x| (0..s.w).fold(E::ZERO, |v, i| v + e[i] * a.get(i * s.m + x).copied().unwrap_or_default())).collect()
    }

    /// the weights of the row of pads
    pub fn pad_row(&self, s: &Shape, y: &[E]) -> Vec<E> {
        let (p, w) = (product(&self.u), [vec![E::ZERO], plain_pads(&self.u)].concat());
        (0..s.m).rev().map(|n| p * y[n] + w.get(n).copied().unwrap_or_default()).collect()
    }

    /// the coefficients of the rows in the last combination
    pub fn combination(&self, s: &Shape) -> Vec<E> {
        eq(&self.u)[..s.w].iter().map(|&e| self.be * e).chain([self.be.sq(), E::ONE]).collect()
    }
}

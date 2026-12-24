#![allow(dead_code)]
use deal::{class::*, large::*, lead::*, link::Link, server::*, verify::*, wallet::*};

/// k fresh sessions of a class.
pub struct Batch {
    pub c: Class,
    pub sessions: Vec<Session>,
    pub keys: Vec<SignedKey>,
}
pub fn wallet(s: usize) -> Wallet {
    Wallet::new([s as u8; 32])
}
pub fn rand_f(seed: u64) -> F {
    read_f(blake3::hash(&seed.to_le_bytes()).as_bytes())
}
pub fn rand_fs(seed: u64, n: usize) -> Vec<F> {
    (0..n as u64).map(|i| rand_f(seed << 20 | i)).collect()
}
impl Batch {
    pub fn new(c: Class) -> Batch {
        let (sessions, keys) = (0..c.k).map(|i| Server::new().open(&c, i)).unzip();
        Batch { c, sessions, keys }
    }
    pub fn dealt(&self, s: usize) -> Dealt {
        let (x, w) = demo_instance(self.c.m, s as u64);
        wallet(s).deal_unchecked(&self.c, &self.keys, &x, &w).unwrap()
    }
    /// honest deals for the slots 1 to B - 1
    pub fn deals(&self) -> Vec<Deal> {
        (1..self.c.slots())
            .map(|s| {
                let (x, w) = demo_instance(self.c.m, s as u64);
                wallet(s).deal(&self.c, &self.keys, &x, &w).unwrap()
            })
            .collect()
    }
    pub fn prove(&mut self, deals: &[Deal], cheat: &Cheat) -> Option<(Vec<Vec<u8>>, Vec<u8>)> {
        let (c, keys) = (&self.c, &self.keys);
        let mut l: Vec<Box<dyn Link>> = self.sessions.iter_mut().map(|s| Box::new(s) as Box<dyn Link>).collect();
        prove(
            c,
            &keys.iter().map(|k| &k.pk[..]).collect::<Vec<_>>(),
            deals,
            &mut l,
            &mut |s, tau| {
                let (x, w) = demo_instance(c.m, s as u64);
                wallet(s).answer(c, keys, &x, &w, tau)
            },
            cheat,
        )
    }
    /// the slots that V does not accept, or None if it rejects
    pub fn dropped(&mut self, deals: &[Deal], cheat: &Cheat) -> Option<Vec<usize>> {
        let (xs, p) = self.prove(deals, cheat).unwrap();
        verify(&self.c, &xs, &p).map(|s| (1..s.len()).filter(|&i| !s[i]).collect())
    }
    pub fn h1(&self, i: usize, deals: &[Deal]) -> Vec<u8> {
        let mut v = vec![1];
        for k in &self.keys {
            v.extend(&k.pk);
        }
        for d in deals {
            v.extend(&d.x);
            v.extend(&d.cts[i]);
        }
        v
    }
}
pub fn msg(step: u8, f: &[F]) -> Vec<u8> {
    [&[step], bytes(f)].concat()
}
/// Sends one message to each session, and adds the answers piece by piece.
pub fn ask(ss: &mut [Session], m: impl Fn(usize) -> Vec<u8>, deals: &[Deal]) -> Option<Vec<Vec<u8>>> {
    let mut sum: Vec<Vec<u8>> = vec![];
    for (i, s) in ss.iter_mut().enumerate() {
        let (d, mut n): (Vec<&[u8]>, _) =
            (if i == 0 { deals.iter().map(|d| &d.delta[..]).collect() } else { vec![] }, 0);
        s.send(&m(i), &d, &mut |p| {
            if i == 0 {
                sum.push(p.to_vec())
            } else {
                deal::small::xor_into(&mut sum[n], p)
            }
            n += 1
        })
        .then_some(())?;
    }
    Some(sum)
}
/// The fold of slot s in an answer to H4
pub fn fold_of(c: &Class, answer: &[Vec<u8>], s: usize) -> Vec<F> {
    let p = &answer[33 * (s % (1 << c.kappa())) + 1 + (s >> c.kappa())];
    let mut z = vec![Z3; WIRES / 8];
    bytes_mut(&mut z).copy_from_slice(p);
    elements(&z)
}
/// 24 rows of bytes as elements of F
pub fn columns(e: &[u8], n: usize) -> Vec<F> {
    (0..n).map(|d| read_f(&(0..24).map(|t| e[t * n + d]).collect::<Vec<_>>())).collect()
}
pub fn bit(table: &[u8], plane: usize, v: usize) -> bool {
    table[plane / 8 * WIRES + v] >> (plane % 8) & 1 == 1
}
/// Solves the sum over i of a_i col[i] = rhs over F2, where each column is a list of elements of F. new fails unless
/// the columns are independent.
pub struct Solver(Vec<(usize, Vec<u64>, Vec<u64>)>, usize);
impl Solver {
    fn flat(v: &[F]) -> Vec<u64> {
        v.iter().flat_map(|e| e.0).collect()
    }
    fn reduce(&self, v: &mut [u64], t: &mut [u64]) {
        for (p, b, s) in &self.0 {
            if v[p / 64] >> (p % 64) & 1 == 1 {
                for (x, y) in v.iter_mut().zip(b).chain(t.iter_mut().zip(s)) {
                    *x ^= y;
                }
            }
        }
    }
    pub fn new(cols: &[Vec<F>]) -> Option<Solver> {
        let mut s = Solver(vec![], cols.len());
        for (i, c) in cols.iter().enumerate() {
            let (mut v, mut t) = (Solver::flat(c), vec![0; cols.len().div_ceil(64)]);
            t[i / 64] = 1 << (i % 64);
            s.reduce(&mut v, &mut t);
            let w = v.iter().position(|x| *x != 0)?;
            s.0.push((64 * w + v[w].trailing_zeros() as usize, v, t));
        }
        Some(s)
    }
    pub fn solve(&self, rhs: &[F]) -> Option<Vec<bool>> {
        let (mut v, mut t) = (Solver::flat(rhs), vec![0; self.1.div_ceil(64)]);
        self.reduce(&mut v, &mut t);
        v.iter().all(|x| *x == 0).then(|| (0..self.1).map(|i| t[i / 64] >> (i % 64) & 1 == 1).collect())
    }
}

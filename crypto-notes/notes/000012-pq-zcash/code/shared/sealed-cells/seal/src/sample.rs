//! Sample wallet proofs, and a search for shapes.
use crate::{format::*, layout::Layout, seal::*};
use base::{Dg, Rng};
use flat::{
    ap::{Ap, Signer},
    sample::quorum,
    Form,
};
use prover::circuit::{Cx, Dv, Kdf};
use rayon::prelude::*;
use std::{any::Any, sync::Arc};
use step::{Cheat, Coins, Entry, Params, Registry, System};
use values::value;

pub const P_UNPINNED: &str = "8,25,1,1,8,1,200,5,12,35,19,3,11,28,19@70";
pub const P_PINNED: &str = "8,25,1,1,8,1,200,5,12,35,19,3,11,17,18/38,325,3@70";
/// (fact, proof)
pub type Proof = (Dg, Vec<u64>);
pub struct World {
    pub reg: Registry,
    make: Box<dyn Fn(&Registry, u64, bool) -> Proof + Sync>,
    suite: values::Suite,
    /// id and rank in lane 1
    second: (usize, u64),
}
/// With forge, the prover is forced on a witness whose messages differ from the signed ones.
fn authority<S: Signer>(r: &Registry, f: &Form, s: &S, i: u64, forge: bool) -> Proof
where
    S::Witness: 'static,
{
    let (p, g) = quorum(f, s, i, 1, 1, 1);
    let mut w = p.assemble(f, s, &g).unwrap();
    if forge {
        w.m[0][0] ^= 1;
    }
    let a =
        r.step_with(9, 0, &[], vec![], &w, &Coins::default(), &Cheat { force: forge, ..Default::default() }).unwrap();
    (a.root, a.proof)
}
impl World {
    /// P beside the flat proof over the hash-based signature, by the name of its shape, such as A4m-unpinned.
    pub fn flat(name: &str, p: &str) -> World {
        let f = Form::flat(name[1..].split(|c: char| !c.is_ascii_digit()).next().unwrap().parse().unwrap());
        let make = move |r: &Registry, i, forge| authority(r, &f, &Ap, i, forge);
        World {
            reg: flat::object::pair(flat::object::shape(name), p, f, Arc::new(Ap)),
            make: Box::new(make),
            suite: f.suite,
            second: (9, 0),
        }
    }
    /// The standard-parts design: P and A with r checks of ML-DSA-87.
    pub fn standard(r: usize) -> World {
        let (f, (a, s)) = (Form::standard(r), mldsa::entry(9, mldsa::Ring::Product, r, mldsa::SHAPES[r - 1]));
        let vp = value::Params { suite: f.suite, d: 15, trapdoor: None };
        let app = move |c: &mut Cx, _: &[Dv], w: Option<&dyn Any>| {
            value::relation(c, &vp, w.map_or(&Default::default(), |w| w.downcast_ref().unwrap())).digest
        };
        let mut p = Entry::new(8, "P", P_UNPINNED, (0, 0), &[], 1, 0, app);
        (p.ib, p.padded, p.trapdoor) = (None, false, false);
        let make = move |r: &Registry, i, forge| authority(r, &f, &*s, i, forge);
        World {
            reg: Registry::new(
                Params { kdf: Kdf::Tagged(1), cyclic: false, system: System::Real, pers: "SCseal" },
                vec![p, a],
            ),
            make: Box::new(make),
            suite: f.suite,
            second: (9, 0),
        }
    }
    /// The sealed-cell design: P and Au for one signer.
    pub fn sealed() -> World {
        use authority::{chain::Prover, sample::*};
        let w = authority::Wallet::new(15, values::signature::Scheme::Ap);
        let (vp, p) = (w.value, w.auth);
        let make = move |r: &Registry, i, forge: bool| {
            let g = &mut Rng::new(i);
            let a = Account::new(&p, g, 1, 1);
            let cells = values::sample::cells(&vp, g, &[[a.pol(), a.pol()]], 7);
            let s = subject(g, &cells);
            let mut o = Prover::new(r, p)
                .prove(&s, &[masked(&p, &s, &cells, &[0], 0, &[(&a, &[0])])], &Coins::default())
                .unwrap();
            if forge {
                *o.acc.last_mut().unwrap() ^= 1;
            }
            (o.root, [o.acc, o.proof].concat())
        };
        World {
            reg: w.registry(System::Real),
            make: Box::new(make),
            suite: vp.suite,
            second: (authority::AU, authority::RELEASE),
        }
    }
    /// r1 to r4, Au, or the name of a flat shape
    pub fn named(name: &str) -> World {
        if name == "Au" {
            return World::sealed();
        }
        match name.strip_prefix('r') {
            Some(r) => World::standard(r.parse().unwrap()),
            None => World::flat(name, if name.ends_with("unpinned") { P_UNPINNED } else { P_PINNED }),
        }
    }
    pub fn lanes(&self) -> [Lane; 2] {
        [(8, 0), self.second].map(|(id, rank)| Lane::new(&self.reg, id, rank))
    }
    fn value(&self, i: u64, forge: bool) -> Proof {
        let (vp, r) = (value::Params { suite: self.suite, d: 15, trapdoor: None }, &mut Rng::new(i));
        let pol = [r.dg(), r.dg()];
        let mut w = values::sample::cells(&vp, r, &[pol], 7).remove(0);
        if forge {
            w.output[0].v += 1;
            w.seal_fact(self.suite);
        }
        let a = self
            .reg
            .step_with(8, 0, &[], vec![], &w, &Coins::default(), &Cheat { force: forge, ..Default::default() })
            .unwrap();
        (a.root, a.proof)
    }
    /// A proof forced from a false witness: a cell that creates value, or an approval of a message that nobody signed.
    pub fn forged(&self, lane: usize) -> Proof {
        if lane == 0 {
            self.value(99, true)
        } else {
            (self.make)(&self.reg, 99, true)
        }
    }
    /// n payments of one cell. The directory named by the variable PROOFS keeps them between runs.
    pub fn payments(&self, n: usize) -> [Vec<Proof>; 2] {
        [0, 1].map(|l| {
            (0..n as u64)
                .into_par_iter()
                .map(|i| {
                    let file = std::env::var("PROOFS").ok().map(|d| format!("{d}/{:016x}-{l}-{i}", self.reg.reg[0]));
                    if let Some(w) = file.as_ref().and_then(|f| std::fs::read(f).ok()).map(|b| base::words(&b)) {
                        return (w[..4].try_into().unwrap(), w[4..].to_vec());
                    }
                    let p = if l == 0 { self.value(i, false) } else { (self.make)(&self.reg, i, false) };
                    if let Some(f) = file {
                        std::fs::write(f, base::bytes(&[&p.0[..], &p.1].concat())).unwrap();
                    }
                    p
                })
                .collect()
        })
    }
}

/// The shape with the least log(bytes) + weight * log(time), by a rough model of the sealer's time in microseconds.
pub fn search(g: usize, a: [usize; 2], x: u32, unique: bool, lay: &Layout, weight: f64) -> Format {
    let top = lay.ln() + 5;
    let (other_bytes, other_time) = (42e3, 300e3 + 900. * lay.blocks() as f64);
    let time = |l: usize, v: &Level| {
        0.018 * v.grinding(x)
            + if l == 0 {
                0.55 * v.len() as f64
            } else {
                (0.05 + 0.016 * (1 << v.rounds) as f64) * v.len() as f64
                    + 2e-4 * (v.queries as u64 * v.dim << v.rounds) as f64
            }
    };
    // for each last size and each level: (step, bytes, time) of all choices
    let choices = |l: usize, fold: usize, log: usize, last: usize| -> Vec<(Step, f64, f64)> {
        let tail = ((lay.blocks() as u64) << 8).div_ceil(1 << (top - last));
        let lengths: Vec<usize> = if l == 0 { (2..64).map(|i| 4 * i).collect() } else { (1..10).collect() };
        lengths
            .par_iter()
            .flat_map_iter(|length| {
                (5..=if unique { 30 } else { 24 } - x).filter_map(move |grind_f| {
                    level(
                        l,
                        &Step { fold, length: *length, grind_q: 20, grind_f },
                        log,
                        tail << (log - last),
                        x,
                        unique,
                    )
                    .map(|v| (*length, v))
                })
            })
            .flat_map_iter(|(length, v)| (12..28).map(move |q| (length, v.ground(q, x))))
            .filter(|(_, v)| v.queries <= if l == 0 { 1280 } else { 255 })
            .map(|(length, v)| {
                (Step { fold, length, grind_q: v.grind_q, grind_f: v.grind_f }, v.bytes(l, x), time(l, &v))
            })
            .collect()
    };
    let mut best = (f64::MAX, vec![]);
    for last in 4..=9.min(top - 2) {
        let mut table = std::collections::HashMap::new();
        for n in 1..=5usize {
            for code in 0..3usize.pow(n as u32) {
                let folds: Vec<usize> =
                    std::iter::once(1).chain((0..n).map(|i| 4 - code / 3usize.pow(i as u32) % 3)).collect();
                let logs: Vec<usize> = folds
                    .iter()
                    .scan(top + 1, |s, f| {
                        *s = s.wrapping_sub(*f);
                        Some(*s)
                    })
                    .collect();
                // the kernels want 16 rows at large levels
                if logs[n] != last
                    || folds[1..].windows(2).any(|w| w[0] < w[1])
                    || (1..=n).any(|l| folds[l] < 4 && logs[l] + folds[l] > 18)
                {
                    continue;
                }
                let mut price = 0.01;
                for _ in 0..6 {
                    let pick: Vec<(Step, f64, f64)> = (0..=n)
                        .map(|l| {
                            *table
                                .entry((l == 0, folds[l], logs[l]))
                                .or_insert_with(|| choices(l, folds[l], logs[l], last))
                                .iter()
                                .min_by(|a, b| (a.1 + price * a.2).total_cmp(&(b.1 + price * b.2)))
                                .unwrap()
                        })
                        .collect();
                    let bytes = other_bytes
                        + pick.iter().map(|p| p.1).sum::<f64>()
                        + 16. * (lay.blocks() << 8 >> (top - last)) as f64
                        + 32. * last as f64;
                    let micros = other_time + pick.iter().map(|p| p.2).sum::<f64>();
                    price = weight * bytes / micros;
                    if bytes.ln() + weight * micros.ln() < best.0 {
                        best = (bytes.ln() + weight * micros.ln(), pick.iter().map(|p| p.0).collect());
                    }
                }
            }
        }
    }
    Format { g, a, x, unique, shape: best.1 }
}

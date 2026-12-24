//! The advice for Chk, which anyone can compute from the key proofs: the messages of the joint run, and roots.
use crate::field::*;
use crate::format::*;
use crate::hash::*;
use crate::rounds::*;
use crate::verify::Parsed;

pub struct Advice {
    /// by key proof and round
    pub messages: Vec<Vec<Vec<E>>>,
    pub nonces: Vec<u32>,
    pub coins: Vec<E>,
    /// by key proof: roots of the inverse switch messages and of the switch coins, then five more
    pub roots: Vec<(Vec<E>, Vec<E>)>,
}

/// A hook for tests. It sees the coins so far, may change the next messages, and returns true to skip their ground bits.
pub type Tamper<'a> = &'a mut dyn FnMut(&[E], &mut [Vec<E>]) -> bool;

struct Run<'a> {
    tamper: Tamper<'a>,
    t: Transcript,
    bits: Vec<(usize, u32)>,
    a: Advice,
}

impl Run<'_> {
    fn send(&mut self, mut m: Vec<Vec<E>>) -> Option<E> {
        let lazy = (self.tamper)(&self.a.coins, &mut m);
        let (w, bits) = (limbs(&m.concat()), self.bits[self.a.nonces.len()].1);
        self.a.nonces.push(if lazy { self.t.skip(&w, bits) } else { self.t.grind(&w, bits)? });
        self.a.coins.push(self.t.coin());
        self.a.messages.iter_mut().zip(m).for_each(|(v, m)| v.push(m));
        Some(self.t.coin())
    }
    fn plain(&mut self, tables: &mut [(Vec<E>, Vec<E>)], rounds: usize) -> Option<Vec<E>> {
        let mut round = |_| {
            let r = self.send(tables.iter().map(|t| plain_message(&t.0, &t.1).to_vec()).collect())?;
            tables.iter_mut().for_each(|t| [&mut t.0, &mut t.1].into_iter().for_each(|v| fold(v, r)));
            Some(r)
        };
        (0..rounds).map(&mut round).collect()
    }
}

/// None if a nonce search fails.
pub fn advice(fmt: &Format, proofs: &[Parsed]) -> Option<Advice> {
    advice_tampered(fmt, proofs, &mut |_, _| false)
}

pub fn advice_tampered(fmt: &Format, proofs: &[Parsed], tamper: Tamper) -> Option<Advice> {
    let (s, g) = (&fmt.shape, proofs.len());
    let mut t = Transcript::new(JOINT, 0, &fmt.joint_id(g));
    t.absorb(&proofs.iter().flat_map(|p| pair(&p.last, &[0; 4])).collect::<Vec<_>>(), 0);
    let a = Advice { messages: vec![vec![]; g], nonces: vec![], coins: vec![], roots: vec![] };
    let mut run = Run { tamper, t, bits: s.joint_messages(), a };
    let z: Vec<[E; 128]> = proofs.iter().map(|p| p.coins.switch_end()).collect();

    // the claim is the inner product of the data with be times the weights, over the 64 places of a row
    let wide = |v: Vec<E>| [&v[..], &vec![E::ZERO; 64 - s.m]].concat();
    let weights = |(p, z): (&Parsed, _)| {
        let map = linearized(z);
        let a = p.coins.over_rows(s, &p.mu.iter().map(|&x| map.at(x)).collect::<Vec<_>>());
        (wide(p.data(s).to_vec()), wide(a.iter().map(|&x| x * p.coins.be).collect()))
    };
    let point = run.plain(&mut proofs.iter().zip(&z).map(weights).collect::<Vec<_>>(), 6)?;
    let ep = eq(&point);

    // term k is z_k sum_j e_j mu_j^(2^k); the rounds take roots, from the highest bit of k down
    let t = tables();
    let terms = |(p, z): (&Parsed, &[E; 128])| {
        let (eu, mut bit) = (eq(&p.coins.u), [E::ZERO; 128]);
        for (j, mu) in p.mu.iter().enumerate() {
            let e = ep[j % s.m] * eu[j / s.m];
            for (h, mut y) in [mu.0, mu.1].into_iter().enumerate() {
                while y != 0 {
                    bit[64 * h + y.trailing_zeros() as usize] += e;
                    y &= y - 1;
                }
            }
        }
        let part: Vec<(E, E)> = t.x_frob.iter().map(|x| (dot_k(&bit[..64], x), dot_k(&bit[64..], x))).collect();
        (0..128).map(|k| z[k] * (part[k % 64].0 + t.z_frob[k] * part[k % 64].1)).collect::<Vec<E>>()
    };
    let mut term: Vec<Vec<E>> = proofs.iter().zip(&z).map(terms).collect();
    let mut coin = [E::ZERO; 7];
    for b in (0..7).rev() {
        let sum = |v: &[E]| v.iter().fold(E::ZERO, |s, &x| s + x);
        coin[b] = run.send(
            term.iter().map(|v| [if b == 6 { vec![sum(v)] } else { vec![] }, vec![sum(&v[1 << b..])]].concat()).collect(),
        )?;
        for v in &mut term {
            *v = (0..1 << b).map(|k| v[k] + coin[b] * v[k + (1 << b)].root(1 << b)).collect();
        }
    }

    // what is left is sum_j mu_j psi(e_j), with psi(x) = sum_k c_k x^(2^-k)
    let mut factor = vec![E::ONE];
    for b in (0..7).rev() {
        factor = factor.iter().flat_map(|&f| [f, coin[b] * f.root(1 << b)]).collect();
    }
    let last = |(p, z): (&Parsed, &[E; 128])| {
        let map = linearized(&std::array::from_fn(|k| (128 - k) % 128).map(|k: usize| factor[k] * z[k].root(k)));
        let psi = eq(&p.coins.u).iter().flat_map(|&u| ep.iter().map(move |&e| u * e)).map(|e| map.at(e)).collect();
        let mu = |k: usize| if k % 64 < s.m { p.mu.get(k / 64 * s.m + k % 64).copied().unwrap_or_default() } else { E::ZERO };
        (psi, (0..64 << s.lr()).map(mu).collect())
    };
    run.plain(&mut proofs.iter().zip(&z).map(last).collect::<Vec<_>>(), 6 + s.lr())?;

    for (p, m) in proofs.iter().zip(&run.a.messages) {
        let sg: Vec<E> = (0..6).map(|b| p.coins.sg[b].root(1 << b)).collect();
        let first = (0..6).map(|b| m[12 - b][0].root(1 << b)).chain(sg.iter().copied()).collect();
        run.a.roots.push((first, (1..6).map(|b| (coin[b] * sg[b]).root((1 << b) - 1)).collect()));
    }
    Some(run.a)
}

/// The name of word i of part j of key proof g in the text of Chk. Parts: 0 message and blinded key, 1 cap, 2.. messages with
/// their nonces, 98 and 99 roots, 100.. joint messages, 200.. columns, 300.. siblings. The joint nonces are part 0 of g = G.
pub fn variable(g: usize, j: usize, i: usize) -> usize {
    (g * 512 + j) * 256 + i
}

/// The values of all variables of the text, by name.
pub fn assignment(proofs: &[Parsed], a: &Advice) -> Vec<u64> {
    let mut v = vec![0; variable(proofs.len() + 1, 0, 0)];
    let mut put = |g, j, w: &[u64]| v[variable(g, j, 0)..][..w.len()].copy_from_slice(w);
    for (g, p) in proofs.iter().enumerate() {
        put(g, 0, &pair(&p.f, &p.u));
        put(g, 1, &p.cap);
        for (j, m) in p.messages.iter().enumerate() {
            put(g, 2 + j, &[limbs(m), vec![p.nonces[j] as u64]].concat());
        }
        put(g, 98, &limbs(&a.roots[g].0));
        put(g, 99, &limbs(&a.roots[g].1));
        for (j, m) in a.messages[g].iter().enumerate() {
            put(g, 100 + j, &limbs(m));
        }
        for j in 0..p.columns.len() {
            put(g, 200 + j, &p.columns[j]);
            put(g, 300 + j, &p.siblings[j].concat());
        }
    }
    put(proofs.len(), 0, &a.nonces.iter().map(|&n| n as u64).collect::<Vec<_>>());
    v
}

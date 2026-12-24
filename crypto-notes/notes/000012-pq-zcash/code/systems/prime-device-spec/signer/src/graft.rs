//! The grafting attack of Castelnovi, Martinelli and Prest on this signer, and its exact cost.
//!
//! Once a one-time key has opened two digests, anyone can open a digest that lies under their digitwise maximum.
use crate::*;
use std::collections::HashMap;

/// A one-time key that has signed more than one digest, with the highest value known on each chain.
pub struct Doubled {
    pub layer: usize,
    pub key: u64,
    pub ceiling: Vec<u8>,
    values: Vec<Value>,
}

/// The one-time keys that two valid signatures open at different digests.
pub fn doubled(params: &Params, a: (&Word, &Signature), b: (&Word, &Signature)) -> Vec<Doubled> {
    let (Some(ta), Some(tb)) = (trace(params, a.0, a.1), trace(params, b.0, b.1)) else { return vec![] };
    let mut out = vec![];
    for layer in 0..params.layers() {
        let key = params.key_at(ta.index, layer);
        let (da, db) = (&ta.digits[layer], &tb.digits[layer]);
        if key != params.key_at(tb.index, layer) || da == db {
            continue;
        }
        let higher = |i: usize| if da[i] >= db[i] { a.1.layers[layer].chains[i] } else { b.1.layers[layer].chains[i] };
        let ceiling = da.iter().zip(db).map(|(x, y)| *x.max(y)).collect();
        out.push(Doubled { layer, key, ceiling, values: (0..params.chains).map(higher).collect() });
    }
    out
}

/// All that the signatures under one key have opened, by one-time key, each with a signature that passes through it.
#[derive(Default)]
pub struct Opened(HashMap<(usize, u64), (Doubled, Signature)>);

impl Opened {
    pub fn add(&mut self, params: &Params, m: &Word, s: &Signature) {
        let t = trace(params, m, s).unwrap();
        for (layer, digits) in t.digits.iter().enumerate() {
            let key = params.key_at(t.index, layer);
            let new =
                || (Doubled { layer, key, ceiling: digits.clone(), values: s.layers[layer].chains.clone() }, s.clone());
            let known = &mut self.0.entry((layer, key)).or_insert_with(new).0;
            for (i, a) in digits.iter().enumerate().filter(|(i, a)| **a > known.ceiling[*i]).collect::<Vec<_>>() {
                (known.ceiling[i], known.values[i]) = (*a, s.layers[layer].chains[i]);
            }
        }
    }

    /// The one-time key under which a forgery costs least.
    pub fn weakest(&self, params: &Params) -> &(Doubled, Signature) {
        let raised = |d: &Doubled| d.ceiling.iter().map(|a| *a as usize).sum::<usize>() > params.sum;
        let cost = |d: &Doubled| if raised(d) { d.cost(params) } else { f64::MAX };
        let priced = self.0.values().map(|x| (cost(&x.0), x.0.layer, x.0.key, x));
        priced.min_by(|x, y| (x.0, x.1, x.2).partial_cmp(&(y.0, y.1, y.2)).unwrap()).unwrap().3
    }
}

/// The share of all digests that verify and lie under a ceiling. With `windows` they also fit the circuit.
pub fn share_under(params: &Params, ceiling: &[u8], windows: bool) -> f64 {
    let mut ways = vec![0f64; params.sum + 1];
    ways[0] = 1.0;
    for (i, top) in ceiling.iter().enumerate() {
        let mut next = ways.clone();
        for a in 1..=*top as usize {
            for s in a..=params.sum {
                let base = params.window_base(s - 1);
                if !windows || (base..base + WINDOW).contains(&i) {
                    next[s] += ways[s - a];
                }
            }
        }
        ways = next;
    }
    ways[params.sum] / 2f64.powi(params.digest_bits() as i32)
}

/// Mean calls to land a message under a given key of `layer`.
pub fn landing_cost(params: &Params, layer: usize) -> f64 {
    2f64.powi((params.test_bits + params.height_to(layer)) as i32)
}

impl Doubled {
    /// Mean calls of the two searches, for a forgery that fits the circuit.
    pub fn cost(&self, params: &Params) -> f64 {
        landing_cost(params, self.layer) + 1.0 / share_under(params, &self.ceiling, true)
    }

    /// The one-time key that a single signature opens, for a forger that has seen it sign once.
    pub fn once(params: &Params, m: &Word, s: &Signature, layer: usize) -> Doubled {
        let t = trace(params, m, s).unwrap();
        let ceiling = t.digits[layer].clone();
        Doubled { layer, key: params.key_at(t.index, layer), ceiling, values: s.layers[layer].chains.clone() }
    }

    /// Forges a signature on `m` within `budget` search calls. `seen` is one of the two signatures, and `own`
    /// seeds the forger's trees. Returns the forgery and the search calls spent.
    pub fn forge(
        &self,
        params: &Params,
        seen: &Signature,
        m: &Word,
        own: &Word,
        budget: u64,
    ) -> (Option<Signature>, u64) {
        let trees = Trees::new(Hash::new(params, &seen.p), *own);
        let hash = &trees.hash;
        let randomizer = |t: u64| [own[0], own[1], t >> 32];
        let lands = |t: &u64| {
            let d = hash.raw_digest(&randomizer(*t), *t as u32, m);
            params.key_at(hash.index(&d), self.layer) == self.key && hash.passes(&d)
        };
        let Some(t) = (0..budget).find(lands) else { return (None, budget) };
        let digest = hash.message_digest(&randomizer(t), t as u32, m);
        let (fors, mut below) = trees.fors(&digest);
        let mut layers = seen.layers.clone();
        for l in (self.layer + 1..params.layers()).rev() {
            (layers[l], below) = trees.sign_layer(l, digest.index, &below, 0).unwrap();
        }
        let left = (budget - t - 1).min(1 << 32);
        let under = |g: u64| {
            let digits = params.digits(&hash.signed_digest(self.key, self.layer, g as u32, &below))?;
            let fits = digits.iter().zip(&self.ceiling).all(|(a, c)| a <= c) && params.in_windows(&digits);
            fits.then_some((g, digits))
        };
        let Some((g, digits)) = (0..left).find_map(under) else { return (None, budget) };
        let down = |i: usize| {
            (digits[i]..self.ceiling[i]).rev().fold(self.values[i], |x, p| hash.step(self.key, self.layer, p, i, &x))
        };
        layers[self.layer].counter = g as u32;
        layers[self.layer].chains = (0..params.chains).map(down).collect();
        (Some(Signature { p: seen.p, r: randomizer(t), counter: t as u32, fors, layers }), t + g + 2)
    }
}

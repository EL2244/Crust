//! The link between layers (Lemma 9): the Keccak calls that hash a hidden layer's opening, and the equations on them.
use crate::{
    commit::Term,
    encode::*,
    field::{El, Gf, LinMap},
    keccak::{self, State, RATE},
    layer::*,
    seeds,
    stream::Stream,
    trace::Trace,
    tree::nodes5,
};

const BITS: usize = 1600;
/// where a digest must be found
enum Target {
    /** the output's first bits */
    Public(Vec<u8>, usize),
    Slot(usize, usize),
    None,
}
/// One evaluation of h, or one round of a seeded layer's sponge: calls first..first + blocks. The first 'free' bits of the padded input
/// and the nonce are the prover's, and the others equal 'fixed'. Without a start state, the item goes on from the call before it.
struct Item {
    first: usize,
    free: usize,
    nonce: bool,
    fixed: Vec<u8>,
    start: Option<State>,
    target: Target,
}
impl Item {
    fn fixed_bits(&self) -> impl Iterator<Item = usize> {
        let n = 8 * self.fixed.len();
        (self.free..n - 8 - self.nonce as usize * 8 * seeds::NONCE).chain((n - 8).max(self.free)..n)
    }
}
pub struct Link {
    items: Vec<Item>,
    pub calls: usize,
    cap: usize,
    leaves: usize,
    /** item of each hashed message */
    msgs: Vec<usize>,
}

impl Link {
    /// The items are the nodes, dummy calls up to the node bound, the columns, the cap and the hidden messages.
    pub fn new(layer: &Layer, d: &Decision, key: &State) -> Link {
        let (mut items, mut calls, i, pos) = (vec![], 0, layer.index, &d.pos);
        let mut push = |free, nonce, fixed: Vec<u8>, start, target| {
            calls += fixed.len() / RATE;
            items.push(Item { first: calls - fixed.len() / RATE, free, nonce, fixed, start, target });
            items.len() - 1
        };
        let hashed = |free: usize, tag: Vec<u8>| keccak::pad(&vec![0; free.div_ceil(8)], &tag);
        let (leaves, column) = (layer.p.num("nodes"), 8 * column_len(layer.r, layer.x.f.l));
        let cap = leaves + pos.len();
        let (nodes, roots) = (nodes5(&layer.trees, pos), crate::tree::roots5(&layer.trees));
        let slot = |h: u32, x: u64| match roots.iter().position(|r| *r == (h, x)) {
            Some(t) => Target::Slot(cap, 256 * t),
            None => Target::Slot(nodes.iter().position(|n| *n == (h + 1, x / 5)).unwrap(), 256 * (x % 5) as usize),
        };
        for (h, x) in &nodes {
            push(1280, false, hashed(1280, keccak::tag_node(i, *h as u8, *x)), Some(*key), slot(*h, *x));
        }
        for _ in nodes.len()..leaves {
            push(0, false, hashed(0, vec![]), Some(*key), Target::None);
        }
        for p in pos {
            push(column, false, hashed(column, keccak::tag_leaf(i)), Some(*key), slot(0, *p));
        }
        let msgs = d
            .info
            .iter()
            .enumerate()
            .map(|(j, r)| {
                let bits = if j == 0 { 256 * layer.trees.len() } else { r.bits };
                if layer.seeded {
                    let (nonce, (g, sigma, _)) = (j + 1 < d.info.len(), r.seed);
                    let mut out = crate::bits::BitWriter::default();
                    out.put(0, g);
                    out.put_bits(&d.mu[j], sigma);
                    let (free, m) = match &d.msgs[j] {
                        Some(m) => (0, m.clone()),
                        None => (bits, vec![0; bits.div_ceil(8)]),
                    };
                    push(
                        free,
                        nonce,
                        seeds::blocks(&m, nonce.then_some(0)),
                        (j == 0).then_some(d.sponge),
                        Target::Public(out.bytes, out.len),
                    )
                } else if r.clear {
                    0
                } else {
                    let tag = if j == 0 { keccak::tag_cap(i) } else { keccak::tag_msg(i, j as u8) };
                    push(bits, false, hashed(bits, tag), Some(*key), Target::Public(d.mu[j].clone(), 256))
                }
            })
            .collect();
        Link { items, calls, cap, leaves, msgs }
    }
    /// the input state of every call
    pub fn inputs(&self, rounds: usize, o: &Opening) -> Vec<State> {
        let mut data = vec![vec![]; self.items.len()];
        for (i, n) in o.nodes.iter().enumerate() {
            data[i] = n.concat();
        }
        for (i, c) in o.columns.iter().enumerate() {
            data[self.leaves + i] = c.clone();
        }
        for (j, i) in self.msgs.iter().enumerate() {
            if *i > 0 && self.items[*i].free > 0 {
                data[*i] = o.msgs[j].clone();
            }
        }
        data[self.cap] = o.cap.concat();
        for (nu, i) in o.nonces.iter().zip(&self.msgs) {
            if self.items[*i].nonce {
                data[*i].resize(self.items[*i].fixed.len() - 8, 0);
                data[*i].extend(&nu.to_le_bytes()[..seeds::NONCE]);
            }
        }
        let (mut out, mut s) = (vec![], [0; 25]);
        for (it, d) in self.items.iter().zip(data) {
            let mut m = it.fixed.clone();
            s = it.start.unwrap_or(s);
            for (a, b) in m.iter_mut().zip(d) {
                *a ^= b;
            }
            for b in m.chunks(RATE) {
                for (a, w) in s.iter_mut().zip(b.chunks(8)) {
                    *a ^= u64::from_le_bytes(w.try_into().unwrap());
                }
                out.push(s);
                keccak::permute(&mut s, rounds);
            }
        }
        out
    }
    pub fn equations(&self, layer: &Layer, d: &Decision, trace: &Trace, s: u32) -> usize {
        let fixed: usize = self.items.iter().map(|i| i.fixed_bits().count() + 256).sum();
        trace.junctions(s) * s as usize
            + 256 * self.calls
            + fixed
            + d.rows.len() * layer.x.f.l as usize
            + d.sums.len() * layer.x.k.s as usize
    }
    /// Lemma 1 for the relation of Lemma 8
    pub fn batch(&self, layer: &Layer, d: &Decision, trace: &Trace, e: &Gf, mut c: Stream) -> (Vec<El>, El) {
        let tau = c.els(e, trace.junctions(e.s));
        let (wm, mut wo, mut v) = self.weights(layer, d, e, c);
        // in_c is the constant, or the output of the call before
        for it in &self.items {
            if let Some(s) = it.start {
                for b in 0..BITS {
                    if s[b / 64] >> (b % 64) & 1 == 1 {
                        v ^= wm[it.first * BITS + b];
                    }
                }
            }
            for b in (it.first + it.start.is_some() as usize) * BITS..(it.first + it.fixed.len() / RATE) * BITS {
                wo[b - BITS] ^= wm[b];
            }
        }
        (trace.claim(e, &tau, &wm, &wo), v)
    }
    /// the weights on the bits of I_c + in_c (blocks and inner parts) and of O_c, and the value
    fn weights(&self, layer: &Layer, d: &Decision, e: &Gf, mut c: Stream) -> (Vec<El>, Vec<El>, El) {
        // equation u s + i has the weight tau_u x^i
        let (mut left, mut cur) = (0, 0);
        let mut next = || {
            if left == 0 {
                (left, cur) = (e.s, c.el(e));
            } else {
                cur = (cur << 1 & e.mask) ^ if cur >> (e.s - 1) == 1 { e.tail as El } else { 0 };
            }
            left -= 1;
            cur
        };
        let (mut wm, mut wo, mut v) = (vec![0; self.calls * BITS], vec![0; self.calls * BITS], 0);
        let at = |it: usize, b: usize| (self.items[it].first + b / (8 * RATE)) * BITS + b % (8 * RATE);
        let bit = |m: &[u8], b: usize| m[b / 8] >> (b % 8) & 1 == 1;
        for c in 0..self.calls {
            for b in 8 * RATE..BITS {
                wm[c * BITS + b] = next();
            }
        }
        for (i, it) in self.items.iter().enumerate() {
            for b in it.fixed_bits() {
                let w = next();
                wm[at(i, b)] ^= w;
                if bit(&it.fixed, b) {
                    v ^= w;
                }
            }
            let out = (it.first + it.fixed.len() / RATE - 1) * BITS;
            for b in 0..if let Target::Public(_, n) = it.target { n } else { 256 } {
                let w = next();
                match &it.target {
                    Target::Public(m, _) => {
                        wo[out + b] ^= w;
                        if bit(m, b) {
                            v ^= w;
                        }
                    }
                    Target::Slot(p, o) => {
                        wo[out + b] ^= w;
                        wm[at(*p, o + b)] ^= w;
                    }
                    Target::None => (),
                }
            }
        }
        let (x, l) = (&layer.x, layer.x.f.l);
        // a_i x^b for b < l, for each a_i
        let spread = |co: &[u32]| -> Vec<El> {
            co.iter()
                .flat_map(|a| {
                    let mut a = *a;
                    (0..l).map(move |_| {
                        let y = a;
                        a = (a << 1 & (1 << l) - 1) ^ if a >> (l - 1) == 1 { x.f.tail } else { 0 };
                        y as El
                    })
                })
                .collect()
        };
        let place: Vec<usize> = (0..layer.r).flat_map(|i| (0..l).map(move |b| column_bit(layer.r, l, i, b))).collect();
        for eq in &d.rows {
            let t = LinMap::new(&(0..l).map(|_| next()).collect::<Vec<_>>());
            let mut w = spread(&eq.col);
            t.ap_slice(&mut w);
            for (p, y) in place.iter().zip(w) {
                wm[at(self.leaves + eq.query, *p)] ^= y;
            }
            for term in &eq.terms {
                let (msg, off, mut w) = match term {
                    Term::F { msg, off, co } => (*msg, *off, spread(co)),
                    Term::K { msg, off, co } => {
                        let basis: Vec<El> = (0..x.k.s).map(|b| 1 << b).collect();
                        let mut w: Vec<El> = co
                            .iter()
                            .flat_map(|a| {
                                let mut y = basis.clone();
                                x.k.scale(&mut y, *a);
                                y
                            })
                            .collect();
                        x.trace_slice(&mut w);
                        (*msg, *off, w)
                    }
                };
                assert!(self.msgs[msg] > 0, "a message that a row equation reads is hashed");
                t.ap_slice(&mut w);
                for (b, y) in w.into_iter().enumerate() {
                    wm[at(self.msgs[msg], off + b)] ^= y;
                }
            }
        }
        for s in &d.sums {
            let t = LinMap::new(&(0..x.k.s).map(|_| next()).collect::<Vec<_>>());
            v ^= t.ap(s.konst);
            for (j, h) in s.hidden.iter().enumerate() {
                let mut w = h.clone();
                t.ap_slice(&mut w);
                for (b, y) in w.into_iter().enumerate() {
                    wm[at(self.msgs[j], b)] ^= y;
                }
            }
        }
        (wm, wo, v)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{bits::*, blake2s::*, rounds::LayeredFront, tower::*};
    /// Every bit of every block is read by an equation, except siblings off the paths and nonces, and every output meets its target.
    #[test]
    fn every_bit_is_bound() {
        let rest = "L=20 D=5 r=32 eta=2 g1=2 q=3 nodes=15 frob=10,10 folds=6,6 tail=9 kfrob=10,10 vs=2";
        let top = "layer test=poly L=25 D=4 k=200 r=45 eta=2 e=20 s0=30 g1=2 q=4 draw=subsets trees=12x3 nodes=0 s=90";
        let seeds = |n| format!("gseed={} sigma={}", vec!["3"; n].join(","), vec!["77"; n].join(","));
        for (seeded, base) in [
            (0, "test=poly k=60 e=20 s0=30 draw=subsets trees=4x5,3x1 s=100".to_string()),
            (0, "test=pin k1=10 k2=6 t=101 a=90 gproj=2 draw=strata trees=5x3 s=96".to_string()),
            (1, format!("test=poly k=60 e=20 s0=30 draw=subsets trees=4x5,3x1 s=100 {}", seeds(9))),
            (1, format!("test=pin k1=10 k2=6 t=101 a=90 gproj=2 draw=subsets trees=5x3 s=96 {}", seeds(12))),
        ] {
            let t = Tower::new(&format!("tower lam=20 keccak=24 seeds={seeded}\nlayer {base} {rest}\n{top}"));
            let (layer, e, msg) = (&t.layers[0], t.fields[0].as_ref().unwrap(), [7u8; 128]);
            let rel = Blake2s::new(2, blake2s(&msg));
            let batch = |mut c: Stream| {
                let mut v = 0;
                (rel.claim(e, &c.els(e, rel.equations().div_ceil(e.s as usize)), &mut v), v)
            };
            let front = LayeredFront { rel: &rel, e, plan: plan(&layer.p), equations: rel.equations(), describe: vec![], batch: Box::new(batch) };
            let (mut cx, mut wire) = (Context { id: [1; 32], start: keccak::key_state(&[2; 32], 24), statement: vec![] }, BitWriter::default());
            layer.prove(&cx, &front, &rel.wires(&msg), &mut wire, Fault::default()).unwrap();
            let d = layer.verify(&mut cx, &front, &mut BitReader::new(&wire.bytes)).unwrap();
            // the next statement holds all that the layer sent
            let sent = d.mu.iter().chain(d.msgs.iter().flatten());
            assert!(sent.filter(|m| !m.is_empty()).all(|m| cx.statement.windows(m.len()).any(|w| w == m)));
            let link = Link::new(layer, &d, &cx.start);
            let (wm, wo, _) = link.weights(layer, &d, t.fields[1].as_ref().unwrap(), Stream::new(&[9]));
            let filled = |i: usize, b: usize| link.items.iter().any(|x| matches!(x.target, Target::Slot(p, o) if p == i && o == b / 256 * 256));
            for (i, it) in link.items.iter().enumerate() {
                let n = 8 * it.fixed.len();
                for b in 0..n {
                    let sibling = (i < link.leaves || i == link.cap) && b < it.free && !filled(i, b);
                    let free = sibling || it.nonce && (n - 64..n - 8).contains(&b);
                    assert_eq!(wm[(it.first + b / (8 * RATE)) * BITS + b % (8 * RATE)] == 0, free, "item {i}, bit {b}");
                }
                let want = match i.checked_sub(link.cap) {
                    Some(j) if layer.seeded => d.info[j].seed.0 as usize + d.info[j].seed.1,
                    _ => 256 * (it.free > 0) as usize,
                };
                let out = &wo[(it.first + it.fixed.len() / RATE - 1) * BITS..][..BITS];
                assert!((0..BITS).all(|b| (out[b] != 0) == (b < want)), "output of item {i}");
            }
            assert!(wm.chunks(BITS).all(|c| c[8 * RATE..].iter().all(|w| *w != 0)));
        }
    }
}

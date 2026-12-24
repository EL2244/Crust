//! Witnesses of Serve, Join and Derive (notes/sets/absence-proof-merging.md, `ServiceJoin/GlueRowForms.lean`).
//! They take the places of `hv`, `up` and `bd`.

use crate::cache::{start, words, Cache, Fact, PAGES};
use crate::chain::Anchor;
use crate::net::{tag, Net};
use crate::witness::{Inner, Vars, Witness};
use crate::{Path, W, Z};
use inner::EpochTree;

pub fn absent(net: &Net, lo: u64, te: u64, key: W) -> W {
    Fact { lo, te, key, service: false }.word(net)
}
pub fn listed(net: &Net, lo: u64, te: u64, key: W) -> W {
    Fact { lo, te, key, service: true }.word(net)
}
pub fn implies(net: &Net, p: W, q: W) -> W {
    net.h2(tag::IMPLIES, &p, &q)
}
/// The digest of a list after more values, oldest first.
pub fn digest(net: &Net, d: W, values: &[W]) -> W {
    values.iter().fold(d, |d, g| net.h2(tag::LIST, g, &d))
}

/// A cache whose leaves are facts of any kind.
#[derive(Clone)]
pub struct Store {
    pub a0: W,
    pub a: W,
    pub leaves: Vec<W>,
}
impl Store {
    fn empty(a0: W, a: W) -> Store {
        Store { a0, a, leaves: vec![Z; 8 * PAGES] }
    }
    pub fn of(net: &Net, c: &Cache) -> Store {
        Store { a0: c.a0, a: c.a, leaves: c.leaves(net) }
    }
    fn opening(&self, net: &Net) -> [W; 3] {
        [self.a0, self.a, net.root(tag::PAGE, 8, &self.leaves)]
    }
    pub fn word(&self, net: &Net) -> W {
        net.h(tag::CACHE, &self.opening(net))
    }
    fn path(&self, net: &Net, x: W) -> Option<Path> {
        Some(net.path(tag::PAGE, 8, &self.leaves, self.leaves.iter().position(|y| *y == x)?))
    }
}

/// The values of a list that starts at index l, from index lo on and oldest first, after the digest of the older ones.
pub struct Part {
    pub l: u64,
    pub lo: u64,
    pub before: W,
    pub values: Vec<W>,
}
/// Serve: a segment for each part that starts its list, and otherwise a link.
pub fn serve(net: &Net, a0: W, steps: &[(Anchor, Path)], a: &Anchor, parts: &[Part], epochs: &[EpochTree]) -> Option<(Witness, Store)> {
    let after = |p: &Part| digest(net, p.before, &p.values);
    let ports = std::array::from_fn(|j| parts.get(j % 4).map_or((false, Z, 0), |p| if j < 4 { (true, p.before, p.lo) } else { (false, after(p), 0) }));
    let newest_first = parts.iter().map(|p| p.values.iter().rev().copied().collect()).collect();
    let (mut wit, mut s) = (start(net, a0, steps, a, Inner::new(true, a, epochs, ports, newest_first)?).0, Store::empty(a0, a.word));
    for (j, p) in parts.iter().enumerate() {
        let (g, segment) = (&mut wit.parts[0].1, listed(net, p.l, a.e, after(p)));
        g.n(13 + 12 * j, p.l);
        g.b(13 + 12 * j, p.l != p.lo);
        s.leaves[j] = if p.l == p.lo { segment } else { implies(net, listed(net, p.l, p.lo, p.before), segment) };
    }
    wit.out = s.word(net);
    Some((wit, s))
}

/// What Join does with one entry of the page.
#[derive(Clone, Copy)]
pub enum Slot {
    Keep,
    Drop,
    Take(W),
    /// Joins the entry's fact with a later fact of the new cache: an append for keys, a merge for segments.
    Unite(Fact, Fact),
    /// The new cache holds "the entry implies q".
    Extend(W),
    /// The entry is "p implies q", and the new cache holds p.
    Bind(W, W),
}
/// Join: rewrites the first page of the old cache. Its children are the new cache, then the old.
pub fn join(net: &Net, new: &Store, old: &Store, slots: &[Slot; 8]) -> Option<(Witness, Store)> {
    let (mut g, mut s) = (Vars::default(), Store { a: new.a, ..old.clone() });
    words(&mut g, 1, &new.opening(net));
    words(&mut g, 4, &old.opening(net));
    g.b(0, old.a == new.a);
    g.b(2, old.a == Z);
    g.path(10, &old.path(net, old.leaves[0])?[3..]);
    for (i, slot) in slots.iter().enumerate() {
        let (o, u) = (20 + 16 * i, old.leaves[i]);
        g.w(o, u);
        let (bit, taken, pair, out) = match *slot {
            Slot::Keep => (0, None, [Z; 2], u),
            Slot::Drop => (6, None, [Z; 2], Z),
            Slot::Take(v) => (1, Some(v), [Z; 2], v),
            Slot::Extend(q) => (4, Some(implies(net, u, q)), [u, q], q),
            Slot::Bind(p, q) => (5, Some(p), [p, q], q),
            Slot::Unite(f, h) => {
                let key = if f.service { implies(net, u, h.word(net)) } else { f.key };
                words(&mut g, o + 1, &[f.key, h.key]);
                [f.lo, f.te, h.lo, h.te].iter().enumerate().for_each(|(j, x)| g.n(o + j, *x));
                g.b(o + 3, f.service);
                (2, Some(h.word(net)), [u, h.word(net)], Fact { te: h.te, key, ..f }.word(net))
            }
        };
        g.b(o + bit, true);
        words(&mut g, o + 4, &pair);
        if let Some(v) = taken {
            g.b(o + 1, true);
            g.w(o + 3, v);
            g.path(o + 8, &new.path(net, v)?);
        }
        s.leaves[i] = out;
    }
    Some((Witness::new(2, s.word(net), vec![("glue", g)]), s))
}

/// The promise that Listed(x, t, list) implies Absent(lo, t, key).
#[derive(Clone, Copy)]
pub struct Promise {
    pub lo: u64,
    pub x: u64,
    pub t: u64,
    pub key: W,
    pub list: W,
}
impl Promise {
    /// The empty promise at index t, for a list that starts at x.
    pub fn fresh(x: u64, t: u64, key: W, list: W) -> Promise {
        Promise { lo: t, x, t, key, list }
    }
    pub fn premise(&self, net: &Net) -> W {
        listed(net, self.x, self.t, self.list)
    }
    pub fn word(&self, net: &Net) -> W {
        implies(net, self.premise(net), absent(net, self.lo, self.t, self.key))
    }
}
/// A lane starts a fresh promise, advances it, may fold it with the lane before, and may write it.
pub struct Lane {
    pub start: Promise,
    pub steps: u64,
    pub fold: bool,
    pub write: bool,
}
/// Derive at anchor 0, over any cache. Gives the promises of the lanes.
pub fn derive(net: &Net, child: &Store, lanes: &[Lane]) -> (Witness, Store, Vec<Promise>) {
    let (mut g, mut s, mut done) = (Vars::default(), Store::empty(Z, Z), Vec::<Promise>::new());
    words(&mut g, 4, &child.opening(net));
    g.b(1, true);
    g.n(9, 1);
    g.path(10, &s.path(net, Z).unwrap()[3..]);
    for (i, lane) in lanes.iter().enumerate() {
        let (o, mut p) = (20 + (net.sizes.bd + 16) * i, lane.start);
        words(&mut g, o + 1, &[p.key, p.list]);
        [p.lo, p.x, p.t].iter().enumerate().for_each(|(j, x)| g.n(o + j, *x));
        for j in 0..lane.steps as usize {
            g.b(o + 16 + j, true);
            p.list = digest(net, p.list, &[net.fin(&p.key, p.t)]);
            p.t += 1;
        }
        if lane.fold {
            let a = done[i - 1];
            let list = implies(net, a.premise(net), p.premise(net));
            p = Promise { lo: if a.t < p.lo { p.lo } else { a.lo }, x: a.x, list, ..p };
        }
        g.b(o + 3, lane.fold);
        g.b(o + 4, lane.write);
        s.leaves[i] = if lane.write { p.word(net) } else { Z };
        done.push(p);
    }
    (Witness::new(4, s.word(net), vec![("glue", g)]), s, done)
}

//! Caches of facts about history, and the witnesses of `hs`, `hv`, `up`, `bd` and `val` (`CachedGlueRows.lean`).

use crate::bundle::{Body, Plan};
use crate::chain::Anchor;
use crate::net::{tag, Net, PORTS};
use crate::witness::{value, Inner, Port, Vars, Witness};
use crate::{num, num2, Path, W, Z};
use inner::EpochTree;

/// The nullifiers under `key` are absent in epochs lo to te - 1. For a service's fact, `key` ends a trail of absent words.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Fact {
    pub lo: u64,
    pub te: u64,
    pub key: W,
    pub service: bool,
}
impl Fact {
    pub fn word(&self, net: &Net) -> W {
        net.h2(if self.service { tag::SG } else { tag::UN }, &num2(self.lo, self.te), &self.key)
    }
}
pub const PAGES: usize = 32;

/// An earlier anchor, the cache's own anchor, and 32 pages of eight facts.
#[derive(Clone)]
pub struct Cache {
    pub a0: W,
    pub a: W,
    pub facts: Vec<Option<Fact>>,
}
impl Cache {
    pub(crate) fn leaves(&self, net: &Net) -> Vec<W> {
        self.facts.iter().map(|f| f.map_or(Z, |f| f.word(net))).collect()
    }
    fn opening(&self, net: &Net) -> [W; 3] {
        [self.a0, self.a, net.root(tag::PAGE, 8, &self.leaves(net))]
    }
    pub fn word(&self, net: &Net) -> W {
        net.h(tag::CACHE, &self.opening(net))
    }
    fn path(&self, net: &Net, f: &Fact) -> Option<Path> {
        Some(net.path(tag::PAGE, 8, &self.leaves(net), self.facts.iter().position(|x| *x == Some(*f))?))
    }
    fn one_page(a0: W, a: W, page: impl Iterator<Item = Option<Fact>>) -> Cache {
        let mut facts: Vec<_> = page.collect();
        facts.resize(8 * PAGES, None);
        Cache { a0, a, facts }
    }
    /// A fact that covers epochs lo to te - 1 for this key.
    pub fn find(&self, key: &W, lo: u64, te: u64) -> Option<Fact> {
        self.facts.iter().flatten().find(|f| !f.service && f.key == *key && f.lo <= lo && f.te == te).copied()
    }
}
pub(crate) fn words(v: &mut Vars, o: usize, ws: &[W]) {
    ws.iter().enumerate().for_each(|(i, x)| v.w(o + i, *x));
}
/// `lfA`: lifts, lowest first.
fn lifts(net: &Net, v: &mut Vars, steps: &[(Anchor, Path)]) {
    for (i, (a, p)) in steps.iter().enumerate() {
        let o = 130 + (net.lg_e + 5) * i;
        v.b(o, true);
        v.n(o, a.e);
        words(v, o, &[a.rt, a.hist, a.span]);
        v.path(o + 3, p);
    }
}
/// The ports in the glue (`pws`) and in the opening with whole words (`opnR`).
fn port_rows(g: &mut Vars, op: &mut Vars, ports: &[Port; PORTS]) {
    for (j, p) in ports.iter().enumerate() {
        let o = 10 + 12 * j;
        g.w(o, p.1);
        g.n(o, p.2);
        g.b(o, p.0);
        words(op, o, &[p.1, num2(p.2, p.0 as u64)]);
    }
}
fn port_words(ports: &[Port; PORTS]) -> Vec<W> {
    ports.iter().flat_map(|p| [p.1, num2(p.2, p.0 as u64)]).collect()
}
pub(crate) fn start(net: &Net, a0: W, steps: &[(Anchor, Path)], a: &Anchor, inner: Inner) -> (Witness, Cache) {
    let (service, ports) = (inner.service, inner.ports);
    assert!(steps.len() <= if service { net.sizes.hv } else { net.sizes.hs });
    let (mut g, mut op, mut file) = (Vars::default(), Vars::default(), Vars::default());
    words(&mut g, 1, &[a.hist, a.rt, a.span, a0]);
    g.n(1, a.e);
    lifts(net, &mut g, steps);
    port_rows(&mut g, &mut op, &ports);
    op.w(1, a.hist);
    file.w.push(a.hist);
    for p in ports {
        file.w.push(p.1);
        file.n.push(p.2);
        file.b.push(p.0);
    }
    file.moved = net.h(if service { tag::SERVICE_PORTS } else { tag::HIST_PORTS }, &[vec![a.hist], port_words(&ports)].concat());
    let c = Cache::one_page(a0, a.word, ports.iter().map(|p| p.0.then_some(Fact { lo: p.2, te: a.e, key: p.1, service })));
    let parts = vec![("glue", g), ("open", op), ("file", file)];
    (Witness { inner: Some(inner), ..Witness::new(if service { 3 } else { 1 }, c.word(net), parts) }, c)
}
/// `hs`: facts for up to eight keys, each from its lowest epoch, at the anchor a that `steps` reach from a0.
pub fn hs(
    net: &Net,
    a0: W,
    steps: &[(Anchor, Path)],
    a: &Anchor,
    keys: &[(W, u64)],
    epochs: &[EpochTree],
) -> Option<(Witness, Cache)> {
    let ports = std::array::from_fn(|j| keys.get(j).map_or((false, Z, 0), |k| (true, k.0, k.1)));
    Some(start(net, a0, steps, a, Inner::history(net, a, epochs, ports)?))
}
/// The end of the trail of words for epochs e - 1, e - 2, ...
pub fn trail(net: &Net, e: u64, words: &[W]) -> W {
    words.iter().enumerate().fold(net.trail_start(), |l, (i, g)| net.trail_step(&l, g, e - 1 - i as u64))
}
/// `hv`: a service's facts for up to eight lists of words, each from epoch e - 1 down.
pub fn hv(
    net: &Net,
    a0: W,
    steps: &[(Anchor, Path)],
    a: &Anchor,
    lists: &[Vec<W>],
    epochs: &[EpochTree],
) -> Option<(Witness, Cache)> {
    let ports = std::array::from_fn(|j| lists.get(j).map_or((false, Z, 0), |l| (true, trail(net, a.e, l), a.e - l.len() as u64)));
    Some(start(net, a0, steps, a, Inner::new(true, a, epochs, ports, lists.to_vec())?))
}
/// `bd`: for each (key, lo, te), recomputes the trail and finds the service's fact. A long trail takes several lanes.
pub fn bd(net: &Net, child: &Cache, keys: &[(W, u64, u64)]) -> Option<(Witness, Cache)> {
    let (mut g, mut page) = (Vars::default(), vec![]);
    words(&mut g, 4, &child.opening(net));
    words(&mut g, 7, &[child.a0, child.a]);
    for &(key, lo, te) in keys {
        let (mut at, mut l) = (te, net.trail_start());
        while at == te && page.len() < 9 || at > lo {
            let o = 20 + (net.sizes.bd + 12) * page.len();
            g.b(o, at < te);
            g.n(o, te);
            g.w(o, key);
            for j in 0..net.sizes.bd.min((at - lo) as usize) {
                at -= 1;
                l = net.trail_step(&l, &net.fin(&key, at), at);
                g.b(o + 12 + j, true);
            }
            if at == lo {
                g.b(o + 1, true);
                g.path(o + 2, &child.path(net, &Fact { lo, te, key: l, service: true })?);
                page.push(Some(Fact { lo, te, key, service: false }));
                break;
            }
            page.push(None);
        }
    }
    let c = Cache::one_page(child.a0, child.a, page.iter().copied());
    (page.len() <= 8).then(|| (Witness::new(4, c.word(net), vec![("glue", g)]), c))
}
/// What `up` does with one entry of the page.
#[derive(Clone, Copy)]
pub enum Entry {
    Keep,
    Drop,
    /// Take this fact of the new cache.
    Replace(Fact),
    /// Extend the old fact by this fact of the new cache.
    Extend(Fact),
}
/// `up`: rewrites one page of the old cache, or with `fresh` of an empty one. Its children are the new cache, then the old.
pub fn up(net: &Net, new: &Cache, old: &Cache, fresh: bool, page: usize, entries: &[Entry; 8]) -> Option<(Witness, Cache)> {
    let mut g = Vars::default();
    words(&mut g, 1, &new.opening(net));
    words(&mut g, 4, &old.opening(net));
    (old.a == new.a || old.a == new.a0).then_some(())?;
    g.b(0, old.a == new.a);
    g.b(1, fresh);
    let mut c = if fresh { Cache::one_page(new.a, new.a, [].into_iter()) } else { Cache { a: new.a, ..old.clone() } };
    g.path(10, &net.path(tag::PAGE, 8, &c.leaves(net), 8 * page)[3..]);
    for (i, e) in entries.iter().enumerate() {
        let (o, was) = (20 + 12 * i, c.facts[8 * page + i]);
        g.w(o, was.map_or(Z, |f| f.word(net)));
        let (load, import) = match *e {
            Entry::Keep => (was, None),
            Entry::Drop => (None, None),
            Entry::Replace(f) => (None, Some(f)),
            Entry::Extend(f) => (Some(was.filter(|w| w.key == f.key && !w.service && !f.service && f.lo <= w.te)?), Some(f)),
        };
        let Some(f) = load.or(import) else {
            c.facts[8 * page + i] = None;
            continue;
        };
        g.b(o, load.is_some());
        g.b(o + 1, import.is_some());
        g.b(o + 2, f.service);
        g.w(o + 1, f.key);
        g.n(o, f.lo);
        g.n(o + 1, f.te);
        if let Some(n) = import {
            g.n(o + 2, n.lo);
            g.n(o + 3, n.te);
            g.path(o + 4, &new.path(net, &n)?);
        }
        c.facts[8 * page + i] = Some(Fact { te: import.map_or(f.te, |n| n.te), ..f });
    }
    Some((Witness::new(2, c.word(net), vec![("glue", g)]), c))
}
/// `val`: V with its history from a cache, whose anchor is a or lifts to it in one step.
#[allow(clippy::too_many_arguments)]
pub fn val(
    net: &Net,
    plan: &Plan,
    body: &Body,
    k: usize,
    a: &Anchor,
    paths: &[Option<Path>],
    cache: &Cache,
    lift: Option<Path>,
) -> Option<Witness> {
    let (mut file, ports) = value(net, plan, body, k, a, paths);
    let (mut g, mut op, d) = (Vars::default(), Vars::default(), body.vpub(net, k).digest(net));
    for v in [&mut g, &mut op] {
        words(v, 1, &[d, a.word]);
        v.n(1, a.e);
    }
    file.moved = net.h(tag::VAL_PORTS, &[vec![d, a.word, num(a.e)], port_words(&ports)].concat());
    words(&mut g, 4, &cache.opening(net));
    lifts(net, &mut g, lift.map(|p| (*a, p)).as_slice());
    port_rows(&mut g, &mut op, &ports);
    for (j, p) in ports.iter().enumerate().filter(|p| p.1 .0) {
        let (o, f) = (10 + 12 * j, cache.find(&p.1, p.2, a.e)?);
        g.n(o + 3, f.lo);
        g.n(o + 4, f.te);
        g.path(o + 4, &cache.path(net, &f)?);
    }
    Some(Witness::new(10, net.item(&d, &a.word), vec![("glue", g), ("open", op), ("file", file)]))
}

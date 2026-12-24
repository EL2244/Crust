//! Prices, bodies, stamps and pools (Appendix A, lines 1 to 3; Appendix C, line 6).
use std::collections::{BTreeSet, HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};

pub type Id = u32;
pub type Addr = usize;

pub const PROOF: f64 = 128e3;
pub const FINAL: f64 = 107e3;
pub const UNIT: f64 = 2272.0;
pub const POINT: f64 = 0.15;
pub const BLOCK: f64 = 75.0;
pub const CHECK: f64 = 0.017;
pub const STEP: f64 = 0.77;
pub const WRAP: f64 = 0.37;
pub const ID: f64 = 16.0;
pub const ROOM: u32 = 500;

/// A cut or a join that opens this many words.
pub fn cut(words: usize) -> f64 {
    if words <= 50 { STEP } else { 2.3 }
}
/// Merging j wallet proofs: one gather, or joins in pairs if they are cheaper.
pub fn gather(j: usize) -> f64 {
    (7.5 + 0.082 * j as f64).min(STEP * (j.max(2) - 1) as f64)
}
/// Anchors lie on a grid of eight blocks, at least six deep. Heights start at 100.
pub fn anchor(h: u32) -> u32 {
    (h - 6) / 8 * 8
}

/// A fixed hasher, so that runs repeat exactly: each word moves the state by one step of the generator below.
#[derive(Default)]
pub struct Fixed(u64);
impl Hasher for Fixed {
    fn write(&mut self, b: &[u8]) {
        for &x in b {
            self.write_u64(x as u64)
        }
    }
    fn write_u32(&mut self, x: u32) {
        self.write_u64(x as u64)
    }
    fn write_usize(&mut self, x: usize) {
        self.write_u64(x as u64)
    }
    fn write_u64(&mut self, x: u64) {
        self.0 = Rng(self.0 ^ x).next()
    }
    fn finish(&self) -> u64 {
        self.0
    }
}
pub type Map<K, V> = HashMap<K, V, BuildHasherDefault<Fixed>>;
pub type Set<K> = HashSet<K, BuildHasherDefault<Fixed>>;

/// SplitMix64.
#[derive(Clone)]
pub struct Rng(pub u64);
impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    pub fn f(&mut self) -> f64 {
        (self.next() >> 11) as f64 / (1u64 << 53) as f64
    }
    pub fn exp(&mut self, mean: f64) -> f64 {
        -mean * (1.0 - self.f()).ln()
    }
    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    pub fn shuffle<T>(&mut self, v: &mut [T]) {
        for i in (1..v.len()).rev() {
            v.swap(i, self.below(i + 1))
        }
    }
}

/// Fees are in multiples of m. A body that is not real has no wallet proof: its word is junk.
pub struct Body {
    pub u: u32,
    pub keys: Vec<u32>,
    pub fee: u32,
    pub real: bool,
    pub pay: Option<usize>,
    pub born: f64,
}
pub fn class(fee: u32, u: u32) -> u32 {
    if fee < u { 0 } else { (1 + (fee / u).ilog2()).min(8) }
}
impl Body {
    pub fn class(&self) -> u32 {
        class(self.fee, self.u)
    }
    pub fn head(&self) -> f64 {
        ID + 2.0 + 8.0 * self.keys.len() as f64
    }
}

/// The bodies and the chain, which every node sees alike.
#[derive(Default)]
pub struct Ledger {
    pub b: Vec<Body>,
    pub spent: Vec<bool>,
    pub height: u32,
}
impl Ledger {
    pub fn keys(&mut self, n: u32) -> Vec<u32> {
        let k = self.spent.len() as u32;
        self.spent.resize((k + n) as usize, false);
        (k..k + n).collect()
    }
    pub fn add(&mut self, b: Body) -> Id {
        self.b.push(b);
        self.b.len() as Id - 1
    }
    pub fn at(&self, id: Id) -> &Body {
        &self.b[id as usize]
    }
    pub fn live(&self, id: Id) -> bool {
        self.at(id).keys.iter().all(|&k| !self.spent[k as usize])
    }
    pub fn units(&self, ids: &[Id]) -> u32 {
        ids.iter().map(|&i| self.at(i).u).sum()
    }
    pub fn fees(&self, ids: &[Id]) -> u32 {
        ids.iter().map(|&i| self.at(i).fee).sum()
    }
    /// The first of the ids, in order, that fit in this many units (at least one).
    pub fn fit(&self, ids: &[Id], mut room: u32) -> Vec<Id> {
        let mut out = vec![];
        for &i in ids {
            if self.at(i).u <= room || out.is_empty() {
                room = room.saturating_sub(self.at(i).u);
                out.push(i)
            }
        }
        out
    }
}

pub struct Stamp {
    pub words: Vec<Id>,
    pub anchor: u32,
}
impl Stamp {
    pub fn new(mut words: Vec<Id>, anchor: u32) -> std::rc::Rc<Stamp> {
        words.sort();
        words.dedup();
        std::rc::Rc::new(Stamp { words, anchor })
    }
    pub fn has(&self, id: Id) -> bool {
        self.words.binary_search(&id).is_ok()
    }
}

#[derive(Clone)]
pub struct Entry {
    pub age: f64,
    pub since: f64,
    pub room: u32,
    pub class: u32,
    pub fetched_bump: bool,
    pub swapped: u32,
}

/// 2,000 units, by class and then by age. With inherit set, a replacement takes over its rivals' room.
#[derive(Default)]
pub struct Pool {
    pub e: Map<Id, Entry>,
    key: Map<u32, Id>,
    order: BTreeSet<(u32, u64, Id)>,
    units: [u32; 9],
    min_class: u32,
    pub shelf: Vec<(Id, f64)>,
    pub refused: Set<Id>,
    pub inherit: bool,
}
impl Pool {
    pub fn has(&self, id: Id) -> bool {
        self.e.contains_key(&id)
    }
    pub fn ids(&self) -> impl Iterator<Item = Id> + '_ {
        self.order.iter().map(|x| x.2)
    }
    pub fn ahead(&self, class: u32) -> u32 {
        self.units[class as usize..].iter().sum()
    }
    pub fn total(&self) -> u32 {
        self.units.iter().sum()
    }
    pub fn rivals(&self, l: &Ledger, id: Id) -> Vec<Id> {
        let mut r: Vec<Id> = l.at(id).keys.iter().filter_map(|k| self.key.get(k).copied()).collect();
        r.sort();
        r.dedup();
        r
    }
    fn room(&self, l: &Ledger, id: Id, riv: &[Id]) -> u32 {
        let u = l.at(id).u;
        if self.inherit { u.max(riv.iter().map(|r| self.e[r].room).sum()) } else { u }
    }
    pub fn admits(&self, l: &Ledger, id: Id) -> bool {
        if self.has(id) || self.refused.contains(&id) || !l.live(id) {
            return false;
        }
        let riv = self.rivals(l, id);
        let (room, fee) = (self.room(l, id, &riv), l.at(id).fee);
        let c = class(fee, room);
        if c == 0 || c < self.min_class || room > 64 {
            return false;
        }
        if riv.iter().any(|r| self.e[r].class >= c) || (!riv.is_empty() && fee < l.fees(&riv) + room) {
            return false;
        }
        self.ahead(c) + room <= 2000
    }
    pub fn remove(&mut self, l: &Ledger, id: Id) -> Option<Entry> {
        let e = self.e.remove(&id)?;
        for k in &l.at(id).keys {
            self.key.remove(k);
        }
        self.order.remove(&(8 - e.class, e.age.to_bits(), id));
        self.units[e.class as usize] -= e.room;
        Some(e)
    }
    /// Call after admits. Rivals leave, and then the newest bodies of the lowest class go to the shelf.
    pub fn admit(&mut self, l: &Ledger, id: Id, age: f64, now: f64, fetched: bool) {
        let riv = self.rivals(l, id);
        let room = self.room(l, id, &riv);
        let mut e = Entry { age, since: now, room, class: class(l.at(id).fee, room), fetched_bump: false, swapped: 0 };
        for r in riv {
            let old = self.remove(l, r).unwrap();
            e.fetched_bump |= old.fetched_bump || fetched;
            e.swapped = l.height;
        }
        for &k in &l.at(id).keys {
            self.key.insert(k, id);
        }
        self.order.insert((8 - e.class, age.to_bits(), id));
        self.units[e.class as usize] += room;
        self.e.insert(id, e);
        let full = self.total() > 2000;
        while self.total() > 2000 {
            let last = self.order.iter().next_back().unwrap().2;
            let old = self.remove(l, last).unwrap();
            self.min_class = self.min_class.max(old.class + 1);
            self.shelf.push((last, old.age));
        }
        while full && self.shelf.iter().map(|s| l.at(s.0).u).sum::<u32>() > 1000 {
            self.shelf.remove(0);
        }
    }
    /// At a new block: spent bodies leave, refusals lapse. Returns what left, and the shelf to be offered again.
    pub fn new_block(&mut self, l: &Ledger) -> (Vec<(Id, f64)>, Vec<(Id, f64)>) {
        let dead: Vec<Id> = self.ids().filter(|&i| !l.live(i)).collect();
        let gone = dead.into_iter().map(|i| (i, self.remove(l, i).unwrap().age)).collect();
        self.refused.clear();
        self.min_class = 0;
        let mut shelf = std::mem::take(&mut self.shelf);
        shelf.retain(|s| l.live(s.0));
        shelf.reverse();
        (gone, shelf)
    }
    /// The block that the pool's order gives, among the bodies that pass the test.
    pub fn template(&self, l: &Ledger, ok: impl Fn(Id) -> bool) -> Vec<Id> {
        let (mut room, mut out) = (ROOM, vec![]);
        for i in self.ids() {
            if l.at(i).u <= room && ok(i) {
                room -= l.at(i).u;
                out.push(i)
            }
        }
        out
    }
}

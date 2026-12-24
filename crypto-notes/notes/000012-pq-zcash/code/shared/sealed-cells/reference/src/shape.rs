//! Shapes (G.1).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Level { pub k: usize, pub d: usize, pub t: usize, pub g: usize }
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Pin { pub seeds: usize, pub threshold: usize, pub mm: usize }
/// The four numbers that describe a region: blocks b0..b1, s, and e if there is a product lane.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Region { pub b0: usize, pub b1: usize, pub s: usize, pub e: Option<usize> }
#[derive(Clone, Debug, PartialEq)]
pub struct Shape {
    pub nb: usize, pub rows: usize, pub lanes: usize, pub zk: bool, pub k: usize, pub dom: u64,
    pub levels: Vec<Level>, pub pin: Option<Pin>, pub region: Option<Region>,
}
pub fn log2_ceil(n: usize) -> usize { n.next_power_of_two().trailing_zeros() as usize }
impl Shape {
    pub fn parse(s: &str) -> Shape {
        let (s, dom) = s.split_once('@').map_or((s, 0), |(a, b)| (a, b.parse().unwrap()));
        let (s, pin) = s.split_once('/').map_or((s, None), |(a, b)| (a, Some(b)));
        let list = |s: &str| -> Vec<usize> { s.split(',').map(|x| x.parse().unwrap()).collect() };
        let a = list(s);
        assert!(a[4] == 8 * a[3] && a[5] == 1 && (a.len() - 7) % 4 == 0);
        Shape {
            nb: a[0], rows: a[1], lanes: a[2], zk: a[3] == 1, k: a[6], dom, region: None,
            levels: a[7..].chunks(4).map(|c| Level { k: c[0], d: c[1], t: c[2], g: c[3] }).collect(),
            pin: pin.map(list).map(|p| Pin { seeds: p[0], threshold: p[1], mm: p[2] }),
        }
    }
    pub fn with_region(mut self, r: Region) -> Shape { self.region = Some(r); self }
    pub fn last(&self) -> usize { self.levels.len() - 1 }
    pub fn k0(&self) -> usize { self.levels[0].k }
    pub fn wide(&self) -> bool { self.k0() == 7 }
    pub fn lo(&self) -> usize { 8 - self.k0() }
    pub fn ng(&self) -> usize { self.nb + 2 }
    pub fn m(&self, l: usize) -> usize { self.nb + 8 - self.levels[..=l].iter().map(|v| v.k).sum::<usize>() }
    /// D_l + 1
    pub fn dim(&self, l: usize) -> usize { self.k << (self.m(l) - self.m(self.last())) }
    pub fn points(&self, l: usize) -> usize { self.levels[l].t << self.levels[l].d }
    pub fn cap(&self) -> usize { self.dim(0) >> self.lo() }
    /// The first block after the zone.
    pub fn first_block(&self) -> usize { if self.zk { 256 >> self.lo() } else { 0 } }
    pub fn star_row(&self) -> usize { (166 >> self.lo()) + 1 }
    pub fn lane(&self) -> Option<usize> { self.region.and_then(|r| r.e) }
    /// Lengths of g1 and g2, and mp, for a pinned shape.
    pub fn pinned_sizes(&self) -> (usize, usize, usize) {
        let p = self.pin.unwrap();
        let (k1, k2) = (self.k + p.seeds - 1, self.k + (3 << p.mm) - 1);
        (k1, k2, self.m(self.last()).max(log2_ceil(k1.max(k2))))
    }
    /// The conditions of G.1 that fail, by name.
    pub fn violations(&self) -> Vec<&'static str> {
        let (k0, nb, j, zk) = (self.k0(), self.nb, self.last(), self.zk as usize);
        let mut bad = vec![];
        let mut need = |name, ok: bool| if !ok { bad.push(name) };
        need("k0", (3..=7).contains(&k0));
        need("wide", !self.wide() || !self.zk && self.region.is_none() && nb >= 12 && self.cap() % 2048 == 0 && self.points(0) <= 1 << 19
            && (6..=12).contains(&self.levels[0].d) && self.rows == 106);
        need("nb", 6.max(k0 + 1) <= nb && nb <= 19);
        need("lanes", (1..=2).contains(&self.lanes));
        need("rows", self.rows + 11 * zk < 128 && self.rows <= 1 << k0);
        need("folds", self.levels.iter().map(|v| v.k).sum::<usize>() <= nb + 8);
        need("k", 2 <= self.k && self.k <= 1 << self.m(j));
        need("dom", 0 < self.dom && self.dom < 256);
        for (l, v) in self.levels.iter().enumerate() {
            need("level", (l == 0 || v.k <= 5) && v.g <= 28 && (4..=24).contains(&v.d) && (2..=1024).contains(&v.t));
            need("points", self.dim(l) + 2 <= self.points(l) && self.points(l) < 1 << 28);
        }
        let t0 = self.levels[0].t;
        if self.zk {
            need("hiding", self.rows >= 16 && t0 <= 64 && self.levels.iter().all(|v| v.g <= 24) && nb + self.lanes + k0 <= 22);
            need("zone", self.dim(0) >= 256 && self.star_row() < self.rows);
        }
        if let Some(r) = self.region {
            need("region", r.b0 == self.first_block() + 1 && r.b1 < self.cap() && r.s == 6.max(log2_ceil(r.b1)) && r.s <= nb);
            need("region pads", !self.zk || 2 * (2 * nb + self.lanes + k0) + t0 <= 121);
            if let Some(e) = r.e { need("lane", (6..=20).contains(&e) && (!self.zk || k0 == 6 && self.rows >= 48)); }
        }
        if let Some(p) = self.pin {
            let mp = self.pinned_sizes().2;
            need("pin", j > 0 && p.threshold + 2 >= self.k + 3 * p.seeds && self.k % (1 << p.mm) == 0 && p.mm < self.m(j));
            need("pin sizes", mp <= self.m(j) + 1 && p.threshold.max(1 << mp) <= self.points(j));
        }
        bad
    }
}

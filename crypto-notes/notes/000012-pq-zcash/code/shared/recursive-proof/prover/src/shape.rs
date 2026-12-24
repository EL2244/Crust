//! The sizes of a proof (section 2 of the format), read from the words that the registry key hashes.
use crate::field::lg;
use crate::hash::{bytes_of, plain, Dg, FORMAT};

/// A level folds 2^k rows. It has s subtrees of height d, and after g bits of grinding is queried at t points.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Level {
    pub k: usize,
    pub d: usize,
    pub t: usize,
    pub g: usize,
    pub s: usize,
    pub draw: Draw,
}
/// How the points of a test are drawn.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Draw {
    /// one in each subtree
    Strata,
    /// freely within groups of 2^e subtrees
    Groups(usize),
    /// freely in one tree over all points, which no circuit verifies
    Tree,
}
impl Level {
    /// Points of the code.
    pub fn n(&self) -> usize {
        self.s << self.d
    }
    /// The height at which the tree stops: the nodes one below it are hashed into the root.
    pub fn height(&self) -> usize {
        if self.draw == Draw::Tree {
            lg(self.n())
        } else {
            self.d
        }
    }
    /// The free low bits of a point, and the value above them for point j.
    pub fn free(&self) -> usize {
        match self.draw {
            Draw::Strata => self.d,
            Draw::Groups(e) => self.d + e,
            Draw::Tree => self.height(),
        }
    }
    pub fn group(&self, j: usize) -> usize {
        match self.draw {
            Draw::Strata => j,
            Draw::Groups(e) => ((j + 1) * (self.s >> e) - 1) / self.t,
            Draw::Tree => 0,
        }
    }
    /// Challenge words that hold the grinding bits and the points.
    pub fn coins(&self) -> usize {
        if self.draw == Draw::Tree {
            1 + self.t
        } else {
            (self.g + self.t * self.free()).div_ceil(64)
        }
    }
    /// The points, from those words.
    pub fn points(&self, c: &[u64]) -> Vec<u64> {
        let (f, bit) = (self.free(), |i: usize| c[i / 64] >> (i % 64) & 1);
        let point = |j: usize| match self.draw {
            Draw::Tree => (c[1 + j] as u128 * self.n() as u128 >> 64) as u64,
            _ => (0..f).fold((self.group(j) as u64) << f, |s, i| s | bit(self.g + j * f + i) << i),
        };
        (0..self.t).map(point).collect()
    }
    /// Digests in a proof that are sent once for all points, and digests sent with each point.
    pub fn digests(&self) -> (usize, usize) {
        match self.draw {
            Draw::Groups(_) => (2 * self.s, self.d - 1),
            _ => (0, self.height()),
        }
    }
}
/// Step H: level 0 has rows of length k0, and its fold is handed down as one row of words after lm sum rounds. What
/// follows is step L if the shape has a Pin (rho is then the number of values that name the table), or else step H
/// again, with lm2 rounds.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Row {
    pub k0: usize,
    pub lm: usize,
    pub lm2: usize,
}
/// The polynomial-multiplier test at the last level: rho = r + 1 pairs of seeds, threshold a, and a last fold by 2^mm.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Pin {
    pub rho: usize,
    pub a: usize,
    pub mm: usize,
}
/// Where a region lies. One copy takes the blocks base..end, below 2^s, and has 2^e product equations. There are 2^kc copies:
/// block u of copy n is block 2^kc u + n of the table. The matrices of one copy make the further table with this number.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Ring {
    pub base: usize,
    pub end: usize,
    pub s: usize,
    pub e: usize,
    pub kc: usize,
    pub table: usize,
}
impl Ring {
    /// Whether the region has a product lane. One without (e = 0) has its copies on the high bits of the block index instead:
    /// block u of copy n is block 2^s n + u, and the circuit's digest covers the region.
    pub fn lane(&self) -> bool {
        self.e > 0
    }
    /// The block of the table that holds block u of copy n.
    pub fn block(&self, u: usize, n: usize) -> usize {
        if self.lane() {
            u << self.kc | n
        } else {
            n << self.s | u
        }
    }
    /// Whether a block of the table belongs to the region.
    pub fn owns(&self, b: usize) -> bool {
        let u = if self.lane() { b >> self.kc } else { b & ((1 << self.s) - 1) };
        (self.base..self.end).contains(&u)
    }
    /// The copies that lie within the first cap blocks.
    pub fn copies(&self, cap: usize) -> usize {
        if self.lane() {
            1 << self.kc
        } else {
            cap >> self.s
        }
    }
    /// Bits of a row index of the table, beyond the lane.
    pub fn nr(&self) -> usize {
        (8 + self.s).max(self.e + 2)
    }
    /// Index bits of the table: two lanes, row, block, word and matrix.
    pub fn bits(&self) -> usize {
        22 + self.nr() + self.s
    }
}
#[derive(Clone, Debug, PartialEq)]
pub struct Shape {
    /// 2^nb blocks
    pub nb: usize,
    pub rows: usize,
    /// hides its witness
    pub zk: bool,
    /// salt words in a column
    pub ns: usize,
    /// the length k of the rows of the last level
    pub nfin: usize,
    pub tag: u64,
    pub lv: Vec<Level>,
    pub pin: Option<Pin>,
    /// leaves without the index word, and short accumulator challenges
    pub compact: bool,
    /// two words of salt in the second hash step, for unmasked proofs that stay on the machine
    pub salted: bool,
    pub row: Option<Row>,
    pub ring: Option<Ring>,
    /// bits ground in each round of a row fold
    pub gf: usize,
    /// hashes by plain calls, each under a constant prefix, in place of keyed calls
    pub plain: bool,
}
/// The four ways to size the levels: with the polynomial-multiplier test at the last level, or with the last row in
/// the clear and queries counted at the Johnson radius, the cube-root radius or by unique decoding.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Variant {
    Seeded,
    Johnson,
    CubeRoot,
    Unique,
}
impl Variant {
    pub fn named(s: &str) -> Option<Variant> {
        use Variant::*;
        [("seeded", Seeded), ("johnson", Johnson), ("cube", CubeRoot), ("unique", Unique)]
            .iter()
            .find(|x| x.0 == s.trim_end_matches("-root"))
            .map(|x| x.1)
    }
}
impl Shape {
    pub fn from_words(e: &[u64]) -> Shape {
        let u = |i: usize| e[i] as usize;
        let (n, pinned) = (u(7), e[3] >> 1 & 1 == 1);
        let [compact, salted, drawn, row] = [2, 3, 4, 5].map(|i| e[3] >> i & 1 == 1);
        let at = 8 + 4 * n + 3 * pinned as usize;
        let len = at + 2 * n * drawn as usize + 5 * row as usize;
        let plain = e.len() == len + 2 && e[len..] == [FORMAT, 256];
        assert!(e[2] == 1 && e[5] & 255 == 1 && (plain || e.len() == len), "not a shape");
        let level = |l: usize| {
            let (s, draw) = match drawn.then(|| (u(at + 2 * l), u(at + 2 * l + 1))) {
                None => (u(10 + 4 * l), Draw::Strata),
                Some((s, 64)) => (s, Draw::Tree),
                Some((s, e)) => (s, Draw::Groups(e)),
            };
            Level { k: u(8 + 4 * l), d: u(9 + 4 * l), t: u(10 + 4 * l), g: u(11 + 4 * l), s, draw }
        };
        let lv = (0..n).map(level).collect();
        let pin = pinned.then(|| Pin { rho: u(8 + 4 * n), a: u(9 + 4 * n), mm: u(10 + 4 * n) });
        let row = row.then(|| Row { k0: u(len - 5), lm: u(len - 4), lm2: u(len - 3) });
        let (nfin, tag, gf) = (u(6) & 0xffff_ffff, e[6] >> 32, u(5) >> 8);
        Shape {
            nb: u(0),
            rows: u(1),
            zk: e[3] & 1 == 1,
            ns: u(4),
            nfin,
            tag,
            lv,
            pin,
            compact,
            salted,
            row,
            ring: None,
            gf,
            plain,
        }
    }
    /// A shape as the files shapes.txt write it, and its padded length in bytes if it has one.
    pub fn parse(s: &str, tag: u64, salted: bool) -> (Shape, Option<usize>) {
        let (cap, s) = s.split_once('=').map_or((None, s), |(c, s)| (c.parse().ok(), s));
        let s = s.strip_prefix("3:").unwrap_or(s);
        let part = |mark: char| {
            let from = if mark == ' ' { s } else { s.split_once(mark)?.1 };
            let end = from.find(|c: char| !c.is_ascii_digit() && c != ',').unwrap_or(from.len());
            Some(from[..end].split(',').map(|x| x.parse().unwrap()).collect::<Vec<u64>>())
        };
        let (a, pin, strata, groups, row) = (part(' ').unwrap(), part('/'), part('~'), part('!'), part('%'));
        assert!(row.is_none() || pin.as_ref().map_or(4, |p| p.len()) == 4, "the tail HA is not built");
        let flags = [a[3] == 1, pin.is_some(), s.contains('^'), salted, strata.is_some(), row.is_some()];
        let mut e = [&a[..7], &[(a.len() as u64 - 7) / 4], &a[7..], pin.as_ref().map_or(&[], |p| &p[..3])].concat();
        (e[3], e[6]) = (flags.iter().rev().fold(0, |f, &b| 2 * f + b as u64), e[6] | tag << 32);
        for (l, &s) in strata.iter().flatten().enumerate() {
            e.extend([s, groups.as_ref().map_or(64, |g| g[l])]);
        }
        e.extend(row.iter().flat_map(|r| [r[0], r[1], r.get(2).copied().unwrap_or(0), 5, 4]));
        (Shape::from_words(&e), cap)
    }
    pub fn words_hashed(&self) -> Vec<u64> {
        let drawn = self.lv[0].draw != Draw::Strata;
        let flags = [self.zk, self.pin.is_some(), self.compact, self.salted, drawn, self.row.is_some()];
        let flags = flags.iter().rev().fold(0, |f, &b| 2 * f + b as usize);
        let (gf, k) = (1 + 256 * self.gf, self.nfin + ((self.tag as usize) << 32));
        let mut v = vec![self.nb, self.rows, 1, flags, self.ns, gf, k, self.lv.len()];
        v.extend(self.lv.iter().flat_map(|l| [l.k, l.d, l.t, l.g]));
        v.extend(self.pin.iter().flat_map(|p| [p.rho, p.a, p.mm]));
        v.extend(self.lv.iter().filter(|_| drawn).flat_map(|l| [l.s, if let Draw::Groups(e) = l.draw { e } else { 64 }]));
        v.extend(self.row.iter().flat_map(|r| [r.k0, r.lm, r.lm2, 5, 4]));
        v.extend(self.ring.iter().filter(|r| r.lane()).flat_map(|r| [r.base, r.end, r.s, r.e, r.kc, r.table]));
        if self.plain {
            // the format constant and the width of a digest
            v.extend([FORMAT as usize, 256]);
        }
        v.iter().map(|&x| x as u64).collect()
    }
    /// The same sizes on plain calls: for trees of strata, with leaves that fit one chunk, and proofs in the long form.
    pub fn on_plain_calls(&self) -> Shape {
        let fits = |(l, v): (usize, &Level)| v.draw == Draw::Strata && v.d > 1 && self.leaf(l) <= 120;
        assert!(self.lv.iter().enumerate().all(fits) && self.ring.is_none());
        Shape { plain: true, ..self.clone() }
    }
    /// The digest that the prefixes of plain calls hold.
    pub fn digest(&self) -> Dg {
        plain(bytes_of(&self.words_hashed()))
    }
    pub fn pool() -> Shape {
        Shape::from_words(&[12, 52, 1, 3, 8, 1, 1 << 32 | 496, 2, 6, 13, 48, 21, 5, 13, 16, 16, 102, 862, 4])
    }
    pub fn seal() -> Shape {
        Shape::from_words(&[11, 52, 1, 2, 0, 1, 3 << 32 | 496, 2, 6, 14, 36, 21, 4, 14, 14, 20, 113, 895, 4])
    }
    pub fn big() -> Shape {
        Shape::from_words(&[17, 106, 1, 2, 0, 1, 2 << 32 | 960, 3, 7, 11, 237, 16, 4, 10, 91, 14, 4, 9, 32, 14, 98, 1252, 5])
    }
    pub fn mid() -> Shape {
        Shape::from_words(&[14, 106, 1, 2, 0, 1, 4 << 32 | 640, 2, 7, 12, 63, 17, 5, 11, 21, 16, 99, 935, 5])
    }
    /// Pool, Seal, Big and Mid.
    pub fn variant(v: Variant) -> [Shape; 4] {
        let w: [&[u64]; 4] = match v {
            Variant::Seeded => return [Shape::pool(), Shape::seal(), Shape::big(), Shape::mid()],
            Variant::Johnson => [
                &[13, 52, 1, 1, 8, 1, 1 << 32 | 168, 3, 6, 13, 55, 19, 4, 12, 35, 19, 3, 12, 26, 17],
                &[12, 50, 1, 0, 0, 4097, 3 << 32 | 167, 3, 6, 17, 27, 22, 3, 16, 23, 18, 3, 15, 19, 22],
                &[18, 106, 1, 0, 0, 1, 2 << 32 | 640, 3, 7, 12, 204, 18, 5, 10, 81, 16, 4, 9, 46, 16],
                &[14, 106, 1, 0, 0, 1, 4 << 32 | 640, 2, 7, 11, 81, 17, 5, 10, 40, 16],
            ],
            Variant::CubeRoot => [
                &[13, 52, 1, 1, 8, 1, 1 << 32 | 206, 3, 6, 14, 63, 21, 4, 13, 44, 18, 3, 13, 33, 18],
                &[12, 50, 1, 0, 0, 1, 3 << 32 | 204, 3, 6, 14, 55, 21, 3, 12, 49, 19, 3, 12, 36, 18],
                &[17, 106, 1, 0, 0, 1, 2 << 32 | 400, 3, 7, 11, 252, 20, 4, 13, 64, 18, 5, 11, 44, 18],
                &[14, 106, 1, 0, 0, 1, 4 << 32 | 640, 2, 7, 10, 128, 18, 5, 10, 55, 14],
            ],
            Variant::Unique => [
                &[14, 52, 1, 1, 8, 1, 1 << 32 | 405, 3, 6, 11, 145, 21, 4, 9, 122, 19, 3, 5, 131, 19],
                &[13, 50, 1, 0, 0, 1, 3 << 32 | 401, 3, 6, 12, 118, 23, 3, 9, 119, 22, 3, 5, 130, 20],
                &[17, 106, 1, 0, 0, 1, 2 << 32 | 424, 3, 7, 11, 239, 20, 5, 9, 131, 20, 4, 5, 132, 19],
                &[14, 106, 1, 0, 0, 1, 4 << 32 | 384, 3, 7, 10, 148, 17, 4, 7, 135, 14, 2, 4, 151, 14],
            ],
        };
        w.map(Shape::from_words)
    }
    /// Shapes that fold 128 rows use the wide block and the wide zero check.
    pub fn wide(&self) -> bool {
        self.lv[0].k == 7
    }
    pub fn k0(&self) -> usize {
        self.lv[0].k
    }
    /// The low bits of a word's index, which are part of its position in a row.
    pub fn lo(&self) -> usize {
        8 - self.k0()
    }
    /// Committed words of a block.
    pub fn words(&self) -> usize {
        self.rows << self.lo()
    }
    /// Words from one block of a table to the next.
    pub fn stride(&self) -> usize {
        self.words().next_multiple_of(8)
    }
    /// Blocks of the mask zone; this is also the block with the public words. More than 63 queries need a larger zone.
    pub fn zb(&self) -> usize {
        if self.zk {
            (if self.lv[0].t > 63 { 512 } else { 256 }) >> self.lo()
        } else {
            0
        }
    }
    /// The column of the constant 1.
    pub fn one(&self) -> u32 {
        (self.zb() * 256 + 168) as u32
    }
    /// Bits of a row index of the glue matrices.
    pub fn ng(&self) -> usize {
        self.nb + 2
    }
    pub fn last(&self) -> usize {
        self.lv.len() - 1
    }
    /// m_l: bits of a position after the fold of level l
    pub fn m(&self, l: usize) -> usize {
        if l > 0 && self.row.is_some() {
            return lg(self.nfin);
        }
        self.nb + 8 - self.lv[..=l].iter().map(|x| x.k).sum::<usize>()
    }
    /// k_l: the dimension of the code of level l
    pub fn dim(&self, l: usize) -> usize {
        if let Some(r) = self.row {
            return if l == 0 { r.k0 } else { self.nfin };
        }
        self.nfin << (self.m(l) - self.m(self.last()))
    }
    /// Blocks under the commitment, the zone included.
    pub fn cap(&self) -> usize {
        self.dim(0) >> self.lo()
    }
    /// Words of a column of level l, without salt.
    pub fn width(&self, l: usize) -> usize {
        if l == 0 {
            self.rows + 3 * self.zk as usize
        } else if self.row.is_some() {
            1 << self.lv[l].k
        } else {
            3 << self.lv[l].k
        }
    }
    /// Words of a leaf of level l, without the index.
    pub fn leaf(&self, l: usize) -> usize {
        self.width(l) + if l == 0 { self.ns } else { 0 }
    }
    /// Words sent with the first root: those that define the matrix T, or the salt.
    pub fn nkey(&self) -> usize {
        if self.ns == 0 {
            2 * self.salted as usize
        } else {
            self.width(0) + self.ns - 1
        }
    }
    pub fn pinned(&self, l: usize) -> Option<Pin> {
        self.pin.filter(|_| l == self.last())
    }
    /// The lengths of g and of g_2.
    pub fn k1(&self) -> usize {
        self.nfin + self.pin.unwrap().rho - 1
    }
    pub fn k2(&self) -> usize {
        self.nfin + (3 << self.pin.unwrap().mm) - 1
    }
    /// m': bits of an index into g and g_2
    pub fn mp(&self) -> usize {
        lg(self.k1().max(self.k2())).max(self.m(self.last()))
    }
}

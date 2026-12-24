//! Size parameters, the options D1 to D5 and L, the places in the zone, and round errors.
pub use prover::circuit::Level;
use prover::circuit::Shape as Base;
use prover::hash::*;

/// The pinned last level: rho seed pairs, threshold a, and mm plain rounds before h is sent.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Pin {
    pub rho: usize,
    pub a: usize,
    pub mm: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Default)]
pub struct Options {
    /// D1: calls that derive challenges give eight words
    pub whole_output: bool,
    /// D2: sealed leaves in place of coset-coded ones
    pub sealed: bool,
    /// D3: no sumcheck rounds over the bits of a word
    pub no_bit_rounds: bool,
    /// D4: two-child top nodes carry the chain of roots
    pub chained: bool,
    /// variant L: the layered block (implies D1 to D4)
    pub layered: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Shape {
    pub opt: Options,
    pub nb: usize,
    /// words of a block that are committed
    pub words: usize,
    pub lanes: usize,
    pub zk: bool,
    pub bin: bool,
    pub nfin: usize,
    pub dom: u64,
    pub lv: Vec<Level>,
    pub pin: Option<Pin>,
}

pub fn lg(n: usize) -> usize {
    n.next_power_of_two().trailing_zeros() as usize
}
/// log2 of a binomial coefficient
fn log_binomial(n: usize, k: usize) -> f64 {
    // log n! from a table of sums, and by Stirling's series beyond it
    static SMALL: std::sync::OnceLock<Vec<f64>> = std::sync::OnceLock::new();
    let small = SMALL.get_or_init(|| {
        (0..4096)
            .scan(0., |s, i| {
                *s += (i.max(1) as f64).ln();
                Some(*s)
            })
            .collect()
    });
    let factorial = |n: usize| {
        small.get(n).copied().unwrap_or_else(|| {
            let x = n as f64;
            x * x.ln() - x + 0.5 * (std::f64::consts::TAU * x).ln() + 1. / (12. * x)
        })
    };
    (factorial(n) - factorial(k) - factorial(n - k)) / std::f64::consts::LN_2
}

/// Words of salt in a hiding leaf, and words of the key (a, b) of a sealed one.
pub const SALT: usize = 8;
pub const SEAL_KEY: usize = 15;

impl Shape {
    /// OPTIONS:nb,rows,lanes,zk,salt,bin,nfin,(k,d,t,grind)*[/rho,a,mm][@dom].
    /// OPTIONS is B (none), F (D1 to D4), L, or some of the digits 1 to 4. The rest is the baseline's format,
    /// except that for L the second number counts the words of a block.
    pub fn parse(s: &str) -> Shape {
        let (o, s) = s.split_once(':').unwrap();
        let (s, dom) = s.split_once('@').map_or((s, 0), |x| (x.0, x.1.parse().unwrap()));
        let (s, pin) = s.split_once('/').map_or((s, None), |x| (x.0, Some(x.1)));
        let num = |s: &str| -> Vec<usize> { s.split(',').map(|x| x.parse().unwrap()).collect() };
        let a = num(s);
        let has = |c: char| o.contains(c) || o == "F" || o == "L";
        let opt = Options { whole_output: has('1'), sealed: has('2'), no_bit_rounds: has('3'), chained: has('4'), layered: o == "L" };
        assert!(a[4] == SALT * a[3] && a[5] < 2);
        let lv: Vec<Level> = a[7..].chunks(4).map(|c| Level { k: c[0], d: c[1], t: c[2], g: c[3] as u32 }).collect();
        let words = if opt.layered { a[1] } else { a[1] << (8 - lv[0].k) };
        let pin = pin.map(num).map(|p| Pin { rho: p[0], a: p[1], mm: p[2] });
        Shape { opt, nb: a[0], words, lanes: a[2], zk: a[3] == 1, bin: a[5] == 1, nfin: a[6], dom, lv, pin }
    }
    pub fn is_baseline(&self) -> bool {
        self.opt == Options::default() && self.pin.is_none()
    }

    // The table. A word has the index (word in its block, block); k0 consecutive bits of it name the row.
    /// bits of a word's index within its block
    pub fn wb(&self) -> usize {
        if self.opt.layered {
            7
        } else {
            8
        }
    }
    pub fn k0(&self) -> usize {
        self.lv[0].k
    }
    /// bits of the word index below the row
    pub fn lo(&self) -> usize {
        self.wb().saturating_sub(self.k0())
    }
    /// bits of the block number within the row
    pub fn xb(&self) -> usize {
        self.k0().saturating_sub(self.wb())
    }
    pub fn stride(&self) -> usize {
        (self.words + 7) & !7
    }
    /// the rows that are committed, in the order of a leaf
    pub fn rows(&self) -> Vec<usize> {
        (0..1 << self.xb()).flat_map(|b| (0..self.words >> self.lo()).map(move |j| b << self.wb() | j)).collect()
    }
    pub fn nrows(&self) -> usize {
        self.words >> self.lo() << self.xb()
    }
    /// (block, word) at a row and a position
    #[inline(always)]
    pub fn place(&self, row: usize, p: usize) -> (usize, usize) {
        let (lo, wb) = (self.lo(), self.wb());
        let i = (p & ((1 << lo) - 1)) | row << lo | (p >> lo) << (lo + self.k0());
        (i >> wb, i & ((1 << wb) - 1))
    }
    /// log length of the message of the level-l code
    pub fn m(&self, l: usize) -> usize {
        self.nb + self.wb() - self.lv[..=l].iter().map(|x| x.k).sum::<usize>()
    }
    pub fn last(&self) -> usize {
        self.lv.len() - 1
    }
    /// dimension of the level-l code
    pub fn dim(&self, l: usize) -> usize {
        self.nfin << (self.m(l) - self.m(self.last()))
    }
    /// blocks in use, the zone included
    pub fn cap(&self) -> usize {
        self.dim(0) >> self.lo() << self.xb()
    }
    /// log of the entries of a lane
    pub fn ng(&self) -> usize {
        self.nb + 2 + self.opt.layered as usize
    }

    // The zone.
    pub fn zone_bits(&self) -> usize {
        if self.opt.layered {
            6 + self.xb()
        } else {
            self.k0()
        }
    }
    /// blocks of the zone
    pub fn zb(&self) -> usize {
        (self.zk as usize) << self.zone_bits()
    }
    /// log of the positions of the zone
    pub fn zone_positions(&self) -> usize {
        self.zone_bits() + self.lo() - self.xb()
    }
    /// (log of the number of mask blocks, first mask block)
    pub fn mask(&self) -> (usize, usize) {
        if self.opt.layered {
            (3, self.zb() - 8)
        } else {
            (self.k0() - 3, self.zb() / 4)
        }
    }
    /// pads that variant L takes from cells
    pub fn cell_pads(&self) -> usize {
        2 * (self.nb + 12) + 6 + 2 * self.lanes + 3 * (2 * self.nb + 40) + 15
    }
    /// first block with cells; pad p is word p mod 64 of the blocks first + 3 (p / 64) + 0, 1, 2
    pub fn first_cell(&self) -> usize {
        (self.zb() - 8 - 3 * self.cell_pads().div_ceil(64)) >> self.xb() << self.xb()
    }
    /// first column with cells, which holds the star words
    pub fn star_column(&self) -> usize {
        self.first_cell() >> self.xb() << self.lo()
    }
    /// first of the 2 k0 columns whose entries of G are the pads of step 8
    pub fn first_pad_column(&self) -> usize {
        self.star_column() - 2 * self.k0()
    }

    // The pinned level.
    pub fn pinned(&self, l: usize) -> Option<Pin> {
        self.pin.filter(|_| l == self.last())
    }
    /// the extra row U_0
    pub fn has_u0(&self) -> bool {
        self.zk && self.pinned(0).is_some()
    }
    /// rows over K under the pin
    pub fn pw(&self) -> usize {
        if self.last() == 0 {
            self.nrows() + 3 * self.zk as usize
        } else {
            3 << self.lv[self.last()].k
        }
    }
    /// words of g and of g2, and the log size of their index space
    pub fn len_g(&self) -> usize {
        self.nfin + self.pin.unwrap().rho - 1
    }
    pub fn len_g2(&self) -> usize {
        self.nfin + (3 << self.pin.unwrap().mm) - 1
    }
    pub fn mp(&self) -> usize {
        lg(self.len_g().max(self.len_g2())).max(self.m(self.last()))
    }

    // Leaves and trees.
    /// words of data in a leaf
    pub fn leaf_words(&self, l: usize) -> usize {
        if l == 0 {
            self.nrows() + 3 * self.zk as usize + self.has_u0() as usize
        } else {
            3 << self.lv[l].k
        }
    }
    /// words sent with the first root
    pub fn key_words(&self) -> usize {
        match (self.zk, self.opt.sealed) {
            (false, _) => 0,
            (true, true) => SEAL_KEY,
            (true, false) => self.leaf_words(0) + SALT - 1,
        }
    }
    pub fn chained(&self, l: usize) -> bool {
        self.opt.chained && (self.bin || self.lv[l].d % 3 != 0)
    }

    /// The baseline's shape, in which the circuit builder lays out its words. For L it is a layout of plain
    /// blocks with no zone, which circuit.rs moves to the places of the layered block.
    pub fn builder(&self) -> Base {
        if self.opt.layered {
            let lv = vec![Level { k: 8, d: 0, t: 0, g: 0 }];
            return Base {
                nb: self.nb + 1,
                rows: self.words + 122,
                lanes: self.lanes,
                zk: false,
                ns: 0,
                bin: 0,
                nfin: self.cap() - self.zb(),
                dom: 0,
                lv,
            };
        }
        Base {
            nb: self.nb,
            rows: self.nrows(),
            lanes: self.lanes,
            zk: self.zk,
            ns: SALT * self.zk as usize,
            bin: self.bin as usize,
            nfin: self.nfin,
            dom: self.dom,
            lv: self.lv.clone(),
        }
    }
    pub fn encode(&self) -> Vec<u64> {
        let (o, p) = (self.opt, self.pin.unwrap_or(Pin { rho: 0, a: 0, mm: 0 }));
        let flags = [o.whole_output, o.sealed, o.no_bit_rounds, o.chained, o.layered].iter().rev().fold(0, |s, b| 2 * s + *b as usize);
        let head = [
            flags,
            self.nb,
            self.words,
            self.lanes,
            self.zk as usize,
            self.bin as usize,
            self.nfin,
            self.dom as usize,
            p.rho,
            p.a,
            p.mm,
            self.lv.len(),
        ];
        head.into_iter().chain(self.lv.iter().flat_map(|l| [l.k, l.d, l.t, l.g as usize])).map(|x| x as u64).collect()
    }
    /// The shape's identifier, in every tweak of a proof. A registry checks that distinct shapes have distinct ones.
    pub fn sid(&self) -> u64 {
        if self.dom > 0 || self.is_baseline() {
            return if self.dom > 0 { self.dom << 32 } else { self.builder().sid() };
        }
        let s =
            self.encode().chunks(8).fold([0; 4], |s, c| h(tweak(T_TR, 13, 1, 0), &s, &std::array::from_fn(|i| *c.get(i).unwrap_or(&0))));
        (s[0] & 255) << 32
    }

    /// Side conditions of the theorems, the level of security aside.
    pub fn check(&self) {
        let (k0, last) = (self.k0(), self.last());
        assert!(self.lv.iter().map(|v| v.k).sum::<usize>() <= self.nb + self.wb() && self.nfin <= 1 << self.m(last) && self.dom < 128);
        assert!(self.words % (1 << self.lo()) == 0 && self.dim(0) % (1 << self.lo()) == 0 && self.cap() > self.zb());
        // a tweak has four bits for the level and ten for the squeeze counter
        assert!(last < 13 && self.pin.is_none_or(|p| (1..=1024).contains(&p.rho)));
        for (l, v) in self.lv.iter().enumerate() {
            assert!(
                (4..=24).contains(&v.d)
                    && (2..=1024).contains(&v.t)
                    && v.g <= 28
                    && v.t << v.d < 1 << 28
                    && v.t << v.d >= self.dim(l) + 2
                    && (l == 0 || (1..=6).contains(&v.k))
            );
        }
        if self.opt.layered {
            assert!(
                (5..=9).contains(&k0) && (73..=128).contains(&self.words) && (8..=15).contains(&self.nb) && (1..=2).contains(&self.lanes)
            );
            assert!(!self.zk || k0 >= 6 && self.lv[0].t <= self.first_pad_column() && self.lv.iter().all(|v| v.g <= 24));
        } else {
            self.builder().check();
        }
        if let Some(p) = self.pin {
            let (k, r, n) = (self.nfin, p.rho - 1, self.lv[last].t << self.lv[last].d);
            assert!(k + 3 * r + 1 <= p.a && p.a <= n && p.mm >= 1 && k % (1 << p.mm) == 0 && self.m(last) > p.mm);
            assert!(self.mp() <= self.m(last) + 1 && (!self.has_u0() || self.len_g() <= 1 << self.m(0)) && self.m(last) >= self.lo());
            assert!(!self.zk || self.m(0) >= self.zone_positions() && (self.opt.sealed || last > 0));
        }
    }

    /// Errors in bits of (the seeds, zeta, the queries) at the pinned level: Theorem A.
    pub fn pin_bits(&self) -> Option<[f64; 3]> {
        let (p, v) = (self.pin?, self.lv[self.last()]);
        let (k, r, n) = (self.nfin, p.rho - 1, v.t << v.d);
        let theta = (p.a.max(self.len_g2() + r) - 1) as f64;
        let seeds = p.rho as f64 * (64. - (self.pw() as f64).log2()) + log_binomial(p.a - p.rho, k + r) - log_binomial(n, k + 2 * r + 1);
        let queries = v.g as f64 - ((theta / n as f64).powi(v.t as i32) + v.t as f64 * 2f64.powi(-192)).log2();
        Some([seeds, 192. - ((r + (k >> p.mm)) as f64).log2() - 1e-9, queries])
    }
    /// Bits of an unpinned level, as the baseline counts them: queries, folds, the ring switch and the sample.
    /// The term for the ring switch, L_0 2^31 / q, is above every error of Theorem B.
    pub fn johnson_bits(&self, l: usize) -> f64 {
        let v = self.lv[l];
        let (n, d) = ((v.t << v.d) as f64, self.dim(l) as f64 - 1.);
        let at = |m: f64| {
            let a = ((d / n).sqrt() * (1. + 0.5 / m) * n).ceil();
            let list = n * (a - d) / (a * a - n * d);
            let other = if l == 0 { list * 2f64.powi(31) } else { list * list * (1u64 << self.m(l - 1)) as f64 };
            let algebra = 192. - (8. / 3. * n * (m + 0.5).powi(3) / (d / n) + other).log2();
            (v.g as f64 - v.t as f64 * ((a - 1.) / n).log2()).min(algebra)
        };
        (2..=10).map(|e| at((1 << e) as f64)).fold(0., f64::max)
    }
    /// The least round error, in bits.
    pub fn bits(&self) -> f64 {
        let level =
            |l| if self.pinned(l).is_some() { self.pin_bits().unwrap().into_iter().fold(161., f64::min) } else { self.johnson_bits(l) };
        (0..self.lv.len()).map(level).fold(1e9, f64::min)
    }

    /// Least and greatest length of a proof in words. A lower three-child node omits a digest a quarter of the time.
    pub fn proof_words(&self) -> (usize, usize) {
        let (nb, ln, zk) = (self.nb, self.lanes, self.zk as usize);
        let front = if self.opt.layered {
            2 * (nb + 12) + 4 + 2 * ln + 3 * (2 * nb + 38 + 2 * zk) + 14
        } else {
            63 + 2 * (nb + 8) + 4 + 2 * ln + if self.opt.no_bit_rounds { 16 } else { 28 }
        };
        let mut n = 4 + self.key_words() + 3 * (front + 64 + 2 * self.k0() + 5 * zk);
        let mut extra = 0;
        if self.pinned(0).is_some() {
            n += self.len_g();
        }
        for (l, v) in self.lv.iter().enumerate() {
            n += 1 + v.t * (self.leaf_words(l) + SALT * (l == 0) as usize * zk + 4 * v.d);
            extra += if self.bin { 0 } else { 4 * (v.d / 3) * v.t };
            n += if l < self.last() {
                4 + 6 * self.lv[l + 1].k + if self.pinned(l + 1).is_some() { self.len_g() } else { 3 }
            } else if let Some(p) = self.pin {
                3 * (self.nfin >> p.mm) + self.len_g2() + 6 * (lg(self.pw()) + self.mp())
            } else {
                3 * self.nfin + 6 * self.m(l)
            };
        }
        (n, n + extra)
    }
    /// Hash calls of the verifier.
    pub fn verifier_calls(&self) -> usize {
        let (nb, zk) = (self.nb, self.zk as usize);
        let absorb = |words: usize| words.div_ceil(8);
        // further output blocks for n challenge words
        let squeeze = |n: usize| if self.opt.whole_output { (n - 4).div_ceil(8) } else { (n - 4).div_ceil(4) };
        let step4 = absorb(3 * (4 + 2 * self.lanes));
        let front =
            if self.opt.layered { nb + 12 + 3 * (nb + 25 + zk) + 7 } else { 24 + nb + 8 + if self.opt.no_bit_rounds { 8 } else { 14 } };
        let mut n = 1 + absorb(4 + self.key_words()) + front + step4 + 25 + self.k0() + 3 * zk;
        if let Some(p) = self.pinned(0) {
            n += squeeze(2 * p.rho) + absorb(self.len_g());
        }
        for (l, v) in self.lv.iter().enumerate() {
            let salted = (l == 0) as usize * zk;
            let leaf = if self.opt.sealed { (self.leaf_words(l) + 3) / 8 + salted } else { (self.leaf_words(l) + SALT * salted + 3) / 8 };
            let path = if self.bin { v.d } else { 2 * (v.d / 3) + v.d % 3 };
            n += v.t * (leaf + path) + if self.chained(l) { 0 } else { v.t / 2 } + squeeze((v.g as usize + v.t * v.d).div_ceil(64) + 3);
            n += if l < self.last() {
                1 + self.lv[l + 1].k + self.pinned(l + 1).map_or(1, |p| squeeze(2 * p.rho) + self.len_g() / 8 + 1)
            } else if let Some(p) = self.pin {
                absorb(3 * (self.nfin >> p.mm)) + self.len_g2() / 8 + 1 + lg(self.pw()) + self.mp()
            } else {
                3 * self.nfin / 8 + 1 + self.m(l)
            };
        }
        n
    }
    /// Those of the verifier's calls that use the four words cur: Merkle nodes and whole output blocks. In the others cur is free for other use.
    pub fn calls_with_cur(&self) -> usize {
        let whole = |n: usize| if self.opt.whole_output { (n - 1) / 8 } else { 0 };
        let level =
            |v: &Level| v.t * if self.bin { v.d } else { 2 * (v.d / 3) + v.d % 3 } + whole((v.g as usize + v.t * v.d).div_ceil(64) + 3);
        self.lv.iter().map(level).sum::<usize>() + self.pin.map_or(0, |p| whole(2 * p.rho))
    }
    pub fn mean_bytes(&self) -> f64 {
        let (a, b) = self.proof_words();
        8. * (a as f64 + 0.75 * (b - a) as f64)
    }
}

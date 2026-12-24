//! Profiles: the constants of a key, and what follows from them.
use mldsa::Q;
use seed_engine::Set;
use seed_engine::keys::Long;
use seed_engine::keys::Terms;
use seed_engine::program::members;
use seed_engine::small::Small;

/// G = 2 gamma_2.
pub const G: i64 = 523776;
/// beta.
pub const BETA: i64 = 196;
/// B = gamma_1 - beta - 1.
pub const BOUND: i64 = 524091;
/// The version of the programs, which each kid names through the profile.
const VERSION: u8 = 1;
/// Places of a nonce.
pub const NONCE: usize = 1280;
/// Places of a core.
pub const CORE: usize = 1536;
/// The most attempts of a batch.
pub const MOST_ATTEMPTS: usize = 64;
// The index of an attempt and the count of attempts take one byte.
const _: () = assert!(MOST_ATTEMPTS <= 255);

/// The two signers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    /// The difference opens whole and masks lie in proved ranges. The proof leaves the hash alone.
    Exact,
    /// The difference opens in cells and masks are private. The proof programs the hash.
    Coarse,
}

/// The constants of a key. f + 1 holders sign, and 2f + 1 prepare, or all 3f + 1 on f + 1 slots.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Profile {
    /// The form.
    pub form: Form,
    /// Holders.
    pub n: usize,
    /// The degree of shares.
    pub f: usize,
    /// Blocks of a core: 1, 3 or 6.
    pub stages: usize,
    /// b, the digits below the top of a nonce.
    pub nonce_digits: usize,
    /// b', the digits below the top of a block.
    pub block_digits: usize,
    /// The middle digits that a block keeps: b_2, or r_2 - 4.
    pub middle: usize,
    /// r, the bits of a cell (coarse form), or 0.
    pub cell_bits: usize,
    /// W, I, W' and I' (exact form), or zeros.
    pub masks: [usize; 4],
    /// The slots.
    pub slots: usize,
    /// The holders beside the signers that approve each message.
    pub approvers: usize,
    /// Whether keys and batches take the sealed form.
    #[cfg(feature = "sealed")]
    pub sealed: bool,
}

/// The places of an item that lie in one slot: for each line the first place and the count.
pub type Runs = Vec<(usize, usize)>;

/// A term of an addition: the number of a word, and a factor 1 or -1.
pub type Term = (usize, i32);

/// A chain of additions. Words 0 to D - 1 are those of the summands, each inner addition gives the next word, and each
/// line is one more addition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Chain {
    /// D, the summands. With one line the last one is the value of the leaders' set.
    pub summands: usize,
    /// The inner additions.
    pub inner: Vec<Vec<Term>>,
    /// The k' lines.
    pub lines: Vec<Vec<Term>>,
}

/// An addition of a table, filled up to four terms with the factor 0.
type Row = [Term; 4];
const NONE: Term = (0, 0);

const FOUR: [Row; 6] = [
    [(1, 1), (2, 1), NONE, NONE],
    [(4, 1), (5, 1), NONE, NONE],
    [(7, 1), (8, 1), NONE, NONE],
    [(10, 1), (6, 1), (11, 1), NONE],
    [(9, 1), (3, 1), (10, -1), NONE],
    [(0, 1), (9, -1), (11, 1), NONE],
];
const SIX: [Row; 10] = [
    [(4, 1), (5, 1), NONE, NONE],
    [(6, 1), (7, 1), NONE, NONE],
    [(8, 1), (9, 1), NONE, NONE],
    [(10, 1), (11, 1), NONE, NONE],
    [(12, 1), (16, 1), NONE, NONE],
    [(3, 1), (13, 1), NONE, NONE],
    [(14, 1), (15, 1), (17, 1), NONE],
    [(2, 1), (17, 1), (18, 1), NONE],
    [(1, 1), (13, 1), (15, 1), (16, -1)],
    [(0, 1), (14, 1), (10, -1), (18, 1)],
];
const EIGHT: [Row; 12] = [
    [(0, 1), (1, 1), NONE, NONE],
    [(2, 1), (3, 1), NONE, NONE],
    [(5, 1), (6, 1), (7, 1), NONE],
    [(8, 1), (9, 1), NONE, NONE],
    [(14, 1), (15, 1), (16, 1), NONE],
    [(20, 1), (13, 1), NONE, NONE],
    [(12, 1), (22, 1), NONE, NONE],
    [(17, 1), (10, -1), NONE, NONE],
    [(10, 1), (11, 1), (21, 1), (23, 1)],
    [(4, 1), (19, 1), (20, -1), (21, 1)],
    [(18, 1), (23, 1), (24, 1), NONE],
    [(19, 1), (22, 1), (24, -1), NONE],
];

const SPARE_TWO: [Row; 2] = [[(1, 1), (2, 1), (3, 1), NONE], [(0, 1), (1, -1), (3, 1), NONE]];
const SPARE_THREE: [Row; 5] = [
    [(0, 1), (1, 1), NONE, NONE],
    [(2, 1), (3, 1), NONE, NONE],
    [(4, 1), (5, 1), NONE, NONE],
    [(7, 1), (8, 1), NONE, NONE],
    [(6, 1), (7, -1), NONE, NONE],
];
const SPARE_FOUR: [Row; 5] = [
    [(0, 1), (1, 1), NONE, NONE],
    [(2, 1), (3, 1), NONE, NONE],
    [(4, 1), (5, 1), NONE, NONE],
    [(8, 1), (9, 1), (6, 1), NONE],
    [(7, 1), (8, -1), (6, 1), NONE],
];
const SPARE_EIGHT: [Row; 10] = [
    [(1, 1), (2, 1), (3, 1), NONE],
    [(5, 1), (6, 1), NONE, NONE],
    [(7, 1), (8, 1), NONE, NONE],
    [(9, 1), (10, 1), NONE, NONE],
    [(11, 1), (12, 1), NONE, NONE],
    [(18, 1), (13, 1), NONE, NONE],
    [(15, 1), (16, 1), NONE, NONE],
    [(17, 1), (19, 1), (20, 1), NONE],
    [(14, 1), (4, 1), (13, 1), (20, -1)],
    [(0, 1), (14, -1), (15, -1), (19, 1)],
];

const WIDE_EIGHT: [Row; 16] = [
    [(2, 1), (3, 1), NONE, NONE],
    [(4, 1), (5, 1), NONE, NONE],
    [(6, 1), (7, 1), (8, 1), NONE],
    [(9, 1), (10, 1), NONE, NONE],
    [(11, 1), (12, 1), NONE, NONE],
    [(13, 1), (14, 1), NONE, NONE],
    [(17, 1), (18, 1), (19, 1), NONE],
    [(21, 1), (24, -1), NONE, NONE],
    [(16, 1), (26, 1), NONE, NONE],
    [(25, 1), (15, 1), NONE, NONE],
    [(0, 1), (27, 1), NONE, NONE],
    [(24, 1), (28, 1), (29, 1), NONE],
    [(22, 1), (23, 1), (27, 1), NONE],
    [(20, 1), (21, -1), (25, -1), (28, 1)],
    [(1, 1), (26, 1), (30, 1), NONE],
    [(23, 1), (29, -1), (30, -1), NONE],
];

/// The ranges and centres of the places of one line.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Range {
    /// kappa- and kappa+ of a nonce.
    pub nonce: (i64, i64),
    /// kappa'- and kappa'+ of a block.
    pub block: (i64, i64),
    /// c_0 and c'_0 of the exact form, or zeros.
    pub centres: (i64, i64),
}

/// The parts that the parties of a batch play.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Roles {
    /// The signers.
    pub signers: Set,
    /// The preparers.
    pub preparers: Set,
    /// The helpers, rising, then the signers, rising. Dealers take the summands in this order.
    pub order: Vec<usize>,
}

impl Roles {
    /// None unless f + 1 signers lie among as many preparers as the profile names, which are holders.
    pub fn new(p: &Profile, signers: Set, preparers: Set) -> Option<Roles> {
        let sizes =
            signers.count_ones() as usize == p.f + 1 && preparers.count_ones() as usize == p.preparers();
        if !sizes || signers & !preparers != 0 || preparers >> p.n != 0 {
            return None;
        }
        let mut order = members(preparers & !signers);
        order.extend_from_slice(&members(signers));
        Some(Roles { signers, preparers, order })
    }

    /// The helpers with signer number i modulo f + 1: a panel for forms with no product.
    pub fn narrow(&self, i: usize) -> Set {
        let signers = members(self.signers);
        (self.preparers & !self.signers) | 1 << signers[i % signers.len()]
    }

    /// A panel of this size: the helpers first, then the signers from number i on.
    pub fn panel(&self, size: usize, i: usize) -> Set {
        let (t, mut out) = (self.signers.count_ones() as usize, 0);
        let helpers = self.order.len() - t;
        for k in 0..size {
            out |= 1 << self.order[if k < helpers { k } else { helpers + (k - helpers + i) % t }];
        }
        out
    }
}

/// The terms of a row.
fn terms(row: &Row) -> Vec<Term> {
    let mut out = Vec::new();
    for i in 0..4 {
        if row[i].1 != 0 {
            out.push(row[i]);
        }
    }
    out
}

fn ceiling(a: i64, b: i64) -> i64 {
    -(-a).div_euclid(b)
}

/// kappa- and kappa+ of a line at b digits, from its sums of positive and of negative entries and n_c.
fn kappas(plus: i64, minus: i64, c: i64, b: usize) -> (i64, i64) {
    let (cell, whole, q) = ((1u32 << (23 - b)) as i64, (1u32 << b) as i64, Q as i64);
    let below = ceiling((plus + minus * cell) * whole - c * q, whole);
    (below, ceiling((plus * cell + minus) * whole + (c - 1) * q, whole))
}

/// The digits b, b', the middle digits and r, and the widths of masks, on one slot.
fn plain(form: Form, f: usize) -> Option<([usize; 4], [usize; 4])> {
    match (form, f) {
        (Form::Exact, 1) => Some(([18, 15, 14, 0], [288, 1, 18, 1])),
        (Form::Exact, 2) => Some(([19, 15, 14, 0], [288, 1, 18, 1])),
        (Form::Exact, 3) => Some(([19, 14, 14, 0], [180, 1, 27, 1])),
        (Form::Exact, 4) => Some(([20, 15, 13, 0], [180, 1, 27, 1])),
        (Form::Exact, 6) => Some(([20, 15, 13, 0], [126, 1, 18, 2])),
        (Form::Exact, 8) => Some(([20, 16, 14, 0], [72, 4, 9, 2])),
        (Form::Coarse, 1 | 2) => Some(([18, 16, 5, 10], [0; 4])),
        (Form::Coarse, 3 | 4) => Some(([19, 17, 5, 10], [0; 4])),
        (Form::Coarse, 6) => Some(([20, 18, 6, 10], [0; 4])),
        (Form::Coarse, 8) => Some(([20, 18, 5, 11], [0; 4])),
        _ => None,
    }
}

/// The same on f + 1 slots.
fn on_slots(form: Form, f: usize) -> Option<([usize; 4], [usize; 4])> {
    match (form, f) {
        (Form::Exact, 2) => Some(([20, 15, 14, 0], [288, 1, 18, 1])),
        (Form::Exact, 3) => Some(([20, 15, 14, 0], [144, 2, 18, 1])),
        (Form::Exact, 4) => Some(([20, 16, 14, 0], [144, 2, 9, 2])),
        (Form::Exact, 8) => Some(([20, 17, 16, 0], [72, 4, 9, 2])),
        (Form::Coarse, 2) => Some(([19, 17, 5, 10], [0; 4])),
        (Form::Coarse, 3 | 4) => Some(([20, 18, 6, 10], [0; 4])),
        (Form::Coarse, 8) => Some(([20, 19, 6, 11], [0; 4])),
        _ => None,
    }
}

/// Whether a core may have this many blocks.
fn cuts(stages: usize) -> bool {
    stages == 1 || stages == 3 || stages == 6
}

impl Profile {
    /// The row for f + 1 signers among n holders, if there is one.
    pub fn row(form: Form, f: usize, n: usize, stages: usize) -> Option<Profile> {
        let (digits, masks) = plain(form, f)?;
        let terms = Terms { n, f, holders: [0; 64], long: Long::Aes, slots: 1 };
        if !terms.valid() || !cuts(stages) {
            return None;
        }
        let [nonce_digits, block_digits, middle, cell_bits] = digits;
        let (slots, approvers) = (1, 0);
        Some(Profile {
            form,
            n,
            f,
            stages,
            nonce_digits,
            block_digits,
            middle,
            cell_bits,
            masks,
            slots,
            approvers,
            #[cfg(feature = "sealed")]
            sealed: false,
        })
    }

    /// Coarse cores with no nonce, for other signers on them: b', the middle digits, r and the slots.
    pub fn cores(n: usize, f: usize, stages: usize, sizes: [usize; 4]) -> Profile {
        let [block_digits, middle, cell_bits, slots] = sizes;
        let (form, nonce_digits, masks, approvers) = (Form::Coarse, 0, [0; 4], 0);
        Profile {
            form,
            n,
            f,
            stages,
            nonce_digits,
            block_digits,
            middle,
            cell_bits,
            masks,
            slots,
            approvers,
            #[cfg(feature = "sealed")]
            sealed: false,
        }
    }

    /// The row for f + 1 signers among 3f + 1 holders on f + 1 slots, if there is one.
    pub fn packed(form: Form, f: usize, stages: usize) -> Option<Profile> {
        let (digits, masks) = on_slots(form, f)?;
        let [nonce_digits, block_digits, middle, cell_bits] = digits;
        let row = Profile::row(form, f, 3 * f + 1, stages)?;
        Some(Profile { nonce_digits, block_digits, middle, cell_bits, masks, slots: f + 1, ..row })
    }

    /// The same row, where this many more holders approve each message.
    pub fn approved_by(&self, approvers: usize) -> Option<Profile> {
        let out = Profile { approvers, ..*self };
        if out.valid() { Some(out) } else { None }
    }

    /// The same row in the sealed form.
    #[cfg(feature = "sealed")]
    pub fn with_seals(&self) -> Profile {
        Profile { sealed: true, ..*self }
    }

    /// Whether the profile is a row.
    pub fn valid(&self) -> bool {
        #[cfg(feature = "sealed")]
        if self.sealed {
            return Profile { sealed: false, ..*self }.valid();
        }
        let row = Some(Profile { approvers: 0, ..*self });
        (Profile::row(self.form, self.f, self.n, self.stages) == row
            || Profile::packed(self.form, self.f, self.stages) == row)
            && self.approvers < self.n - self.f
    }

    /// The four bytes that name a row.
    pub fn encode(&self) -> [u8; 4] {
        #[cfg(feature = "sealed")]
        if self.sealed {
            let [first, f, n, last] = Profile { sealed: false, ..*self }.encode();
            return [first | 128, f, n, last];
        }
        let last = self.stages as u8 | (self.slots as u8 - 1) << 3;
        [
            (self.form == Form::Coarse) as u8 | (self.approvers as u8) << 1,
            self.f as u8 | VERSION << 5,
            self.n as u8,
            last,
        ]
    }

    /// Whether a set-up has the count of holders, the degree and the slots of the profile.
    pub fn sized(&self, terms: &Terms) -> bool {
        terms.n == self.n && terms.f == self.f && terms.slots == self.slots
    }

    /// The same, on long streams from AES or Keccak. This version refuses whitened streams.
    pub fn fits(&self, terms: &Terms) -> bool {
        self.sized(terms) && (terms.long == Long::Aes || terms.long == Long::Keccak)
    }

    /// Whether a set of approvers has the size of the profile and holds holders outside the signers.
    pub fn admits(&self, signers: Set, approvers: Set) -> bool {
        approvers.count_ones() as usize == self.approvers
            && approvers & signers == 0
            && approvers >> self.n == 0
    }

    /// The preparers of a batch.
    pub fn preparers(&self) -> usize {
        if self.slots == 1 { 2 * self.f + 1 } else { self.n }
    }

    /// The field of the points of bits.
    pub fn small(&self) -> Small {
        Small::of(self.n + self.slots - 1)
    }

    /// The point of slot s.
    pub fn slot(&self, s: usize) -> u8 {
        if s == 0 { 0 } else { (self.n + s) as u8 }
    }

    /// The places of slot s in an item. The slots take the groups in runs of equal length, and the last one the rest.
    pub fn runs(&self, places: usize, s: usize) -> Runs {
        let (groups, mut out) = (self.groups(places), Vec::new());
        let each = groups.div_ceil(self.slots);
        for r in 0..self.chain().lines.len() {
            let (from, to) = (r * groups + s * each, r * groups + ((s + 1) * each).min(groups));
            out.push((from, to.min(places) - from));
        }
        out
    }

    /// The place in the order of the first dealer of slot s. In turns on slots, in the coarse form at f = 3
    /// and 4, the second f helpers deal in slot 0, which lowers what the busiest party sends.
    pub fn first_dealer(&self, s: usize) -> usize {
        let shared =
            self.form == Form::Coarse && self.approvers > 0 && self.slots > 1 && matches!(self.f, 3 | 4);
        if shared && s == 0 { self.f } else { 0 }
    }

    /// The first element of each slot in a tag key over K, and the count of all. The bits of W in a slot, digit by
    /// digit, fill whole elements.
    pub fn words(&self) -> Vec<usize> {
        let mut out = vec![0];
        for s in 0..self.slots {
            let places = self.stages * crate::values::count(&self.runs(self.block(), s));
            out.push(out[s] + (4 * places).div_ceil(256));
        }
        out
    }

    /// T, the signers.
    pub fn t(&self) -> usize {
        self.f + 1
    }

    /// Places of a block.
    pub fn block(&self) -> usize {
        CORE / self.stages
    }

    /// The table of additions, the count of its lines and D, or no table for the one line. Signers with no nonce of
    /// this kind have more helpers to deal, and chains of their own.
    fn table(&self) -> (Vec<Row>, usize, usize) {
        let (wide, f) = (self.nonce_digits == 0, self.f);
        if self.slots <= 1 {
            match f {
                4 => (FOUR.to_vec(), 3, 9),
                6 => (SIX.to_vec(), 4, 13),
                8 => (EIGHT.to_vec(), 4, 17),
                _ => (Vec::new(), 1, 0),
            }
        } else if f == 8 {
            if wide { (WIDE_EIGHT.to_vec(), 5, 20) } else { (SPARE_EIGHT.to_vec(), 3, 14) }
        } else if f == 4 && wide {
            (FOUR.to_vec(), 3, 9)
        } else if (f == 2 && wide) || self.approvers > 0 {
            (Vec::new(), 1, 0)
        } else {
            match f {
                2 => (SPARE_TWO.to_vec(), 2, 4),
                3 => (SPARE_THREE.to_vec(), 2, 6),
                4 => (SPARE_FOUR.to_vec(), 2, 7),
                _ => (Vec::new(), 1, 0),
            }
        }
    }

    /// The chain of additions.
    pub fn chain(&self) -> Chain {
        let (all, lines, summands) = self.table();
        let mut out = Chain { summands, inner: Vec::new(), lines: Vec::new() };
        for i in 0..all.len() {
            if i + lines < all.len() {
                out.inner.push(terms(&all[i]));
            } else {
                out.lines.push(terms(&all[i]));
            }
        }
        if lines == 1 {
            let mut line = Vec::new();
            for i in 0..self.f + 1 {
                line.push((i, 1));
            }
            out.summands = self.f + 1;
            out.lines.push(line);
        }
        out
    }

    /// R and R', the largest sums of masks (exact form).
    pub fn mask_sums(&self) -> (i64, i64) {
        let ([w, i, w2, i2], t) = (self.masks, self.t());
        ((t * (w - 1) + w * (i - 1)) as i64, (t * (w2 - 1) + w2 * (i2 - 1)) as i64)
    }

    /// The shared bits of the joint parts of this many places of nonces and of cores.
    pub fn joint_bits(&self, nonces: usize, cores: usize) -> usize {
        if self.form == Form::Coarse {
            return 0;
        }
        let (first, second) =
            (self.masks[1].trailing_zeros() as usize, self.masks[3].trailing_zeros() as usize);
        first * nonces + second * cores
    }

    /// What the first signer adds at each place of its term (coarse form), so that the error of J has the mean zero.
    pub fn centre(&self) -> u32 {
        let lean = (self.t() % 2) as i64 - (self.middle + 4 < self.cell_bits) as i64;
        mldsa::ring::reduce_signed(lean * ((Q as i64 - 1) >> (self.cell_bits + 1)))
    }

    /// The modulus of the release, as a power of two, or None for q.
    pub fn release_bits(&self) -> Option<usize> {
        let values = if self.form == Form::Coarse { 72 * self.t() } else { 8 * self.t() * self.masks[0] };
        if self.masks[1] > 1 { None } else { Some(values.next_power_of_two().trailing_zeros() as usize) }
    }

    /// The ranges of each line.
    pub fn ranges(&self) -> Vec<Range> {
        let (chain, mut out, t) = (self.chain(), Vec::new(), self.t() as i64);
        let (matrix, complements) = chain.matrix();
        for r in 0..matrix.len() {
            let (mut plus, mut minus, c) = (0, 0, complements[r]);
            for i in 0..chain.summands {
                plus += matrix[r][i].max(0) as i64;
                minus += (-matrix[r][i]).max(0) as i64;
            }
            let (nonce, mut block) =
                (kappas(plus, minus, c, self.nonce_digits), kappas(plus, minus, c, self.block_digits));
            let mut centres = (0, 0);
            if self.form == Form::Coarse {
                block.0 += 16;
            } else {
                let (sum, sum2) = self.mask_sums();
                centres.0 = (8 * sum + 7 * t - nonce.1 + nonce.0).div_euclid(16);
                centres.1 = (16 * sum2 + 15 * t - block.1 + block.0).div_euclid(32);
            }
            out.push(Range { nonce, block, centres });
        }
        out
    }

    /// The range of each place of a nonce, and of each place of a core.
    pub fn places(&self) -> (Vec<Range>, Vec<Range>) {
        let (ranges, mut nonce, mut core) = (self.ranges(), Vec::new(), Vec::new());
        let (first, second) = (self.groups(NONCE), self.groups(self.block()));
        for l in 0..NONCE {
            nonce.push(ranges[l / first]);
        }
        for l in 0..CORE {
            core.push(ranges[l % self.block() / second]);
        }
        (nonce, core)
    }

    /// The groups of an item with this many places. Place l lies on line l / groups, in group l mod groups.
    pub fn groups(&self, places: usize) -> usize {
        places.div_ceil(self.chain().lines.len())
    }
}

impl Chain {
    /// The matrix E, line by line, and for each line n_c, minus its output on words of zeros.
    pub fn matrix(&self) -> (Vec<Vec<i32>>, Vec<i64>) {
        let (mut rows, mut zeros) = (Vec::new(), vec![0i64; self.summands]);
        for i in 0..self.summands {
            let mut row = vec![0; self.summands];
            row[i] = 1;
            rows.push(row);
        }
        for a in 0..self.inner.len() + self.lines.len() {
            let terms = if a < self.inner.len() { &self.inner[a] } else { &self.lines[a - self.inner.len()] };
            let (mut row, mut zero) = (vec![0; self.summands], 0);
            for i in 0..terms.len() {
                let (word, factor) = terms[i];
                for s in 0..self.summands {
                    row[s] += factor * rows[word][s];
                }
                zero += factor as i64 * zeros[word] + factor.min(0) as i64;
            }
            rows.push(row);
            zeros.push(zero);
        }
        let (from, mut complements) = (self.summands + self.inner.len(), Vec::new());
        for r in from..zeros.len() {
            complements.push(-zeros[r]);
        }
        (rows[from..].to_vec(), complements)
    }
}

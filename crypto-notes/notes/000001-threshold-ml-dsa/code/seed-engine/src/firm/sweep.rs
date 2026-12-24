//! One pass over the seeds, which reads short pieces of one long stream of each seed.
use crate::Set;
use crate::ext::Block;
use crate::ext::Cipher;
use crate::ext::Sink;
use crate::fp;
use crate::fq;
use crate::fq::F;
use crate::gr;
use crate::gr::Element;
use crate::hash::Digest;
use crate::k::K;
use crate::keys::Keys;
use crate::keys::Long;
use crate::lam::Lam;
use crate::lanes;
use crate::lanes::LANES;
use crate::lanes::States;
use crate::large;
use crate::long;
use crate::long::Kappa;
use crate::long::Reader;
use crate::long::aes;
use crate::program::Family;
use crate::program::Ring;
use crate::small::Small;
use crate::store::Data;
use mldsa::ring;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// The first block of the range of a class (bits, residues modulo q, residues modulo p) is this number times the class.
pub const RANGE: usize = long::PAGE << 34;
/// The most words of sums by weight.
const BY_WEIGHT: usize = 1 << 15;
/// The seeds whose products are added before a reduction, modulo q and modulo p.
const SPANS: [usize; 2] = if cfg!(all(test, debug_assertions)) { [5, 3] } else { WIDE };
const WIDE: [usize; 2] = [1 << 17, 4000];
const _: () = assert!((WIDE[0] as u128 + 1) << 46 < 1 << 64 && (WIDE[1] as u64 + 1) * 1020 * 1020 < 1 << 32);

/// Logarithms in E.
pub struct Logs {
    pub order: usize,
    pub log: [u8; 256],
    pub exp: [u8; 256],
}

impl Logs {
    pub fn new(e: Small) -> Logs {
        let mut out = Logs { order: (1 << e.m) - 1, log: [0; 256], exp: [0; 256] };
        let (g, mut x) = (if e.m == 8 { 3 } else { 2 }, 1);
        for i in 0..out.order {
            (out.exp[i], out.log[x as usize]) = (x, i as u8);
            x = e.mul(x, g);
        }
        out
    }
}

/// A public unit in each of E, the residues modulo q and p, the Galois ring and the residues modulo the large prime.
#[derive(Clone, Copy, Debug)]
pub struct Units(pub u8, pub u32, pub u32, pub Element, pub u64);

impl Units {
    pub const ONE: Units = Units(1, 1, 1, gr::ONE, 1);

    pub fn times(self, e: Small, b: Units) -> Units {
        let (wide, big) = (gr::mul(e, &self.3, &b.3), large::mul(self.4, b.4));
        Units(e.mul(self.0, b.0), ring::mul(self.1, b.1), fp::mul(self.2, b.2), wide, big)
    }

    pub fn inverse(self, e: Small) -> Units {
        let (wide, big) = (gr::inverse(e, &self.3), large::inverse(self.4));
        Units(e.inverse(self.0), fq::inverse(self.1), fp::inverse(self.2), wide, big)
    }

    /// The point of a holder.
    pub fn holder(j: usize) -> Units {
        Units(j as u8 + 1, j as u32 + 1, j as u32 + 1, gr::lift(j as u8 + 1), j as u64 + 1)
    }

    /// The point of a slot.
    pub fn slot(keys: &Keys, s: usize) -> Units {
        let (x, big) = (keys.terms.slot(s), large::sub(0, s as u64));
        Units(x, ring::sub(0, s as u32), fp::sub(0, s as u32), gr::lift(x), big)
    }

    pub fn minus(self, b: Units) -> Units {
        let (wide, big) = (gr::sub(&self.3, &b.3), large::sub(self.4, b.4));
        Units(self.0 ^ b.0, ring::sub(self.1, b.1), fp::sub(self.2, b.2), wide, big)
    }
}

/// The products of one factor for each holder over all sets, in two tables. In E they hold logarithms.
pub struct Table {
    half: usize,
    low: Vec<(u8, u32, u32)>,
    high: Vec<(u8, u32, u32)>,
    factors: Vec<Units>,
}

/// The same in the Galois ring and modulo the large prime.
struct Broad {
    half: usize,
    low: Vec<(Element, u64)>,
    high: Vec<(Element, u64)>,
}

impl Broad {
    fn products(e: Small, factors: &[Units]) -> Vec<(Element, u64)> {
        let mut out = vec![(gr::ONE, 1); 1 << factors.len()];
        for set in 1..out.len() {
            let (rest, f) = (out[set & (set - 1)], &factors[set.trailing_zeros() as usize]);
            out[set] = (gr::mul(e, &rest.0, &f.3), large::mul(rest.1, f.4));
        }
        out
    }

    fn new(e: Small, table: &Table) -> Broad {
        let (half, all) = (table.half, &table.factors);
        Broad { half, low: Broad::products(e, &all[..half]), high: Broad::products(e, &all[half..]) }
    }

    fn of(&self, e: Small, set: Set) -> (Element, u64) {
        let (a, b) =
            (&self.low[set as usize & ((1 << self.half) - 1)], &self.high[set as usize >> self.half]);
        (gr::mul(e, &a.0, &b.0), large::mul(a.1, b.1))
    }
}

fn products(logs: &Logs, factors: &[Units]) -> Vec<(u8, u32, u32)> {
    let mut out = vec![(0, 1, 1); 1 << factors.len()];
    for set in 1..out.len() {
        let (rest, f) = (out[set & (set - 1)], factors[set.trailing_zeros() as usize]);
        let log = (rest.0 as usize + logs.log[f.0 as usize] as usize) % logs.order;
        out[set] = (log as u8, ring::mul(rest.1, f.1), fp::mul(rest.2, f.2));
    }
    out
}

impl Table {
    pub fn new(logs: &Logs, factors: &[Units]) -> Table {
        let half = factors.len() / 2;
        let (low, high) = (products(logs, &factors[..half]), products(logs, &factors[half..]));
        Table { half, low, high, factors: factors.to_vec() }
    }

    /// phi_U at this holder's point, for a slot.
    pub fn phi(keys: &Keys, logs: &Logs, slot: usize) -> Table {
        let (e, mut factors) = (keys.terms.small(), Vec::new());
        for u in 0..keys.terms.n {
            let below = Units::slot(keys, slot).minus(Units::holder(u)).inverse(e);
            factors.push(Units::holder(keys.me).minus(Units::holder(u)).times(e, below));
        }
        Table::new(logs, &factors)
    }

    /// The sum of the logarithms is not reduced.
    #[inline(always)]
    pub fn of(&self, set: Set) -> (usize, u32, u32) {
        let (a, b) = (self.low[set as usize & ((1 << self.half) - 1)], self.high[set as usize >> self.half]);
        (a.0 as usize + b.0 as usize, ring::mul(a.1, b.1), fp::mul(a.2, b.2))
    }
}

/// A weighted sum of rows of pieces, which follow each other from unit at on. For a seed whose set has t members in the
/// set of the pass, row d has lens[d + t] units and the weight step^d times that of the table. The lengths fall, and
/// modulo p they are multiples of three if there are several.
pub struct Job {
    pub class: usize,
    pub family: Family,
    pub table: usize,
    /// Units of its class from the start of the stream.
    pub at: usize,
    pub lens: Vec<usize>,
    pub step: Units,
    /// Whether the plain sum is wanted too. Class 4 forms none, so take must not be asked for it there.
    pub own: bool,
}

impl Job {
    fn units(&self, t: usize) -> usize {
        let mut sum = 0;
        for x in t..self.lens.len() {
            sum += self.lens[x];
        }
        sum
    }
}

/// The units of a block by class: words, strings of four bytes, strings of ten bits, numbers of four bytes and strings
/// of eight bytes.
pub const EACH: [usize; 5] = [2, 4, 12, 4, 2];
/// The seeds whose products modulo the large prime are added before a reduction.
const SPAN: usize = if cfg!(any(test, feature = "lab")) { 7 } else { 1 << 14 };
const _: () = assert!((SPAN as u128) < u128::MAX / (large::ROOM as u128 * large::P as u128));

/// The class of a ring, and the units of a block.
pub fn class(ring: Ring) -> (usize, usize) {
    match ring {
        Ring::Z(_) | Ring::L(_) => (3, 4),
        Ring::Large | Ring::Large6 => (4, 2),
        Ring::Residue | Ring::F => (1, 4),
        Ring::Short | Ring::P26 => (2, 12),
        _ => (0, 2),
    }
}

/// The units of a row.
pub fn row(e: Small, ring: Ring, count: usize, wide: bool) -> usize {
    match ring {
        Ring::Bit if wide => (e.m * count.div_ceil(8)).div_ceil(8),
        Ring::Bit => count.div_ceil(64),
        Ring::K => 4 * count,
        Ring::Z(_) if wide => e.m * count,
        Ring::L(_) => 256 * count,
        Ring::Large6 => 6 * count,
        Ring::F => fq::DEGREE * count,
        Ring::P26 if wide => 3 * (fp::DEGREE * count).div_ceil(3),
        Ring::Short if wide => 3 * count.div_ceil(3),
        Ring::P26 => fp::DEGREE * count,
        _ => count,
    }
}

/// F(seed; label; set-up, set, name), 64 bytes, for up to LANES seeds by their places.
fn derive(
    keys: &Keys,
    start: &[u64; 25],
    name: &Digest,
    these: &[usize],
    states: &mut States,
    out: &mut [Kappa],
) {
    let (mut key, mut input) = ([0u8; 136], [0u8; 136]);
    key[..5].copy_from_slice(&lanes::KEY_HEAD);
    input[..64].copy_from_slice(&keys.name);
    input[68..132].copy_from_slice(name);
    input[132..].copy_from_slice(&lanes::INPUT_TAIL);
    states.start(start);
    for l in 0..these.len() {
        key[5..37].copy_from_slice(&keys.seeds[these[l]]);
        states.absorb(l, &key);
    }
    states.permute();
    for l in 0..these.len() {
        input[64..68].copy_from_slice(&keys.sets[these[l]].to_le_bytes());
        states.absorb(l, &input);
    }
    states.permute();
    for l in 0..these.len() {
        for w in 0..8 {
            out[l][8 * w..8 * w + 8].copy_from_slice(&states.words[w][l].to_le_bytes());
        }
    }
    key.zeroize();
}

/// Blocks that take a run from their start on.
struct Fill(Zeroizing<Vec<Block>>);

impl Sink for Fill {
    #[inline(always)]
    fn take(&mut self, at: usize, bytes: &[u8]) {
        self.0.as_flattened_mut()[16 * at..16 * at + bytes.len()].copy_from_slice(bytes);
    }
}

impl Fill {
    /// All blocks, if they are read at once.
    fn encrypt(&mut self, once: bool, cipher: &Option<Cipher>, numbers: &[Block]) {
        if let (Some(c), true) = (cipher, once) {
            c.encrypt(numbers, &mut self.0[..numbers.len()]);
        }
    }
}

/// A run of blocks that serves some jobs.
struct Range {
    first: usize,
    count: usize,
    jobs: Vec<usize>,
    /// The blocks of all ranges before it.
    before: usize,
}

/// The first block, the block after the last and the number of each job that reads, rising.
fn ordered(jobs: &[Job], t: usize) -> Vec<(usize, usize, usize)> {
    let mut order = Vec::new();
    for i in 0..jobs.len() {
        let (at, each, len) = (jobs[i].at, EACH[jobs[i].class], jobs[i].units(t));
        if len > 0 {
            order.push((at / each, (at + len).div_ceil(each), i));
        }
    }
    order.sort_unstable();
    order
}

/// Whether a job that starts at this block joins the last range.
fn near(out: &[Range], first: usize) -> bool {
    if out.is_empty() {
        return false;
    }
    let last = &out[out.len() - 1];
    first <= last.first + last.count + 4
}

impl Range {
    fn extend(&mut self, end: usize, job: usize) {
        let (count, reach) = (self.count, end - self.first);
        self.count = count.max(reach);
        self.jobs.push(job);
    }

    /// The bytes before it, if all ranges are read at once.
    fn skip(&self, once: bool) -> usize {
        if once { 16 * self.before } else { 0 }
    }
}

fn joined(order: &[(usize, usize, usize)]) -> Vec<Range> {
    let mut out: Vec<Range> = Vec::new();
    for k in 0..order.len() {
        let entry = order[k];
        let (first, end, i) = entry;
        if near(&out, first) {
            let last = out.len() - 1;
            out[last].extend(end, i);
        } else {
            out.push(Range { first, count: end - first, jobs: vec![i], before: 0 });
        }
    }
    out
}

fn ranges(jobs: &[Job], t: usize) -> Vec<Range> {
    let mut out = joined(&ordered(jobs, t));
    for k in 1..out.len() {
        let before = out[k - 1].before + out[k - 1].count;
        out[k].before = before;
    }
    out
}

/// The sums of a job. Words go by the logarithm of their weight if there is room, and else by its bits. Residues go row
/// by row, and strings of ten bits also by their place in four bytes.
struct Sums {
    len: usize,
    /// 1 if words are summed by weight. A whole word leaves no gap for bytes of the stack.
    by_weight: usize,
    words: Zeroizing<Vec<u64>>,
    short: Zeroizing<Vec<u32>>,
    plain: Zeroizing<Vec<u64>>,
    /// Sums modulo the large prime.
    big: Zeroizing<Vec<u128>>,
}

/// Reads numbers of four bytes.
#[inline(always)]
fn load(x: &mut [u32], words: &[[u8; 4]]) {
    for i in 0..x.len() {
        x[i] = u32::from_le_bytes(words[i]);
    }
}

#[inline(always)]
fn add_times(into: &mut [u32], x: &[u32], w: u32) {
    for i in 0..into.len() {
        into[i] = into[i].wrapping_add(x[i].wrapping_mul(w));
    }
}

#[inline(always)]
fn add_plain(into: &mut [u64], x: &[u32], n: usize) {
    for i in 0..n {
        into[i] = into[i].wrapping_add(x[i] as u64);
    }
}

/// Adds one row times each coordinate of its weight.
#[inline(always)]
fn add_row(e: Small, sums: &mut Sums, x: &[u32], weight: &Element) {
    for c in 0..e.m {
        add_times(&mut sums.short[c * sums.len..][..x.len()], x, weight[c] as u32);
    }
}

/// Adds numbers of four bytes, row by row, times the weight of each row.
fn add_numbers(
    e: Small,
    job: &Job,
    sums: &mut Sums,
    bytes: &[u8],
    t: usize,
    mut weight: Element,
    x: &mut [u32],
) {
    let mut from = 0;
    for d in t..job.lens.len() {
        let n = job.lens[d];
        load(&mut x[..n], bytes[4 * from..4 * (from + n)].as_chunks::<4>().0);
        add_row(e, sums, &x[..n], &weight);
        add_plain(&mut sums.plain, x, if job.own { n } else { 0 });
        from += n;
        if d + 1 < job.lens.len() {
            weight = gr::mul(e, &weight, &job.step.3);
        }
    }
}

/// A string of eight bytes, or its spare if it is refused.
#[inline(always)]
fn string(bytes: &[u8; 8], at: usize, long: Long, key: &Kappa) -> u64 {
    let x = u64::from_le_bytes(*bytes);
    if ct::open(x >= large::ROOM) { long::spare_under(long, key, 2 * at, large::ROOM) } else { x }
}

#[inline(always)]
fn add_strings(
    into: &mut [u128],
    all: &[[u8; 8]],
    (at, len): (usize, usize),
    weight: u64,
    long: Long,
    key: &Kappa,
) {
    for i in 0..len {
        let x = string(&all[i], at + i, long, key);
        into[i] = into[i].wrapping_add((x as u128).wrapping_mul(weight as u128));
    }
}

/// Adds one row of strings of eight bytes, where spares take the places of refused ones.
fn add_large(job: &Job, sums: &mut Sums, bytes: &[u8], weight: u64, long: Long, key: &Kappa) {
    add_strings(&mut sums.big, bytes.as_chunks::<8>().0, (job.at, sums.len), weight, long, key);
}

/// Words of four bytes that share a test for refused strings.
const RUN: usize = 32;

/// The marks of the refused strings among RUN words, with string k of word i at bit RUN k + i.
#[inline(never)]
fn marks(x: &[u32; RUN], short: bool) -> u128 {
    let mut out = [0u32; 3];
    for i in 0..RUN {
        if short {
            out[0] |= ((x[i] & 1023).wrapping_add(3) << 21 >> 31) << i;
            out[1] |= (((x[i] >> 10) & 1023).wrapping_add(3) << 21 >> 31) << i;
            out[2] |= (((x[i] >> 20) & 1023).wrapping_add(3) << 21 >> 31) << i;
        } else {
            out[0] |= ((x[i] & 0x7f_ffff).wrapping_add(0x1fff) >> 23) << i;
        }
    }
    ct::open(out[0] as u128 | (out[1] as u128) << RUN | (out[2] as u128) << (2 * RUN))
}

/// The same after the shared test.
#[inline(always)]
fn refusals(these: &[u32; RUN], short: bool) -> u128 {
    let mut over = 0;
    for i in 0..if short { RUN } else { 0 } {
        let both = (these[i] & 0x3ff0_03ff).wrapping_add(0x0030_0003);
        over |= both | ((these[i] >> 10) & 1023).wrapping_add(3);
    }
    for i in 0..if short { 0 } else { RUN } {
        over |= (these[i] & 0x7f_ffff).wrapping_add(0x1fff) >> 13;
    }
    if ct::open(over & 0x4000_0400 != 0) { marks(these, short) } else { 0 }
}

/// The spares that are made at once.
const SIDE: usize = 16;

/// A run of words of four bytes, in which good strings have taken the places of refused ones.
struct Read {
    x: Zeroizing<Vec<u32>>,
    count: usize,
}

/// Refused strings that wait for their spares, each with its word and its place in the word.
struct Waiting {
    refused: [(usize, usize); SIDE],
    count: usize,
}

/// Where spares come from: the number of the first string that is read, the modulus and the form of the stream.
#[derive(Clone, Copy)]
struct Source {
    first: usize,
    short: bool,
    long: Long,
}

/// The numbers of refused strings, and those of their first blocks of spares.
fn numbered(refused: &[(usize, usize)], from: Source, at: &mut [usize; SIDE], numbers: &mut [Block; SIDE]) {
    for i in 0..refused.len() {
        let entry = refused[i];
        let (word, place) = entry;
        let here = from.first + if from.short { 3 * word + place } else { word };
        at[i] = here;
        numbers[i] = ((1 + 8 * from.short as u128) << 64 | here as u128).to_le_bytes();
    }
}

/// The first good string of a block of spares, or else the spare.
fn good(block: &Block, at: usize, from: Source, cipher: &Option<Cipher>, key: &Kappa) -> u32 {
    match (cipher, long::first_good(block, from.short)) {
        (Some(_), Some(x)) => x,
        _ => long::spare(from.long, key, at, from.short),
    }
}

impl Read {
    /// Reads these words.
    fn all(&mut self, bytes: &[u8], from: Source, cipher: &Option<Cipher>, key: &Kappa) {
        let (mut waiting, words) = (Waiting { refused: [(0, 0); SIDE], count: 0 }, bytes.as_chunks::<4>().0);
        let len = words.len();
        self.count = len;
        load(&mut self.x[..len], words);
        self.x[len..len + RUN].fill(0);
        self.mend(len.div_ceil(RUN), &mut waiting, from, cipher, key);
        if waiting.count > 0 {
            self.spares(&waiting.refused[..waiting.count], from, cipher, key);
        }
    }

    fn refusals(&self, r: usize, short: bool) -> u128 {
        refusals(&self.x.as_chunks::<RUN>().0[r], short)
    }

    fn mend(
        &mut self,
        runs: usize,
        waiting: &mut Waiting,
        from: Source,
        cipher: &Option<Cipher>,
        key: &Kappa,
    ) {
        for r in 0..runs {
            let left = self.refusals(r, from.short);
            self.note((r, left), waiting, from, cipher, key);
        }
    }

    /// Notes the marked strings of run r.
    #[inline(always)]
    fn note(
        &mut self,
        (r, mut left): (usize, u128),
        waiting: &mut Waiting,
        from: Source,
        cipher: &Option<Cipher>,
        key: &Kappa,
    ) {
        while left != 0 {
            let at = left.trailing_zeros() as usize;
            waiting.refused[waiting.count] = (RUN * r + at % RUN, at / RUN);
            waiting.count += 1;
            if waiting.count == SIDE {
                self.spares(&waiting.refused, from, cipher, key);
                waiting.count = 0;
            }
            left &= left - 1;
        }
    }

    /// With AES the first block of spares mostly serves.
    fn spares(&mut self, refused: &[(usize, usize)], from: Source, cipher: &Option<Cipher>, key: &Kappa) {
        let (mut numbers, mut blocks, n) = ([[0u8; 16]; SIDE], [[0u8; 16]; SIDE], refused.len());
        let mut at = [0; SIDE];
        numbered(refused, from, &mut at, &mut numbers);
        if let Some(cipher) = cipher {
            cipher.encrypt(&numbers[..n], &mut blocks[..n]);
        }
        for i in 0..n {
            let (good, (word, place)) = (good(&blocks[i], at[i], from, cipher, key), refused[i]);
            let (x, shift) = (self.x[word], 10 * place);
            self.x[word] = if from.short { x & !(1023 << shift) | good << shift } else { good };
        }
        blocks[..n].as_flattened_mut().zeroize();
    }
}

/// The words of the rows from row d on that follow each other in the sums, as rows of full length do, and the row after
/// them.
fn stretch(job: &Job, len: usize, t: usize, mut d: usize) -> (usize, usize) {
    let (short, first, mut n) = (job.class == 2, d * len, 0);
    while d + t < job.lens.len() && n == (d * len - first) {
        n += if short { (job.at % 3 + job.lens[d + t]).div_ceil(3) } else { job.lens[d + t] };
        d += 1;
    }
    (n, d)
}

#[inline(always)]
fn add_thirds(a: &mut [u32], b: &mut [u32], c: &mut [u32], x: &[u32], w: u32) {
    for i in 0..x.len() {
        a[i] = a[i].wrapping_add((x[i] & 1023).wrapping_mul(w));
        b[i] = b[i].wrapping_add(((x[i] >> 10) & 1023).wrapping_mul(w));
        c[i] = c[i].wrapping_add(((x[i] >> 20) & 1023).wrapping_mul(w));
    }
}

#[inline(always)]
fn add_short(sums: &mut [u32], first: usize, x: &[u32], weight: u32) {
    let (third, n) = (sums.len() / 3, x.len());
    let (a, rest) = sums.split_at_mut(third);
    let (b, c) = rest.split_at_mut(third);
    add_thirds(&mut a[first..][..n], &mut b[first..][..n], &mut c[first..][..n], x, weight & 1023);
}

#[inline(always)]
fn add_long(into: &mut [u64], x: &[u32], weight: u32) {
    for i in 0..x.len() {
        into[i] = into[i].wrapping_add(((x[i] & 0x7f_ffff) as u64).wrapping_mul(weight as u64));
    }
}

/// Adds the strings of word i to the plain sum.
#[inline(always)]
fn add_own(plain: &mut [u64], x: u32, i: usize, short: bool) {
    for k in 0..if short { 3 } else { 1 } {
        let (at, bits) = if short { (3 * i + k, 1023) } else { (i, 0x7f_ffff) };
        plain[at] = plain[at].wrapping_add(((x >> (10 * k)) & bits) as u64);
    }
}

fn add_owns(plain: &mut [u64], x: &[u32], count: usize, short: bool) {
    for i in 0..count {
        add_own(plain, x[i], i, short);
    }
}

fn add_rows(job: &Job, sums: &mut Sums, read: &[u32], t: usize, weight: u32) {
    let (mut from, mut d) = (0, 0);
    while d + t < job.lens.len() {
        let (first, (n, next)) = (d * sums.len, stretch(job, sums.len, t, d));
        if job.class == 2 {
            add_short(&mut sums.short, first, &read[from..from + n], weight);
        } else {
            add_long(&mut sums.words[first..][..n], &read[from..from + n], weight);
        }
        (from, d) = (from + n, next);
    }
}

fn add_residues(job: &Job, sums: &mut Sums, read: &Read, t: usize, weight: u32) {
    add_rows(job, sums, &read.x, t, weight);
    add_owns(&mut sums.plain, &read.x, if job.own { read.count } else { 0 }, job.class == 2);
}

#[inline(always)]
fn add_bytes(into: &mut [u64], from: &[[u8; 8]]) {
    for w in 0..into.len() {
        into[w] ^= u64::from_le_bytes(from[w]);
    }
}

/// Adds one row of words under the logarithm of its weight.
#[inline(always)]
fn add_under(logs: &Logs, sums: &mut Sums, from: &[[u8; 8]], log: usize) {
    let by_weight = sums.by_weight == 1;
    let mut left = if by_weight { 1 } else { logs.exp[log] as u32 };
    while left != 0 {
        let at = if by_weight { log } else { left.trailing_zeros() as usize };
        add_bytes(&mut sums.words[sums.len * at..][..from.len()], from);
        left &= left - 1;
    }
    add_bytes(&mut sums.plain, from);
}

fn add_words(logs: &Logs, job: &Job, sums: &mut Sums, bytes: &[u8], t: usize, log: usize) {
    let (step, mut log, mut from) = (logs.log[job.step.0 as usize] as usize, log % logs.order, 0);
    for d in t..job.lens.len() {
        let n = job.lens[d];
        add_under(logs, sums, bytes[from..from + 8 * n].as_chunks::<8>().0, log);
        (from, log) = (from + 8 * n, log + step);
        if log >= logs.order {
            log -= logs.order;
        }
    }
}

/// Planes of words from a row that holds m planes of whole bytes.
fn planes(m: usize, count: usize, words: &[u64], out: &mut [u64]) {
    let (each, w) = (count.div_ceil(8), count.div_ceil(64));
    out.fill(0);
    for c in 0..m {
        for i in 0..each {
            let at = c * each + i;
            out[c * w + i / 8] |= ((words[at / 8] >> (8 * (at % 8))) & 255) << (8 * (i % 8));
        }
    }
}

fn clear(count: usize, x: &mut [u64]) {
    let w = count.div_ceil(64);
    for c in 0..if count.is_multiple_of(64) { 0 } else { x.len() / w } {
        x[(c + 1) * w - 1] &= (1 << (count % 64)) - 1;
    }
}

fn add_plane(into: &mut [u64], at: usize, words: &[u64], from: usize, len: usize) {
    for i in 0..len {
        into[at + i] ^= words[from + i];
    }
}

/// Adds sum number a to the planes of the bits of its weight.
fn add_planes(e: Small, weight: u8, words: &[u64], a: usize, len: usize, planes: &mut [u64]) {
    for c in 0..e.m {
        add_plane(planes, c * len, words, a * len, if (weight >> c) & 1 == 1 { len } else { 0 });
    }
}

fn by_bits(e: Small, logs: &Logs, sums: &Sums, len: usize, planes: &mut [u64]) {
    for a in 0..sums.words.len() / len {
        let weight = if sums.by_weight == 1 { logs.exp[a] } else { 1 << a };
        add_planes(e, weight, &sums.words, a, len, planes);
    }
}

fn weigh_short(short: &[u32], first: usize, skip: usize, weight: u32, out: &mut [u32]) {
    let third = short.len() / 3;
    for i in 0..out.len() {
        let at = skip + i;
        out[i] = fp::add(out[i], fp::mul(fp::reduce(short[at % 3 * third + first + at / 3]), weight));
    }
}

fn weigh_long(words: &[u64], first: usize, weight: u32, out: &mut [u32]) {
    for i in 0..out.len() {
        out[i] = ring::add(out[i], ring::mul(fq::reduce_word(words[first + i]), weight));
    }
}

/// Adds the rows of residues, each times its power of the step.
fn weigh(job: &Job, sums: &Sums, skip: usize, out: &mut [u32]) {
    let (short, mut weight) = (job.class == 2, 1);
    for d in 0..job.lens.len() {
        if short {
            weigh_short(&sums.short, d * sums.len, skip, weight, out);
            weight = fp::mul(weight, job.step.2);
        } else {
            weigh_long(&sums.words, d * job.lens[0], weight, out);
            weight = ring::mul(weight, job.step.1);
        }
    }
}

fn reduced(plain: &[u64], skip: usize, short: bool, out: &mut [u32]) {
    for i in 0..out.len() {
        let x = plain[skip + i];
        out[i] = if short { fp::reduce_word(x) } else { fq::reduce_word(x) };
    }
}

/// The sum of a job: words by the bits of their weights or residues, and the plain sum in the same form.
pub struct Drawn {
    len: usize,
    words: [Zeroizing<Vec<u64>>; 2],
    values: [Zeroizing<Vec<u32>>; 2],
}

impl Drawn {
    fn broad(job: &Job, sums: &Sums) -> Drawn {
        let len = job.lens[0];
        let mut words =
            [Zeroizing::new(Vec::with_capacity(8 * len)), Zeroizing::new(Vec::with_capacity(len))];
        for i in 0..sums.short.len() {
            words[0].push(sums.short[i] as u64);
        }
        words[1].extend_from_slice(&sums.plain);
        for i in 0..sums.big.len() {
            words[0].push(large::reduce_long(sums.big[i]));
        }
        Drawn { len, words, values: [Zeroizing::new(Vec::new()), Zeroizing::new(Vec::new())] }
    }

    /// take, for values modulo 2^n or the large prime. Points modulo 2^n come modulo 2^32.
    fn take_broad(
        &self,
        e: Small,
        (ring, count, wide): (Ring, usize, bool),
        at: usize,
        by: Option<Units>,
    ) -> Data {
        let (words, len) = (&self.words[by.is_none() as usize], row(e, ring, count, wide));
        if class(ring).0 == 4 {
            let mut out = words[at..at + len].to_vec();
            for i in 0..len {
                out[i] = large::mul(out[i], by.unwrap_or(Units::ONE).4);
            }
            return typed_large(ring, out);
        }
        let Some(by) = by else { return Data::Wide(words[at..at + len].to_vec()) };
        let (parts, columns) = (if wide { e.m } else { 1 }, gr::columns(e, &by.3));
        let lanes = len / parts;
        let (mut out, mut part) = (vec![0u64; e.m * lanes], Zeroizing::new(vec![0u64; e.m * lanes]));
        for d in 0..parts {
            for c in 0..e.m {
                part[c * lanes..(c + 1) * lanes]
                    .copy_from_slice(&words[c * self.len + at + d * lanes..][..lanes]);
            }
            gr::add_scaled(e, &mut out, &part, &columns[d], 32);
        }
        crate::lifts::cut(&mut out, 32);
        if let Ring::L(_) = ring { packed(e, count, out) } else { Data::Wide(out) }
    }

    fn new(e: Small, logs: &Logs, job: &Job, sums: &Sums) -> Drawn {
        if job.class > 2 {
            return Drawn::broad(job, sums);
        }
        let (len, own, short) = (job.lens[0], job.own as usize, job.class == 2);
        let (words, values) = if job.class == 0 { (len, 0) } else { (0, len) };
        let (mut planes, plain) =
            (Zeroizing::new(vec![0; e.m * words]), Zeroizing::new(sums.plain[..own * words].to_vec()));
        let (mut weighed, mut values) =
            (Zeroizing::new(vec![0; values]), Zeroizing::new(vec![0; own * values]));
        if job.class == 0 {
            by_bits(e, logs, sums, len, &mut planes);
        }
        let skip = if short { job.at % 3 } else { 0 };
        weigh(job, sums, skip, &mut weighed);
        reduced(&sums.plain, skip, short, &mut values);
        Drawn { len, words: [planes, plain], values: [weighed, values] }
    }

    /// A vector from unit at on, times a factor, or its plain sum. Bits take a factor only if wide (in E).
    pub fn take(
        &self,
        e: Small,
        (ring, count, wide): (Ring, usize, bool),
        at: usize,
        scale: Option<Units>,
    ) -> Data {
        if class(ring).0 > 2 {
            return self.take_broad(e, (ring, count, wide), at, scale);
        }
        let (plain, scale, kind) = (scale.is_none() as usize, scale.unwrap_or(Units::ONE), class(ring).0);
        let (words, m, w) = (&self.words[plain], if plain == 1 { 1 } else { e.m }, count.div_ceil(64));
        if kind > 0 {
            let mut out = self.values[plain][at..at + row(e, ring, count, false)].to_vec();
            for i in 0..out.len() {
                out[i] = if kind == 2 { fp::mul(out[i], scale.2) } else { ring::mul(out[i], scale.1) };
            }
            return typed(ring, out);
        }
        if ring == Ring::K {
            let (mut out, z) = (Vec::with_capacity(count), K::powers(e));
            for i in 0..count {
                out.push(crate::k::pack(&z, m, words, self.len, at + 4 * i).times(&K::embed(e, scale.0)));
            }
            return Data::K(out);
        }
        let (mut out, mut part) = (vec![0u64; m * w], Zeroizing::new(vec![0u64; m * w]));
        for c in 0..m {
            if wide {
                planes(m, count, &words[c * self.len + at..], &mut part);
                e.add_scaled(&mut out, &part, w, e.mul(scale.0, 1 << c));
            } else {
                out[c * w..(c + 1) * w].copy_from_slice(&words[c * self.len + at..][..w]);
            }
        }
        clear(count, &mut out);
        Data::Words(out)
    }
}

/// Planes of points as count elements of the check ring modulo 2^32, whose lanes are the coefficients of 1, x, x^2, ...
pub fn packed(e: Small, count: usize, mut planes: Vec<u64>) -> Data {
    let (z, lanes, mut out) = (Lam::basis(e), planes.len() / e.m, Vec::with_capacity(count));
    let (each, mut one) = (lanes / if count > 0 { count } else { 1 }, Zeroizing::new(vec![0; 256 * e.m]));
    for i in 0..count {
        for c in 0..e.m {
            one[256 * c..256 * c + each].copy_from_slice(&planes[c * lanes + each * i..][..each]);
        }
        out.push(Lam::pack(&z, &one, 256, 0, 32));
    }
    planes.zeroize();
    Data::L(out)
}

/// Residues modulo the large prime as they are, or as elements of their check ring.
fn typed_large(ring: Ring, mut all: Vec<u64>) -> Data {
    if ring == Ring::Large {
        return Data::Wide(all);
    }
    let mut out = vec![large::Six::default(); all.len() / 6];
    for i in 0..out.len() {
        out[i].0.copy_from_slice(&all[6 * i..6 * i + 6]);
    }
    all.zeroize();
    Data::Large(out)
}

/// Residues as they are, or as elements of their check ring.
pub fn typed(ring: Ring, mut all: Vec<u32>) -> Data {
    if ring == Ring::Residue || ring == Ring::Short {
        return Data::Residues(all);
    }
    let mut out = Data::P(Vec::new());
    if ring == Ring::P26 {
        out = Data::P(fp::elements(&all));
    } else if ring == Ring::F {
        let mut f = vec![F::ZERO; all.len() / fq::DEGREE];
        for i in 0..f.len() {
            f[i].0.copy_from_slice(&all[fq::DEGREE * i..][..fq::DEGREE]);
        }
        out = Data::F(f);
    }
    all.zeroize();
    out
}

fn reduce_short(x: &mut [u32], len: usize) {
    for k in 0..len {
        x[k] = fp::reduce(x[k]);
    }
}

fn reduce_words(x: &mut [u64], len: usize) {
    for k in 0..len {
        x[k] = fq::reduce_word(x[k]) as u64;
    }
}

fn reduce_big(x: &mut [u128]) {
    for k in 0..x.len() {
        x[k] = large::reduce_long(x[k]) as u128;
    }
}

impl Sums {
    fn new(e: Small, logs: &Logs, job: &Job) -> Sums {
        let (kind, rows) = (job.class, job.lens.len());
        let len = if kind == 2 { (job.at % 3 + job.lens[0]).div_ceil(3) } else { job.lens[0] };
        let by_weight = len * logs.order <= BY_WEIGHT;
        let first = if by_weight { logs.order } else { e.m };
        let words = Zeroizing::new(vec![0; [first, rows, 0, 0, 0][kind] * len]);
        let short = Zeroizing::new(vec![0; [0, 0, 3 * rows, e.m, 0][kind] * len]);
        let plain = Zeroizing::new(vec![0; job.own as usize * [1, 1, 3, 1, 0][kind] * len]);
        let big = Zeroizing::new(vec![0; (kind == 4) as usize * len]);
        Sums { len, by_weight: by_weight as usize, words, short, plain, big }
    }

    fn reduce(&mut self, class: usize, long: bool) {
        let (short, words) = (self.short.len(), self.words.len());
        reduce_short(&mut self.short, if class == 2 { short } else { 0 });
        reduce_words(&mut self.words, if long && class == 1 { words } else { 0 });
    }
}

fn reduce(jobs: &[Job], sums: &mut [Sums], long: bool) {
    for i in 0..jobs.len() {
        sums[i].reduce(jobs[i].class, long);
    }
}

fn reduce_large(sums: &mut [Sums], count: usize) {
    for i in 0..count {
        reduce_big(&mut sums[i].big);
    }
}

/// Empty sums, and the longest row of the last two classes.
fn empty(e: Small, logs: &Logs, jobs: &[Job]) -> (Vec<Sums>, usize) {
    let (mut sums, mut most) = (Vec::new(), 0);
    for i in 0..jobs.len() {
        let one = Sums::new(e, logs, &jobs[i]);
        most = most.max((jobs[i].class > 2) as usize * one.len);
        sums.push(one);
    }
    (sums, most)
}

fn broads(e: Small, tables: &[Table], count: usize) -> Vec<Broad> {
    let mut out = Vec::new();
    for k in 0..count {
        out.push(Broad::new(e, &tables[k]));
    }
    out
}

fn count_up(numbers: &mut Vec<Block>, first: usize, count: usize) {
    for b in 0..count {
        numbers.push(((first + b) as u128).to_le_bytes());
    }
}

/// The numbers of all blocks of these ranges, and the greater of room and their counts.
fn counted(ranges: &[Range], mut room: usize) -> (Vec<Block>, usize) {
    let mut numbers = Vec::new();
    for k in 0..ranges.len() {
        room = room.max(ranges[k].count);
        count_up(&mut numbers, ranges[k].first, ranges[k].count);
    }
    (numbers, room)
}

/// The ranges and the numbers of their blocks for each t, the longest range and the most blocks.
struct Layout {
    by_t: Vec<Vec<Range>>,
    numbers: Vec<Vec<Block>>,
    room: usize,
    all: usize,
}

impl Layout {
    fn new(jobs: &[Job], count: usize) -> Layout {
        let (mut by_t, mut numbers, mut room, mut all) = (Vec::new(), Vec::new(), 0, 0);
        for t in 0..count {
            let here = ranges(jobs, t);
            let (these, most) = counted(&here, room);
            (room, all) = (most, all.max(these.len()));
            by_t.push(here);
            numbers.push(these);
        }
        Layout { by_t, numbers, room, all }
    }
}

fn serves(jobs: &[Job], set: Set) -> bool {
    let mut holds = false;
    for i in 0..jobs.len() {
        holds |= jobs[i].family.holds(set);
    }
    holds
}

/// The places of the seeds that a job reads.
fn used(keys: &Keys, jobs: &[Job]) -> Vec<usize> {
    let mut out = Vec::new();
    for at in 0..keys.sets.len() {
        if serves(jobs, keys.sets[at]) {
            out.push(at);
        }
    }
    out
}

/// Whether one call serves all ranges, as it does if most seeds read them all.
fn at_once(long: Long, meets: Set, jobs: &[Job]) -> bool {
    let mut once = aes!(long);
    for i in 0..jobs.len() {
        once &= meets != 0 || jobs[i].family == jobs[0].family;
    }
    once
}

/// What stays fixed in a pass.
struct Course {
    e: Small,
    logs: Logs,
    long: Long,
    meets: Set,
    once: bool,
    broad: Vec<Broad>,
    layout: Layout,
}

/// What a pass writes.
struct Work {
    sums: Vec<Sums>,
    reader: Reader,
    bytes: Fill,
    residues: Read,
    x: Zeroizing<Vec<u32>>,
    /// The weights of the present seed, and the residues that were read last.
    weights: Vec<(usize, u32, u32)>,
    far: Vec<(Element, u64)>,
    last: (usize, usize, usize),
}

/// A job in a range: its number, t, the first block of the range and the bytes before it.
#[derive(Clone, Copy)]
struct Visit {
    i: usize,
    t: usize,
    first: usize,
    skip: usize,
}

fn weights(tables: &[Table], set: Set, out: &mut [(usize, u32, u32)]) {
    for k in 0..tables.len() {
        out[k] = tables[k].of(set);
    }
}

fn far(e: Small, broad: &[Broad], set: Set, out: &mut [(Element, u64)]) {
    for k in 0..broad.len() {
        out[k] = broad[k].of(e, set);
    }
}

fn cipher(long: Long, key: &Kappa) -> Option<Cipher> {
    if aes!(long) { Some(aes!(long, *key)) } else { None }
}

impl Work {
    /// Reads the blocks of a range, unless they are there.
    fn pour(&mut self, read: bool, range: &Range, cipher: &Option<Cipher>, key: &Kappa) {
        if read {
            return;
        }
        match cipher {
            Some(c) => c.pour(range.first as u64, range.count, &mut self.bytes),
            None => self.reader.pour(key, range.first, range.count, &mut self.bytes),
        }
    }

    fn words(&mut self, course: &Course, job: &Job, v: Visit) {
        let (log, from) = (self.weights[job.table].0, v.skip + 8 * (job.at - 2 * v.first));
        add_words(&course.logs, job, &mut self.sums[v.i], &self.bytes.0.as_flattened()[from..], v.t, log);
    }

    fn broad(&mut self, course: &Course, job: &Job, v: Visit, key: &Kappa) {
        let (each, weight) = (EACH[job.class], self.far[job.table]);
        let from = &self.bytes.0.as_flattened()[v.skip + 16 / each * (job.at - each * v.first)..];
        if job.class == 4 {
            add_large(job, &mut self.sums[v.i], from, weight.1, course.long, key);
        } else {
            add_numbers(course.e, job, &mut self.sums[v.i], from, v.t, weight.0, &mut self.x);
        }
    }

    /// Reads the residues of a job, unless they were read last.
    fn read(&mut self, long: Long, job: &Job, v: Visit, cipher: &Option<Cipher>, key: &Kappa) {
        let (kind, at) = (job.class, job.at);
        let (each, len, head) = (2 * kind - 1, job.units(v.t), 4 * v.first);
        let (from, to) = (at / each - head, (at + len).div_ceil(each) - head);
        if self.last != (at, len, kind) {
            let bytes = &self.bytes.0.as_flattened()[v.skip + 4 * from..v.skip + 4 * to];
            self.residues.all(bytes, Source { first: at - at % each, short: kind == 2, long }, cipher, key);
            self.last = (at, len, kind);
        }
    }

    fn job(&mut self, course: &Course, job: &Job, v: Visit, cipher: &Option<Cipher>, key: &Kappa) {
        if job.class == 0 {
            self.words(course, job, v);
        } else if job.class > 2 {
            self.broad(course, job, v, key);
        } else {
            let weight = self.weights[job.table];
            self.read(course.long, job, v, cipher, key);
            let weight = [weight.1, weight.2][job.class - 1];
            add_residues(job, &mut self.sums[v.i], &self.residues, v.t, weight);
        }
    }

    fn range(
        &mut self,
        course: &Course,
        jobs: &[Job],
        (set, t, r): (Set, usize, usize),
        cipher: &Option<Cipher>,
        key: &Kappa,
    ) {
        let (range, mut read) = (&course.layout.by_t[t][r], course.once);
        let skip = range.skip(course.once);
        for k in 0..range.jobs.len() {
            let i = range.jobs[k];
            if jobs[i].family.holds(set) {
                self.pour(read, range, cipher, key);
                read = true;
                self.job(course, &jobs[i], Visit { i, t, first: range.first, skip }, cipher, key);
            }
        }
    }

    fn ranges(&mut self, course: &Course, jobs: &[Job], set: Set, cipher: &Option<Cipher>, key: &Kappa) {
        let t = (set & course.meets).count_ones() as usize;
        self.bytes.encrypt(course.once, cipher, &course.layout.numbers[t]);
        for r in 0..course.layout.by_t[t].len() {
            self.range(course, jobs, (set, t, r), cipher, key);
        }
    }

    /// Adds the pieces of seed number n.
    fn seed(&mut self, course: &Course, tables: &[Table], jobs: &[Job], (n, set): (usize, Set), key: &Kappa) {
        let cipher = cipher(course.long, key);
        weights(tables, set, &mut self.weights);
        far(course.e, &course.broad, set, &mut self.far);
        self.last = (0, 0, 0);
        self.ranges(course, jobs, set, &cipher, key);
        if (n + 1) % SPANS[1] == 0 || (n + 1) % SPANS[0] == 0 {
            reduce(jobs, &mut self.sums, (n + 1) % SPANS[0] == 0);
        }
        reduce_large(&mut self.sums, if (n + 1) % SPAN == 0 { jobs.len() } else { 0 });
    }
}

/// The keys of the streams of LANES seeds.
struct Derived {
    start: [u64; 25],
    states: States,
    kappa: Zeroizing<[Kappa; LANES]>,
}

impl Derived {
    /// Derives the next keys if seed number n needs them.
    fn turn(&mut self, keys: &Keys, name: &Digest, used: &[usize], n: usize) {
        if n.is_multiple_of(LANES) {
            let end = used.len().min(n + LANES);
            derive(keys, &self.start, name, &used[n..end], &mut self.states, &mut self.kappa[..]);
        }
    }
}

fn pass(
    work: &mut Work,
    derived: &mut Derived,
    course: &Course,
    (keys, name): (&Keys, &Digest),
    tables: &[Table],
    jobs: &[Job],
) {
    let used = used(keys, jobs);
    for n in 0..used.len() {
        derived.turn(keys, name, &used, n);
        work.seed(course, tables, jobs, (n, keys.sets[used[n]]), &derived.kappa[n % LANES]);
    }
}

fn drawn(e: Small, logs: &Logs, jobs: &[Job], sums: &[Sums]) -> Vec<Drawn> {
    let mut out = Vec::with_capacity(jobs.len());
    for i in 0..jobs.len() {
        out.push(Drawn::new(e, logs, &jobs[i], &sums[i]));
    }
    out
}

/// The sums of all jobs, from the streams under a label, as the state of KMAC after it, and a name. The caller
/// wipes the stack.
pub fn sweep(
    keys: &Keys,
    (prefix, name): (&[u64; 25], &Digest),
    meets: Set,
    tables: &[Table],
    jobs: &[Job],
) -> Vec<Drawn> {
    let (e, logs, long) = (keys.terms.small(), Logs::new(keys.terms.small()), keys.terms.long);
    let (sums, most) = empty(e, &logs, jobs);
    let broad = broads(e, tables, if most > 0 { tables.len() } else { 0 });
    let layout = Layout::new(jobs, if meets == 0 { 1 } else { keys.terms.f + 1 });
    let mut work = Work {
        sums,
        reader: Reader::new(long),
        bytes: Fill(Zeroizing::new(vec![[0; 16]; layout.all])),
        residues: Read { x: Zeroizing::new(vec![0; 4 * layout.room + 2 * RUN]), count: 0 },
        x: Zeroizing::new(vec![0; most]),
        weights: vec![(0, 0, 0); tables.len()],
        far: vec![(gr::ONE, 1); broad.len()],
        last: (0, 0, 0),
    };
    let mut derived =
        Derived { start: *prefix, states: States::new(), kappa: Zeroizing::new([[0; 64]; LANES]) };
    let course = Course { e, logs, long, meets, once: at_once(long, meets, jobs), broad, layout };
    pass(&mut work, &mut derived, &course, (keys, name), tables, jobs);
    drawn(e, &course.logs, jobs, &work.sums)
}

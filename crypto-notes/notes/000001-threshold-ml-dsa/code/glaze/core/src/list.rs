//! The numbered rows of specs/glaze-centred.md, the list of rows and sets that a key may sign at, and the entry that a
//! party stores for one set and row (sections 2 and 3).
use crate::comb;
use crate::dealer::Member;
use crate::draw;
use crate::draw::Draw;
use crate::key;
use crate::key::Rest;
use crate::params;
use crate::params::Format;
use crate::params::Row;
use crate::ring::Int;
use crate::ring::N;
use crate::session::Key;
use zeroize::Zeroize;

/// A format and the widths of a key.
type Kind = (Format, [i64; 2]);
const G65: Kind = (Format::MlDsa65, params::WIDTHS_65);
const ONE: Kind = (Format::MlDsa87, params::WIDTHS_ONE_87);
const RIME: Kind = (Format::MlDsa87, params::WIDTHS_RIME_87);

/// A row as the tables print it: T, N and T'; dev1, dev2 and dev0; B and Lambda.
#[allow(clippy::too_many_arguments)]
const fn listed(
    number: u8,
    kind: Kind,
    size: [usize; 3],
    cell_bits: u32,
    dev: [i64; 3],
    test: [i64; 2],
    chain: usize,
    per_block: usize,
    bar: i64,
) -> Row {
    Row {
        format: kind.0,
        t: size[0],
        n: size[1],
        signers: size[2],
        widths: kind.1,
        dev1: dev[0],
        dev2: dev[1],
        b: test[0],
        level: test[1],
        chain,
        cell_bits,
        per_block,
        number,
        dev0: dev[2],
        bar,
    }
}

/// The 28 centred rows and the 22 plain rows that a list may name.
pub const ROWS: [Row; 50] = [
    listed(1, G65, [5, 7, 5], 11, [112_500, 24_000, 45_000], [798, 1751], 11, 6, 4038),
    listed(2, G65, [6, 9, 6], 11, [117_500, 25_000, 50_000], [880, 2090], 12, 8, 3984),
    listed(3, G65, [7, 10, 7], 11, [115_000, 25_000, 50_000], [969, 2465], 13, 12, 3997),
    listed(4, G65, [8, 12, 8], 11, [120_000, 25_500, 50_000], [1045, 2826], 14, 17, 3945),
    listed(5, G65, [9, 13, 9], 11, [120_000, 26_000, 55_000], [1106, 3161], 15, 24, 3906),
    listed(6, G65, [11, 15, 11], 11, [125_000, 27_000, 50_000], [1197, 3764], 17, 44, 3764),
    listed(7, G65, [13, 19, 13], 11, [130_000, 28_000, 50_000], [1327, 4518], 19, 95, 3553),
    listed(8, G65, [13, 19, 14], 11, [125_000, 26_500, 55_000], [1084, 3846], 17, 48, 3807),
    listed(9, G65, [13, 19, 16], 11, [120_000, 25_500, 55_000], [890, 3392], 16, 31, 3940),
    listed(10, G65, [13, 19, 19], 11, [117_500, 25_000, 45_000], [758, 3164], 15, 24, 3983),
    listed(11, G65, [14, 20, 14], 11, [130_000, 28_000, 50_000], [1384, 4881], 20, 136, 3554),
    listed(12, G65, [17, 25, 17], 11, [135_000, 29_000, 60_000], [1533, 5930], 23, 388, 3212),
    listed(13, G65, [17, 25, 18], 11, [130_000, 28_000, 50_000], [1250, 5005], 20, 154, 3574),
    listed(14, G65, [17, 25, 19], 11, [127_500, 27_500, 55_000], [1107, 4570], 19, 100, 3645),
    listed(15, G65, [17, 25, 21], 11, [125_000, 26_500, 50_000], [961, 4189], 18, 68, 3824),
    listed(16, G65, [17, 25, 25], 11, [122_500, 26_000, 50_000], [810, 3877], 17, 50, 3892),
    listed(17, G65, [8, 8, 8], 11, [112_500, 24_000, 50_000], [774, 2102], 12, 8, 4036),
    listed(18, G65, [12, 12, 12], 11, [117_500, 25_500, 50_000], [905, 2986], 15, 20, 3950),
    listed(19, G65, [16, 16, 16], 11, [122_500, 26_500, 50_000], [1012, 3844], 17, 48, 3851),
    listed(20, G65, [17, 17, 17], 11, [125_000, 26_500, 55_000], [1032, 4038], 18, 58, 3815),
    listed(21, G65, [20, 20, 20], 11, [127_500, 27_500, 55_000], [1094, 4635], 19, 106, 3664),
    listed(22, ONE, [13, 19, 13], 11, [110_000, 25_000, 50_000], [966, 3312], 16, 28, 3770),
    listed(23, ONE, [17, 25, 17], 11, [110_000, 26_500, 50_000], [1100, 4297], 18, 76, 3402),
    listed(24, ONE, [17, 17, 17], 11, [105_000, 24_000, 45_000], [748, 2952], 15, 20, 3924),
    listed(25, RIME, [13, 19, 13], 11, [105_000, 23_000, 45_000], [715, 2468], 13, 12, 4005),
    listed(26, RIME, [17, 25, 17], 11, [110_000, 24_500, 45_000], [806, 3175], 15, 25, 3858),
    listed(27, RIME, [17, 25, 25], 11, [100_000, 21_500, 45_000], [452, 2212], 13, 9, 4064),
    listed(28, RIME, [17, 17, 17], 11, [105_000, 22_500, 40_000], [550, 2189], 13, 9, 4032),
    listed(101, G65, [5, 7, 5], 10, [115_000, 20_250, 0], [910, 2000], 12, 8, 0),
    listed(102, G65, [6, 9, 6], 10, [117_500, 20_750, 0], [1030, 2440], 13, 12, 0),
    listed(103, G65, [7, 10, 7], 10, [120_000, 21_250, 0], [1100, 2790], 14, 18, 0),
    listed(104, G65, [8, 12, 8], 10, [122_500, 22_000, 0], [1190, 3210], 15, 28, 0),
    listed(105, G65, [9, 13, 9], 10, [125_000, 22_500, 0], [1250, 3560], 16, 41, 0),
    listed(106, G65, [11, 15, 11], 10, [127_500, 23_500, 0], [1360, 4260], 18, 90, 0),
    listed(107, G65, [13, 19, 13], 10, [132_500, 24_250, 0], [1520, 5150], 21, 249, 0),
    listed(108, G65, [13, 19, 19], 11, [120_000, 21_250, 0], [858, 3569], 16, 39, 0),
    listed(109, G65, [14, 20, 14], 10, [132_500, 24_750, 0], [1570, 5520], 22, 375, 0),
    listed(110, G65, [17, 25, 18], 11, [132_500, 24_000, 0], [1399, 5583], 22, 372, 0),
    listed(111, G65, [17, 25, 25], 11, [122_500, 22_000, 0], [931, 4435], 19, 95, 0),
    listed(112, G65, [8, 8, 8], 10, [115_000, 20_500, 0], [890, 2410], 13, 12, 0),
    listed(113, G65, [12, 12, 12], 10, [122_500, 22_000, 0], [1040, 3420], 16, 35, 0),
    listed(114, G65, [16, 16, 16], 10, [127_500, 23_250, 0], [1160, 4390], 19, 100, 0),
    listed(115, G65, [20, 20, 20], 10, [130_000, 24_500, 0], [1260, 5310], 21, 296, 0),
    listed(116, ONE, [13, 19, 13], 11, [115_000, 22_750, 0], [1115, 3812], 17, 59, 0),
    listed(117, ONE, [17, 25, 17], 11, [120_000, 23_750, 0], [1287, 5006], 20, 228, 0),
    listed(118, RIME, [13, 19, 13], 11, [112_500, 21_250, 0], [808, 2781], 14, 18, 0),
    listed(119, RIME, [13, 19, 19], 11, [105_000, 19_500, 0], [466, 1975], 12, 8, 0),
    listed(120, RIME, [17, 25, 17], 11, [120_000, 22_750, 0], [908, 3565], 16, 47, 0),
    listed(121, RIME, [17, 25, 25], 11, [107_500, 20_250, 0], [496, 2418], 13, 12, 0),
    listed(122, RIME, [17, 17, 17], 11, [110_000, 20_750, 0], [619, 2456], 13, 13, 0),
];

/// The row with this number.
pub fn row(number: u8) -> Option<Row> {
    let mut found = None;
    for i in 0..ROWS.len() {
        if ROWS[i].number == number {
            found = Some(ROWS[i]);
        }
    }
    found
}

fn format_byte(format: Format) -> u8 {
    match format {
        Format::MlDsa65 => 65,
        Format::MlDsa87 => 87,
    }
}

/// The name of a row, which feeds the trials of the test of a file.
pub fn name(row: &Row) -> [u8; 16] {
    let mut out = [0u8; 16];
    out[0] = format_byte(row.format);
    out[1] = row.cell_bits as u8;
    out[2..4].copy_from_slice(&(row.signers as u16).to_le_bytes());
    out[4..8].copy_from_slice(&(row.dev1 as u32).to_le_bytes());
    out[8..12].copy_from_slice(&(row.dev2 as u32).to_le_bytes());
    out[12..].copy_from_slice(&(row.dev0 as u32).to_le_bytes());
    out
}

/// The record of a row: each number that a pool reads, in 8 bytes.
pub fn record(row: &Row) -> [u8; 168] {
    let d = params::derive(row);
    let numbers = [
        row.number as i64,
        format_byte(row.format) as i64,
        row.widths[0],
        row.widths[1],
        row.t as i64,
        row.n as i64,
        row.signers as i64,
        row.cell_bits as i64,
        row.dev1,
        row.dev2,
        row.dev0,
        row.b,
        row.level,
        row.chain as i64,
        row.per_block as i64,
        row.bar,
        d.m0,
        d.b,
        d.half_b2_units,
        d.level,
        comb::far(d.level, d.window) as i64,
    ];
    let mut out = [0u8; 168];
    for i in 0..numbers.len() {
        out[8 * i..8 * i + 8].copy_from_slice(&(numbers[i] as u64).to_le_bytes());
    }
    out
}

/// The rows at which a key may sign and the signer sets that it serves, named before the deal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct List {
    rows: Vec<u8>,
    sets: Vec<u32>,
}

impl List {
    /// CheckList. The class of the key is that of the given row: its format, widths, T and N. A set has bit i for party
    /// i, and no sets at all stand for all sets of the listed sizes.
    pub fn new(class: &Row, rows: &[u8], sets: &[u32]) -> Option<List> {
        let (mut ok, mut centred, mut sizes) = (rows.len() < 256, false, 0u64);
        for i in 0..rows.len() {
            ok &= i == 0 || rows[i - 1] < rows[i];
            match row(rows[i]) {
                Some(r) => {
                    ok &= r.format == class.format
                        && r.widths == class.widths
                        && r.t == class.t
                        && r.n == class.n;
                    centred |= r.centred();
                    sizes |= 1 << r.signers;
                }
                None => ok = false,
            }
        }
        for i in 0..sets.len() {
            ok &= i == 0 || sets[i - 1] < sets[i];
            ok &= class.n < 32 && sets[i] >> (class.n % 32) == 0 && sizes >> ones(sets[i]) & 1 == 1;
        }
        if ok && centred { Some(List { rows: rows.to_vec(), sets: sets.to_vec() }) } else { None }
    }

    /// The numbers of the rows.
    pub fn rows(&self) -> &[u8] {
        &self.rows
    }

    /// The listed sets; none stand for all sets of the listed sizes.
    pub fn sets(&self) -> &[u32] {
        &self.sets
    }

    /// Whether the list names this row and this set, which has the row's size.
    pub fn serves(&self, row: &Row, set: &[usize]) -> bool {
        let listed = self.sets.is_empty() || self.sets.contains(&mask(set));
        self.rows.contains(&row.number) && set.len() == row.signers && listed
    }

    /// Writes the seed of the deal: its first 32 bytes serve at N = T, and all 64 for N > T.
    pub fn seed(&self, fresh: &[u8; 32], out: &mut [u8; 64]) {
        ct::wiped!(1 << 13, { self.expand(fresh, out) })
    }

    fn expand(&self, fresh: &[u8; 32], out: &mut [u8; 64]) {
        let mut rows = vec![self.rows.len() as u8];
        rows.extend_from_slice(&self.rows);
        let mut sets = (self.sets.len() as u32).to_le_bytes().to_vec();
        for i in 0..self.sets.len() {
            sets.extend_from_slice(&self.sets[i].to_le_bytes());
        }
        Draw::new("glaze/deal-list", &[fresh, &rows, &sets]).fill(out);
    }
}

fn ones(x: u32) -> u32 {
    let mut n = 0;
    for i in 0..32u32 {
        n += x >> i & 1;
    }
    n
}

/// The scale D of the shares and rests of a row's class: lcm(1, ..., N - T + 1).
pub fn scale(row: &Row) -> i64 {
    let mut d = 1;
    for step in 2..row.n - row.t + 2 {
        let (m, mut next) = (step as i64, d);
        while next % m != 0 {
            next += d;
        }
        d = next;
    }
    d
}

/// A set as an integer, with bit i for party i below 32.
pub fn mask(set: &[usize]) -> u32 {
    let mut m = 0u32;
    for i in 0..set.len() {
        let j = set[i] as u32;
        if j < 32 {
            m |= 1 << j;
        }
    }
    m
}

/// The version of an entry's form, of the tests of load and key::from_dealer, and of the rows here and in params. A build
/// that changes one raises it, unless it only adds a test that each dealer of this version has made. A change of the check
/// also raises keys::VERSION of glaze-joined and store::VERSION of glaze-keygen.
pub const VERSION: u8 = 1;

/// What a party stores for one listed set and row, in secret and unchanged. It is wiped when it is dropped.
pub struct Entry {
    /// The version under which the dealer made it.
    pub version: u8,
    /// The party's number.
    pub id: usize,
    /// The row's number.
    pub row: u8,
    /// The signer set, rising.
    pub set: Vec<usize>,
    /// The share, times the scale.
    pub share: Vec<Int>,
    /// The rest, times the scale.
    pub rest: Vec<Int>,
    /// The scale D.
    pub scale: i64,
    /// kappa_0..kappa_127, in the 4 bytes that the digest reads.
    pub kappa: Box<[i32; N / 2]>,
    /// The pair keys, by party, with the own key at id. The digest covers only those of the set's members.
    pub pairs: Vec<[u8; 32]>,
    /// The digest over these and the key's name. It finds faults only, and it is as secret as the share.
    pub digest: Box<[u8; 64]>,
}

impl Drop for Entry {
    fn drop(&mut self) {
        self.share.zeroize();
        self.rest.zeroize();
        self.kappa.zeroize();
        self.pairs.zeroize();
        self.digest.zeroize();
    }
}

fn values(x: &[Int]) -> Vec<u8> {
    let mut out = Vec::with_capacity(8 * N * x.len());
    for j in 0..x.len() {
        for i in 0..N {
            out.extend_from_slice(&(x[j][i] as u64).to_le_bytes());
        }
    }
    out
}

/// H_glaze/entry of an entry under the key named g. Each member of the set has a pair key, and the party its own key.
fn digest(g: &[u8; 64], e: &Entry) -> [u8; 64] {
    let (mut share, mut rest) = (values(&e.share), values(&e.rest));
    let mut kappa = Vec::with_capacity(4 * N / 2);
    for t in 0..N / 2 {
        kappa.extend_from_slice(&(e.kappa[t] as u32).to_le_bytes());
    }
    let mut pairs = Vec::with_capacity(32 * e.set.len());
    for i in 0..e.set.len() {
        pairs.extend_from_slice(&e.pairs[e.set[i]]);
    }
    let (set, scale) = (mask(&e.set).to_le_bytes(), (e.scale as u32).to_le_bytes());
    let parts: [&[u8]; 10] =
        [g, &[e.version], &[e.id as u8], &[e.row], &set, &scale, &share, &rest, &kappa, &pairs];
    let out = draw::labelled("glaze/entry", &parts).digest64();
    share.zeroize();
    rest.zeroize();
    kappa.zeroize();
    pairs.zeroize();
    out
}

/// The entry of a member whose rest passed the check at this row with this kappa.
pub(crate) fn entry(g: &[u8; 64], row: u8, set: &[usize], m: &Member, kappa: &Int) -> Entry {
    let mut e = Entry {
        version: VERSION,
        id: m.id,
        row,
        set: set.to_vec(),
        share: m.share.clone(),
        rest: m.rest.clone(),
        scale: m.scale,
        kappa: Box::new([0; N / 2]),
        pairs: m.pairs.clone(),
        digest: Box::new([0; 64]),
    };
    for t in 0..N / 2 {
        e.kappa[t] = kappa[t] as i32;
    }
    *e.digest = digest(g, &e);
    e
}

/// Why an entry does not load.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Load {
    /// The entry has another version, the list names no such row or set, or lengths or scale are not the row's.
    Unlisted,
    /// The digest fails: the store is damaged, or the key's name is another one. A sound copy may serve again.
    Damaged,
    /// Under a true digest the share is long or at N = T not the rest, or the key check fails or gives another kappa:
    /// the dealer or the build is faulty. Only this refusal, once a second run confirms it, leads to a written stop.
    Faulty,
}

/// Whether an entry of the scaled share reaches 2^40 in size, which no dealt share does.
pub(crate) fn long(share: &[Int]) -> bool {
    let mut over = 0i64;
    for j in 0..share.len() {
        for i in 0..N {
            over |= (share[j][i].wrapping_add((1 << 40) - 1) as u64 >= (1 << 41) - 1) as i64;
        }
    }
    over != 0
}

/// Zero just if the two vectors, of one length, are equal.
pub(crate) fn differences(x: &[Int], y: &[Int]) -> i64 {
    let mut apart = 0;
    for j in 0..x.len() {
        for i in 0..N {
            apart |= x[j][i] ^ y[j][i];
        }
    }
    apart
}

/// Whether the rest is zero beside a share that is not. Such a key would sign with no rejection.
pub(crate) fn bare(share: &[Int], rest: &[Int]) -> bool {
    key::blank(rest) & !key::blank(share)
}

/// The key of a party for one set and row, from its entry under the key named g. It tests the version, the list, the
/// digest, the size of the share and at N = T that it is the rest, and runs the key check, which must give the
/// dealer's kappa.
pub fn load(g: &[u8; 64], list: &List, mut e: Entry) -> Result<Key, Load> {
    ct::wiped!(1 << 18, { load_entry(g, list, &mut e) })
}

fn load_entry(g: &[u8; 64], list: &List, e: &mut Entry) -> Result<Key, Load> {
    if e.version != VERSION {
        return Err(Load::Unlisted);
    }
    let row = row(e.row).ok_or(Load::Unlisted)?;
    let polys = row.format.l() + row.format.k();
    let mut fits = list.serves(&row, &e.set) && e.set.contains(&e.id) && e.pairs.len() == row.n;
    fits &= e.share.len() == polys && e.rest.len() == polys && e.scale == scale(&row);
    for i in 0..e.set.len() {
        fits &= e.set[i] < row.n && (i == 0 || e.set[i - 1] < e.set[i]);
    }
    if !fits {
        return Err(Load::Unlisted);
    }
    let made = digest(g, e);
    let mut differ = 0u8;
    for i in 0..64 {
        differ |= made[i] ^ e.digest[i];
    }
    if ct::open(differ != 0) {
        return Err(Load::Damaged);
    }
    if ct::open(long(&e.share)) {
        return Err(Load::Faulty);
    }
    if ct::open((row.n == row.t) & (differences(&e.share, &e.rest) != 0)) {
        return Err(Load::Faulty);
    }
    let d = params::derive(&row);
    let rest = Rest { x: core::mem::take(&mut e.rest), scale: e.scale };
    let mut half = [0i64; N / 2];
    for t in 0..N / 2 {
        half[t] = e.kappa[t] as i64;
    }
    let kappa = match key::design(&row, &d, &rest) {
        Ok((kappa, _)) => kappa,
        Err(_) => return Err(Load::Faulty),
    };
    let mut other = 0i64;
    for t in 0..N / 2 {
        other |= kappa[t] ^ half[t];
    }
    if ct::open(other != 0) {
        return Err(Load::Faulty);
    }
    Ok(Key {
        id: e.id,
        share: core::mem::take(&mut e.share),
        scale: e.scale,
        tested: key::shape(&row, &d, rest, key::self_adjoint(&half)),
        pairs: core::mem::take(&mut e.pairs),
        set: e.set.clone(),
        group: *g,
        list: Some(Box::new(list.clone())),
    })
}

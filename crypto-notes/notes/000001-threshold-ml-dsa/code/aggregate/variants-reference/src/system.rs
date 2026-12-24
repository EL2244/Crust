//! The systems of the four forms: layouts, levels and keys (variants 1 and 2; any 1 and 6).
use crate::inner_hash::Seven;
use shared::class::OuterLevel;

/// The version byte of unregistered keys.
pub const ANY: u8 = 0x79;

/// A system, or the middle system of a class of the tree.
#[derive(Clone)]
pub struct System {
    /// The version byte.
    pub version: u8,
    /// The system byte. A middle system has none.
    pub byte: Option<u8>,
    /// nu + ht (lc in the tree), and nu.
    pub class: [usize; 2],
    /// The count k of inner or middle proofs.
    pub k: usize,
    /// MU, MR and lty.
    pub stack: [usize; 3],
    /// The layout.
    pub layout: Layout,
    /// gm. The form near category 3 and the middle systems have none.
    pub gm: Option<usize>,
    /// The levels. Those of a middle system have ecap in the last place.
    pub levels: &'static [OuterLevel],
    /// The count of statement words after the accumulator.
    pub after: usize,
}

/// mu, lu, nb, na, m, sl and cut.
#[derive(Clone, Copy)]
#[allow(missing_docs, reason = "the names of tools 5, and lu, the bits of an instance in its bank")]
pub struct Layout {
    pub mu: usize,
    pub lu: usize,
    pub nb: usize,
    pub na: usize,
    pub m: usize,
    pub sl: usize,
    pub cut: usize,
}

impl Layout {
    fn new([mu, lu, nb, na, m, sl, cut]: [usize; 7]) -> Layout {
        Layout { mu, lu, nb, na, m, sl, cut }
    }
    /// top.
    pub fn top(&self) -> usize {
        (1 << self.mu) - self.cut
    }
    /// lf.
    pub fn lf(&self) -> usize {
        (self.nb + self.na).next_power_of_two().ilog2() as usize
    }
    /// logical(p).
    pub fn logical<T: Copy>(&self, p: &[T]) -> Vec<T> {
        [&p[self.lu..self.lu + 6], &p[..self.lu], &p[self.lu + 6..]].concat()
    }
}

type Levels = &'static [OuterLevel];
// Lists of levels that several systems share. The letters are this file's own.
const A: Levels = &[(6, 11, 411, 21), (5, 15, 86, 16)];
const B: Levels = &[(6, 8, 342, 30), (5, 13, 402, 19)];
const C: Levels = &[(6, 11, 214, 22), (5, 16, 86, 15)];
const D: Levels = &[(6, 8, 342, 30), (5, 12, 86, 20)];
const E: Levels = &[(6, 9, 218, 26), (4, 12, 86, 20), (4, 16, 150, 15)];
const F: Levels = &[(6, 8, 87, 30), (4, 10, 86, 24), (4, 13, 402, 19)];
const G: Levels = &[(6, 8, 87, 30), (4, 10, 86, 24), (4, 14, 151, 17)];

/// A row for two systems: the small one's byte, nu, k, (MU, MR), the layout with no lu, gm and both lists of levels.
type Row = (u8, usize, usize, [usize; 2], [usize; 6], usize, [Levels; 2]);
const RING: [Row; 6] = [
    (17, 8, 1, [20, 18], [20, 128, 1, 18, 8, 393_216], 401, [A, B]),
    (113, 10, 1, [20, 19], [20, 149, 1, 19, 8, 294_912], 401, [A, B]),
    (25, 12, 1, [21, 19], [20, 179, 1, 19, 9, 131_072], 465, [C, &[(6, 9, 213, 27), (5, 14, 87, 17)]]),
    (
        21,
        8,
        4,
        [22, 21],
        [22, 510, 2, 21, 9, 1_572_864],
        465,
        [&[E[0], (4, 13, 89, 18), (4, 15, 150, 16)], G],
    ),
    (117, 10, 4, [22, 21], [22, 593, 2, 21, 9, 1_179_648], 465, [E, F]),
    (121, 12, 4, [22, 21], [22, 713, 2, 21, 10, 589_824], 18, [&[E[0], (4, 13, 89, 18), E[2]], G]),
];
const LEVEL3_LEVELS: [Levels; 2] =
    [&[(6, 12, 406, 31), (5, 15, 404, 25)], &[(6, 10, 86, 37), (5, 14, 281, 26)]];
const LEVEL3: [Row; 2] = [
    (61, 8, 1, [20, 18], [20, 128, 1, 18, 12, 393_216], 0, LEVEL3_LEVELS),
    (93, 10, 1, [20, 19], [20, 149, 1, 19, 12, 294_912], 0, LEVEL3_LEVELS),
];
/// The levels of the systems 169 and 171.
const LAST_ANY: [Levels; 2] =
    [&[(6, 9, 469, 27), E[1], E[2]], &[(6, 7, 471, 34), (4, 11, 85, 22), (4, 15, 150, 16)]];
const ANY_KEYS: [Row; 5] = [
    (109, 6, 1, [20, 19], [20, 134, 1, 19, 8, 376_832], 401, [A, B]),
    (13, 8, 1, [20, 19], [20, 152, 1, 19, 8, 294_912], 401, [A, B]),
    (141, 10, 1, [21, 19], [20, 172, 1, 19, 8, 212_992], 401, [C, D]),
    (29, 8, 4, [22, 21], [22, 605, 2, 21, 9, 1_245_184], 465, [E, F]),
    (169, 10, 4, [22, 21], [22, 686, 2, 21, 9, 851_968], 465, LAST_ANY),
];
/// The outer layouts of the tree, by log2 k and class.
const TREE: [[[usize; 7]; 3]; 3] = [
    [[18, 6, 46, 1, 17, 8, 36_864], [18, 5, 94, 1, 17, 9, 32_768], [18, 5, 95, 2, 17, 9, 28_672]],
    [[19, 6, 91, 1, 18, 8, 73_728], [19, 5, 185, 1, 18, 9, 65_536], [19, 6, 94, 2, 18, 9, 57_344]],
    [[20, 6, 181, 1, 19, 8, 147_456], [20, 6, 185, 1, 19, 9, 131_072], [20, 6, 186, 4, 19, 9, 114_688]],
];
/// The families of queries at the two levels of a middle system.
pub const FAMILIES: [&[u64]; 2] = [&[5, 4, 3, 2], &[5, 3, 0]];

/// The levels of an outer proof of the tree.
fn tree_levels(byte: u8) -> Levels {
    match byte {
        157 | 173 | 205 => &[(6, 13, 218, 18), (4, 17, 87, 14)],
        159 | 175 | 207 => &[(6, 10, 342, 24), (4, 14, 151, 17)],
        161 | 177 => &[(6, 12, 215, 20), (5, 17, 151, 14)],
        209 => &[(6, 13, 346, 18), (5, 17, 151, 14)],
        163 | 179 => &[(6, 9, 85, 27), (5, 14, 272, 18)],
        211 => &[(6, 9, 85, 27), (4, 13, 402, 19)],
        165 | 181 | 213 => C,
        _ => D,
    }
}

/// All 44 systems with a byte, and then the three middle systems.
pub fn systems() -> Vec<System> {
    let mut all = Vec::new();
    for (version, rows) in [(0x77, &RING[..]), (0x6b, &LEVEL3), (ANY, &ANY_KEYS)] {
        for &(byte, nu, k, [big_mu, mr], [mu, nb, na, m, sl, cut], gm, levels) in rows {
            let (ht, bitmap) = (if nu == 12 { 2 } else { 0 }, (1 << nu) / 64);
            let after = match version {
                0x77 => k * (ht + bitmap + 7),
                0x6b => bitmap + 27 + 2064,
                _ => k * 23,
            };
            let (layout, gm) = (Layout::new([mu, 6, nb, na, m, sl, cut]), (version != 0x6b).then_some(gm));
            for (byte, levels) in [Some(byte), Some(byte + 2)].into_iter().zip(levels) {
                let (class, stack) = ([nu + ht, nu], [big_mu, mr, 4]);
                all.push(System { version, byte, class, k, stack, layout, gm, levels, after });
            }
        }
    }
    let classes = [[8, 8], [10, 10], [14, 10]];
    for (i, class) in classes.into_iter().enumerate() {
        for at in 0..6 {
            let (byte, log) = ((8 * class[0] + 93 + 2 * at) as u8, at / 2);
            let (stack, layout) = ([18 + log, 17 + log, 1], Layout::new(TREE[log][i]));
            let (gm, after) = (Some(if i == 0 { 401 } else { 465 }), (1 << class[0]) / 64 + 35);
            let (levels, byte) = (tree_levels(byte), Some(byte));
            all.push(System { version: 0x6f, byte, class, k: 1 << log, stack, layout, gm, levels, after });
        }
    }
    for class in classes {
        let [nb, sl, cut] = if class[0] == 8 { [128, 13, 344_064] } else { [149, 14, 229_376] };
        let (layout, after) =
            (Layout::new([20, 6, nb, 29, 19, sl, cut]), 2 * ((1 << class[0]) / 64 + 3962) + 27);
        let (levels, stack) = (&[(6, 7, 22, 2), (5, 10, 20, 2)], [20, 19, 4]);
        all.push(System { version: 0x6f, byte: None, class, k: 1, stack, layout, gm: None, levels, after });
    }
    all
}

/// The system of a form with this byte, or the middle system, in a class if one is named.
pub fn system(version: u8, byte: Option<u8>, class: Option<usize>) -> Option<System> {
    let wanted = |s: &System| s.version == version && s.byte == byte && class.is_none_or(|c| c == s.class[0]);
    systems().into_iter().find(wanted)
}

/// The seven words after a name in keys.txt, which repeats lines of aggregate-pinned-values.md and of any 9.
pub fn pinned(name: &str) -> Seven {
    let line = include_str!("keys.txt").lines().find_map(|l| l.strip_prefix(name)?.strip_prefix(' '));
    let words: Vec<&str> = line.unwrap_or_default().split_whitespace().collect();
    core::array::from_fn(|i| words.get(i).and_then(|w| u64::from_str_radix(w, 16).ok()).unwrap_or(0))
}

impl System {
    /// The printed key.
    pub fn key(&self) -> Seven {
        pinned(&self.byte.map_or(format!("middle, lc = {}", self.class[0]), |b| b.to_string()))
    }
    /// NV.
    pub fn nv(&self) -> usize {
        self.stack.iter().sum::<usize>() + 2
    }
    /// The point y || 0 || rx || 0 || rs || 0 on table 0.
    pub fn fresh_point<T: Copy>(&self, y: &[T], rx: &[T], rs: &[T], zero: T) -> Vec<T> {
        let [mu, mr, lty] = self.stack;
        [y, &vec![zero; mu - y.len()], rx, &vec![zero; mr - rx.len()], rs, &vec![zero; lty]].concat()
    }
}

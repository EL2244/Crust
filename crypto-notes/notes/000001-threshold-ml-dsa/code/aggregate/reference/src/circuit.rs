//! A check of what T and Kc mean: the slot circuit, decoded from tables 8 and 9 and run on the bits of a signature
//! (inner proof, sections 2, 8 and 10). It tests sampled inputs and proves nothing about the others.
use crate::inner_hash::{RC, RHO};
use crate::message::{is_message, words};
use crate::tables::{TermList, matrix_words};
use mldsa::ring::centre;
use mldsa::{Hint, Poly, PublicKey, Q, Set};

/// The number of generic rows, and the first word of the plane block.
const ROWS: usize = 519;
const PLANES: usize = 7168;

/// The slot circuit. Expression 6 g + e is expression e of generic row g, and 6 * 519 + 25 u + l is input l of unit u.
pub struct Circuit {
    /// For each expression and each of its 64 bits, the bits 64 j + b of the slot that are added to it.
    terms: Vec<Vec<Vec<u32>>>,
    /// The constant of each expression.
    constants: Vec<u64>,
    /// For each half of a row, the words that it reads.
    reads: Vec<Vec<u32>>,
    /// The bits of each word that some equation weighs.
    weighed: Vec<u64>,
}

/// Whether word j of a slot is committed.
fn committed(j: usize) -> bool {
    j < 249 || (j >= 256 && j < 6989) || (j >= PLANES && j < 8192)
}

/// The expression at (c, idx), or None at a place that section 2 does not name.
fn expression(c: u64, idx: usize) -> Option<usize> {
    if c == 0 && idx % 8 < 6 && idx / 8 < ROWS {
        Some(6 * (idx / 8) + idx % 8)
    } else if c == 1 && idx % 32 < 25 && idx / 32 < 10 {
        Some(6 * ROWS + 25 * (idx / 32) + idx % 32)
    } else {
        None
    }
}

/// The expression whose constant is W_i: inputs 8 to 16 of unit 0, inputs 0 to 16 of unit 1, and c1 of row 0.
fn message_place(i: usize) -> usize {
    if i < 9 {
        6 * ROWS + 8 + i
    } else if i < 26 {
        6 * ROWS + 25 + i - 9
    } else {
        2
    }
}

impl Circuit {
    /// Decodes T and Kc. An entry sits at the column b + 64 j, the row b'[0..4] + 16 c + 32 idx and the selector
    /// b'[4..6]. It refuses a value other than 1, a place outside the circuit, a word that is not committed, a constant
    /// outside column 0 and a constant at a place of the message.
    pub fn decode(list: &TermList) -> Result<Circuit, String> {
        let (mut terms, mut constants) =
            (vec![vec![Vec::new(); 64]; 6 * ROWS + 250], vec![0u64; 6 * ROWS + 250]);
        for tab in 8..10 {
            for w in matrix_words(list, tab) {
                let (sel, row, vc, col) = (w & 3, (w >> 2) & ((1 << 30) - 1), (w >> 32) & 7, w >> 35);
                let (bit, c, idx) = (((row & 15) | (sel << 4)) as usize, (row >> 4) & 1, (row >> 5) as usize);
                if vc != 0 {
                    return Err(format!("table {tab} holds a value other than 1"));
                }
                let e = expression(c, idx)
                    .ok_or(format!("table {tab} has an entry at (c, idx) = ({c}, {idx})"))?;
                if tab == 8 && committed((col >> 6) as usize) {
                    terms[e][bit].push(col as u32);
                } else if tab == 9 && col == 0 {
                    constants[e] |= 1 << bit;
                } else {
                    return Err(format!("table {tab} has an entry in column {col}"));
                }
            }
        }
        if (0..27).any(|i| constants[message_place(i)] != 0) {
            return Err("Kc has a constant at a place of the message".into());
        }
        let mut reads = Vec::new();
        for half in terms[..6 * ROWS].chunks(3) {
            let mut words: Vec<u32> = half.iter().flatten().flatten().map(|x| x / 64).collect();
            words.sort_unstable();
            words.dedup();
            reads.push(words);
        }
        // A factor beside a factor that is always zero weighs nothing.
        let mut weighed = vec![0u64; 8192];
        let zero = |e: usize, bit: usize| terms[e][bit].is_empty() && (constants[e] >> bit) & 1 == 0;
        for e in 0..terms.len() {
            for bit in 0..64 {
                if e >= 6 * ROWS || e % 3 == 2 || !zero(e + 1 - 2 * (e % 3), bit) {
                    terms[e][bit].iter().for_each(|&x| weighed[x as usize / 64] |= 1 << (x % 64));
                }
            }
        }
        Ok(Circuit { terms, constants, reads, weighed })
    }
}

/// A slot of 2^13 words, with the bits that are known so far.
#[derive(Clone)]
pub struct Slot {
    /// The bits that are known.
    pub known: Vec<u64>,
    /// Their values; other bits are zero.
    pub value: Vec<u64>,
}

/// The bit 64 j + b that holds a plane of a coefficient: bit 4 i + d of word 16 b + y is plane 4 b + d of 16 y + i.
pub fn plane_bit(plane: usize, coefficient: usize) -> usize {
    64 * (PLANES + 16 * (plane / 4) + coefficient / 16) + 4 * (coefficient % 16) + plane % 4
}

impl Slot {
    /// Sets the bit 64 j + b.
    pub fn set(&mut self, bit: usize, v: bool) {
        self.known[bit / 64] |= 1 << (bit % 64);
        self.value[bit / 64] = (self.value[bit / 64] & !(1 << (bit % 64))) | ((v as u64) << (bit % 64));
    }
    /// The bit 64 j + b, if it is known.
    pub fn get(&self, bit: usize) -> Option<bool> {
        if (self.known[bit / 64] >> (bit % 64)) & 1 == 1 {
            Some((self.value[bit / 64] >> (bit % 64)) & 1 == 1)
        } else {
            None
        }
    }
}

/// The planes of k' (bit 0, then bits 1 to 4), x and h of polynomial k, and of pos and neg.
pub fn k_plane(k: usize, bit: usize) -> usize {
    if bit == 0 { 120 + 24 * k } else { 115 + 24 * k + bit }
}
/// The plane of x of polynomial k.
pub fn x_plane(k: usize) -> usize {
    121 + 24 * k
}
/// The plane of h of polynomial k.
pub fn h_plane(k: usize) -> usize {
    122 + 24 * k
}
/// The planes of pos and neg.
pub const POS: usize = 250;
/// neg.
pub const NEG: usize = 251;

/// A slot that holds tr and the bits k', x and h alone, for w = A z - c t1 2^13 and a hint.
pub fn slot_of(tr: &[u8; 64], w: &[Poly], h: &[Hint]) -> Slot {
    let mut s = Slot { known: vec![0; 8192], value: vec![0; 8192] };
    for u in 0..128 {
        for d in 0..4 {
            s.set(plane_bit(252 + d, u), (tr[u / 2] >> (4 * (u % 2) + d)) & 1 == 1);
        }
    }
    for k in 0..6 {
        for u in 0..256 {
            // 32 w - 1 mod q = k' + 32 (v' + x); x is needed at q - 1 alone, where v' ends.
            let val = (32 * w[k][u] as u64 + Q as u64 - 1) % Q as u64;
            for bit in 0..5 {
                s.set(plane_bit(k_plane(k, bit), u), (val >> bit) & 1 == 1);
            }
            s.set(plane_bit(x_plane(k), u), val == Q as u64 - 1);
            s.set(plane_bit(h_plane(k), u), h[k][u]);
        }
    }
    s
}

/// tr, w, h and the challenge c.
pub type Parts = ([u8; 64], Vec<Poly>, Vec<Hint>, Poly);

/// The parts of a signature under a key, or None if they do not decode.
pub fn parts(pk: &[u8], sig: &[u8]) -> Option<Parts> {
    let key = PublicKey::expand(Set::MlDsa65, pk)?;
    let (mut z, mut h, mut w) = (vec![[0; 256]; 5], vec![[false; 256]; 6], vec![[0; 256]; 6]);
    if !mldsa::encode::sig_decode(Set::MlDsa65, sig, &mut z, &mut h) {
        return None;
    }
    key.estimate(&sig[..48], &z, &mut w);
    Some((key.tr, w, h, mldsa::sample::challenge(Set::MlDsa65, &sig[..48])))
}

/// The challenge that the planes pos and neg hold, if both are known and no coefficient has both set.
pub fn challenge_of(s: &Slot) -> Option<Vec<i32>> {
    let mut c = Vec::new();
    for u in 0..256 {
        let (p, n) = (s.get(plane_bit(POS, u))?, s.get(plane_bit(NEG, u))?);
        if p && n {
            return None;
        }
        c.push(p as i32 - n as i32);
    }
    Some(c)
}

/// A polynomial with coefficients 0, 1 and -1, as signed numbers.
pub fn signed(c: &Poly) -> Vec<i32> {
    c.iter().map(|&x| centre(x)).collect()
}

/// The states of Keccak-f after each of its 24 rounds.
fn rounds(mut a: [u64; 25]) -> Vec<[u64; 25]> {
    let mut out = Vec::new();
    for i in 0..24 {
        let mut b = [0u64; 25];
        for x in 0..5 {
            let parity = |x: usize| a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
            let d = parity((x + 4) % 5) ^ parity((x + 1) % 5).rotate_left(1);
            for y in 0..5 {
                b[y + 5 * ((2 * x + 3 * y) % 5)] = (a[x + 5 * y] ^ d).rotate_left(RHO[x + 5 * y] as u32);
            }
        }
        for l in 0..25 {
            a[l] = b[l] ^ (!b[l - l % 5 + (l + 1) % 5] & b[l - l % 5 + (l + 2) % 5]);
        }
        a[0] ^= RC[i];
        out.push(a);
    }
    out
}

/// The linear equation "the sum of the open bits is v". It is met or broken with no open bit, and fixes a single one.
fn settle(v: bool, open: &[u32], s: &mut Slot) -> Result<bool, ()> {
    match open.len() {
        0 if v => Err(()),
        0 => Ok(true),
        1 => {
            s.set(open[0] as usize, v);
            Ok(true)
        }
        _ => Ok(false),
    }
}

/// The bits that lie in exactly one of two lists.
fn sum(a: &[u32], b: &[u32]) -> Vec<u32> {
    a.iter().filter(|x| !b.contains(x)).chain(b.iter().filter(|x| !a.contains(x))).copied().collect()
}

/// What a run finds.
#[derive(Debug, PartialEq)]
pub struct Report {
    /// The equations (row, half, bit) that the slot breaks; a unit u that meets another known word is (519 + u, 0, 0).
    pub broken: Vec<(usize, usize, usize)>,
    /// The units and equations that stay open, and the weighed bits that stay unknown.
    pub open: usize,
}

impl Report {
    /// Whether the circuit holds, on bits that the inputs determine.
    pub fn holds(&self) -> bool {
        self.broken.is_empty() && self.open == 0
    }
}

impl Circuit {
    /// One bit of an expression: the sum of its constant and its known bits, and its unknown bits.
    fn reduce(&self, constants: &[u64], e: usize, bit: usize, s: &Slot) -> (bool, Vec<u32>) {
        let (mut v, mut open) = ((constants[e] >> bit) & 1 == 1, Vec::new());
        for &x in &self.terms[e][bit] {
            match s.get(x as usize) {
                Some(b) => v ^= b,
                None => open.push(x),
            }
        }
        (v, open)
    }

    /// One bit of a AND b = c in half h of the rows: true once it is met.
    fn and(&self, constants: &[u64], h: usize, bit: usize, s: &mut Slot) -> Result<bool, ()> {
        let [a, b, c] = [0, 1, 2].map(|k| self.reduce(constants, 3 * h + k, bit, s));
        if (a.1.is_empty() && !a.0) || (b.1.is_empty() && !b.0) {
            settle(c.0, &c.1, s)
        } else if a.1.is_empty() {
            settle(b.0 ^ c.0, &sum(&b.1, &c.1), s)
        } else if b.1.is_empty() {
            settle(a.0 ^ c.0, &sum(&a.1, &c.1), s)
        } else {
            Ok(false)
        }
    }

    /// Runs the circuit on a slot under a message until nothing moves. The units in given are not run, and the caller
    /// sets their last state, to reach streams that no sample of a hash reaches. None is a malformed message.
    pub fn run(&self, s: &mut Slot, message: &[u8], given: &[usize]) -> Option<Report> {
        if !is_message(message) {
            return None;
        }
        let (mut constants, w) = (self.constants.clone(), words(message));
        for i in 0..27 {
            constants[message_place(i)] = w[i];
        }
        let mut units: Vec<usize> = (0..10).filter(|u| !given.contains(u)).collect();
        // For each half of a row: its open bits, and how many bits of its words it last saw known.
        let (mut open, mut seen, mut broken) =
            (vec![u64::MAX; 2 * ROWS], vec![u32::MAX; 2 * ROWS], Vec::new());
        loop {
            let before = s.known.clone();
            let mut later = Vec::new();
            for &u in &units {
                match self.unit(&constants, u, s) {
                    Ok(true) => {}
                    Ok(false) => later.push(u),
                    Err(()) => broken.push((ROWS + u, 0, 0)),
                }
            }
            units = later;
            for h in 0..2 * ROWS {
                let now = self.reads[h].iter().map(|&j| s.known[j as usize].count_ones()).sum();
                if now == seen[h] {
                    continue;
                }
                seen[h] = now;
                for bit in 0..64 {
                    if (open[h] >> bit) & 1 == 1 {
                        let met = self.and(&constants, h, bit, s);
                        if met.is_err() {
                            broken.push((h / 2, h % 2, bit));
                        }
                        if met != Ok(false) {
                            open[h] &= !(1 << bit);
                        }
                    }
                }
            }
            if s.known == before {
                break;
            }
        }
        let unknown: u32 = (0..8192).map(|j| (self.weighed[j] & !s.known[j]).count_ones()).sum();
        let left: u32 = open.iter().map(|m| m.count_ones()).sum();
        Some(Report { broken, open: units.len() + (left + unknown) as usize })
    }

    /// Unit u: once its inputs are known, word 256 l + 24 u + i is lane l after round i. True once it has run.
    fn unit(&self, constants: &[u64], u: usize, s: &mut Slot) -> Result<bool, ()> {
        let mut a = [0u64; 25];
        for l in 0..25 {
            for bit in 0..64 {
                let (v, open) = self.reduce(constants, 6 * ROWS + 25 * u + l, bit, s);
                if !open.is_empty() {
                    return Ok(false);
                }
                a[l] |= (v as u64) << bit;
            }
        }
        let (states, mut clash) = (rounds(a), false);
        for i in 0..24 {
            for l in 0..25 {
                let j = 256 * l + 24 * u + i;
                clash |= (s.value[j] ^ states[i][l]) & s.known[j] != 0;
                (s.known[j], s.value[j]) = (u64::MAX, states[i][l]);
            }
        }
        if clash { Err(()) } else { Ok(true) }
    }
}

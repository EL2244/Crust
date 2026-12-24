//! The relation u = H_202(alpha, H_201(a)) as rows A & B = C on 64-bit words. The low halves run the inner call and the high
//! halves the outer one. The rows come from the compiler in keys/hash-key-blinding/row; only the constants depend on the chain.
use crate::hash::*;

pub const TAG_KEY: u64 = 201;
pub const TAG_BLIND: u64 = 202;
/// the first of the 16 input words
pub const INPUTS: usize = 332;

/// A word enters a row rotated left by r and masked by m0. Bits 0 to 2 of f add it to A, B, C under m1. Bit 3 adds it to C,
/// rotated right by one, under m2.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Piece {
    pub f: u64,
    pub r: u32,
    pub m0: u64,
    pub m1: u64,
    pub m2: u64,
}

/// Words below nw are the witness, the next four are u, and the rest are constants. A row lists pairs (word, kind).
#[derive(Clone)]
pub struct Program {
    pub nw: usize,
    pub consts: Vec<u64>,
    pub kinds: Vec<Vec<Piece>>,
    pub rows: Vec<Vec<(usize, usize)>>,
}

/// the text of a field of the program file
fn field<'a>(json: &'a str, name: &str) -> &'a str {
    let s = &json[json.find(&format!("\"{name}\":")).unwrap() + name.len() + 3..];
    &s[..s.find(['"', '}']).unwrap()]
}

fn numbers(s: &str) -> Vec<u64> {
    s.split(|c: char| !c.is_ascii_digit()).filter(|x| !x.is_empty()).map(|x| x.parse().unwrap()).collect()
}

fn halves(w: &Word) -> [u32; 8] {
    std::array::from_fn(|i| (w[i / 2] >> (32 * (i % 2))) as u32)
}

fn pack(lo: u32, hi: u32) -> u64 {
    lo as u64 | (hi as u64) << 32
}

impl Program {
    pub fn new(chain: &Chain) -> Program {
        let json = include_str!("../../../keys/hash-key-blinding/row/prog/blind.json");
        let piece = |p: &[u64]| Piece { f: p[0], r: p[1] as u32, m0: p[2], m1: p[3], m2: p[4] };
        let kinds = field(json, "kinds").split("]],[[").map(|k| numbers(k).chunks(5).map(piece).collect()).collect();
        let terms = numbers(field(json, "terms"));
        let mut terms = terms.chunks(2).map(|t| (t[0] as usize, t[1] as usize));
        let rows = numbers(field(json, "hd")).iter().map(|&n| terms.by_ref().take(n as usize).collect()).collect();
        let (k, c, iv) = (halves(&chain.tag(TAG_KEY)), halves(&chain.tag(TAG_BLIND)), halves(&IV));
        let mut consts = vec![];
        for i in 0..4 {
            // the last row of the state: counter 0, 64 bytes, CHUNK_END | ROOT
            consts.extend([None, None, Some(pack(64, 64)), Some(pack(10, 10))][i]);
            consts.push(pack(k[i].wrapping_add(k[i + 4]), c[i].wrapping_add(c[i + 4])));
            consts.extend([pack(k[i + 4], c[i + 4]), pack(iv[i], iv[i])]);
        }
        Program { nw: numbers(field(json, "NW"))[0] as usize, consts, kinds, rows }
    }

    /// A chain of SHAKE128 calls over the program's numbers.
    pub fn id(&self) -> Word {
        let mut a = vec![self.nw as u64, 4, self.consts.len() as u64];
        a.extend(&self.consts);
        a.push(self.kinds.len() as u64);
        for k in &self.kinds {
            a.push(k.len() as u64);
            a.extend(k.iter().flat_map(|p| [p.f, p.r as u64, p.m0, p.m1, p.m2]));
        }
        a.push(self.rows.len() as u64);
        for r in &self.rows {
            a.push(r.len() as u64);
            a.extend(r.iter().flat_map(|t| [t.0 as u64, t.1 as u64]));
        }
        a.resize(a.len().div_ceil(16) * 16, 0);
        let step = |c: Vec<u8>, (i, b): (usize, &[u64])| {
            crate::keccak::shake128(&[&c, &bytes(b), &(i as u64 | 8 << 32).to_le_bytes()[..7]].concat(), 32)
        };
        words(&a.chunks(16).enumerate().fold(vec![0; 32], step)).try_into().unwrap()
    }

    /// the operands A, B, C of a row on the words x (witness, u, constants)
    pub fn operands(&self, row: &[(usize, usize)], x: &[u64]) -> [u64; 3] {
        let mut o = [0; 3];
        for &(i, k) in row {
            for p in &self.kinds[k] {
                let y = x[i].rotate_left(p.r) & p.m0;
                for (a, o) in o.iter_mut().enumerate() {
                    *o ^= if p.f >> a & 1 == 1 { y & p.m1 } else { 0 };
                }
                o[2] ^= if p.f & 8 != 0 { y.rotate_right(1) & p.m2 } else { 0 };
            }
        }
        o
    }

    /// All words of a run on the secret a and the blinder alpha: witness, u, constants.
    pub fn trace(&self, chain: &Chain, a: &[Word; 2], alpha: &Word) -> Vec<u64> {
        let y = chain.hash(TAG_KEY, a);
        let (lo, hi) = ([halves(&a[0]), halves(&a[1])].concat(), [halves(alpha), halves(&y)].concat());
        let mut x = vec![0; INPUTS];
        x.extend((0..16).map(|i| pack(lo[i], hi[i])));
        x.extend(chain.hash(TAG_BLIND, &[*alpha, y]));
        x.extend(&self.consts);
        for n in 0..INPUTS {
            // row n says that word n is (p + q) xor o in each half, where p, q, o are the parts with flags 14, 13, 15
            let mut part = [0; 3];
            for &(i, k) in &self.rows[n] {
                for p in &self.kinds[k] {
                    part[p.f as usize - 13] ^= x[i].rotate_left(p.r) & p.m0;
                }
            }
            let sum = |s: u32| ((part[0] >> s) as u32).wrapping_add((part[1] >> s) as u32);
            x[n] = pack(sum(0), sum(32)) ^ part[2];
        }
        x
    }

    pub fn holds(&self, x: &[u64]) -> bool {
        self.rows.iter().map(|r| self.operands(r, x)).all(|o| o[0] & o[1] == o[2])
    }
}

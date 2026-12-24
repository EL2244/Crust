//! The public file of a reduced basis, the rule Centre that reads it, and the offsets. All values here are public,
//! every string of the file's length decodes, and sums wrap.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::frame::h;
use crate::group::Group;
use crate::pack::digits;
use crate::pack::room;
use crate::params::CELL;
use crate::pick::Width;
use crate::pick::centred;
use crate::wipe::same;
use mldsa::Poly;
use mldsa::Q;
use mldsa::Set;
use mldsa::SignedPoly;
use mldsa::ring;

/// Bytes of a file.
pub const FILE_BYTES: usize = 619_072;
const DIM: usize = 512;
const PLANES: usize = 192;
const MU_AT: usize = 65_536;
const Y_AT: usize = 225_088;
/// An honest coordinator names no offset with an entry of this size or more.
const WIDEST: u32 = 1 << 18;
/// The trials of Rate.
const TRIALS: u64 = 64;

/// The tables of a file, under the key for which it was installed and its name.
pub struct File {
    pub(crate) gid: Digest,
    pub(crate) fd: Digest,
    dual: Vec<[u8; 256]>,
    /// Row j holds Mu[j][i] at place i > j, and zero elsewhere.
    mu: Vec<[i16; DIM]>,
    y: Vec<SignedPoly>,
    pub(crate) v0: SignedPoly,
    /// 2^13 t1.
    high: Vec<Poly>,
}

/// An offset: u_0, the exponent b of u_1, and o.
pub(crate) struct Offset {
    pub u0: SignedPoly,
    pub b: usize,
    pub o: Vec<u32>,
}

/// What Rate finds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Rate {
    /// The hints that row 0 predicts over all trials, in units of 2^-17.
    pub hints: u64,
    /// The sum of the squares of u_0.
    pub squares: u64,
    /// The largest size of an entry of u_0.
    pub largest: u32,
    /// The most hints that row 0 predicts in one trial, in units of 2^-17. Its bound is that of serves.
    pub most: u64,
    /// Whether v0 differs from zero, so that its turns give other offsets, and has no entry over 2^17 in size.
    pub turns: bool,
}
impl Rate {
    /// Whether the file serves. This bounds no security, and no party needs it.
    pub fn passes(&self) -> bool {
        self.turns
            && self.largest < WIDEST
            && self.most <= 1 << 20
            && self.hints <= (TRIALS * 4) << 17
            && self.squares <= (TRIALS * 256) << 32
    }
}

fn signed24(b: &[u8]) -> SignedPoly {
    let mut out = [0; 256];
    for p in 0..256 {
        out[p] = u32::from_le_bytes([0, b[3 * p], b[3 * p + 1], b[3 * p + 2]]) as i32 >> 8;
    }
    out
}
fn read_dual(b: &[u8]) -> Vec<[u8; 256]> {
    let mut out = vec![[0u8; 256]; DIM];
    for j in 0..DIM {
        for p in 0..256 {
            out[j][p] = (b[128 * j + p / 2] >> (4 * (p % 2))) & 15;
        }
    }
    out
}
fn read_mu(b: &[u8]) -> Vec<[i16; DIM]> {
    let (mut out, mut at) = (vec![[0i16; DIM]; PLANES], MU_AT);
    for j in 0..PLANES {
        for i in j + 1..DIM {
            out[j][i] = u16::from_le_bytes([b[at], b[at + 1]]) as i16;
            at += 2;
        }
    }
    out
}
fn read_y(b: &[u8]) -> Vec<SignedPoly> {
    let mut out = Vec::with_capacity(DIM);
    for j in 0..DIM {
        out.push(signed24(&b[Y_AT + 768 * j..]));
    }
    out
}
fn high_part(set: Set, pk: &[u8]) -> Vec<Poly> {
    let mut t1 = vec![[0u32; 256]; set.params().k];
    mldsa::encode::pk_decode(set, pk, &mut t1);
    for p in 0..256 * t1.len() {
        t1[p / 256][p % 256] <<= 13;
    }
    t1
}
/// The place of w in its cell, in sixteenths.
fn sixteenth(w: u32) -> u16 {
    let phase = ((u64::from(w) << 16) + u64::from(Q / 2)) / u64::from(Q);
    ((phase + 128) >> 8) as u16 & 15
}
/// Coefficient i of X^e times a, for e below 512.
pub(crate) fn turned(a: &Poly, e: usize, i: usize) -> u32 {
    let from = (i + 512 - e) % 512;
    if from < 256 { a[from] } else { (Q - a[from - 256]) % Q }
}
fn turned_signed(a: &SignedPoly, e: usize, i: usize) -> i32 {
    let from = (i + 512 - e) % 512;
    if from < 256 { a[from] } else { -a[from - 256] }
}
/// A value mod q for each integer.
pub(crate) fn lifted(x: &SignedPoly) -> Poly {
    let mut out = [0; 256];
    for i in 0..256 {
        out[i] = ring::reduce_signed(i64::from(x[i]));
    }
    out
}
/// Column 0 of A times x.
pub(crate) fn first_column(g: &Group, x: &SignedPoly) -> Vec<Poly> {
    let (mut hat, mut out) = (lifted(x), Vec::with_capacity(g.row.k2()));
    ring::ntt(&mut hat);
    for r in 0..g.row.k2() {
        out.push(ring::multiply_out(&g.a.rows[r][0], &hat));
    }
    out
}
/// Hints0: the hints that row 0 predicts under the image o, in units of 2^-17.
fn hints(g: &Group, base: &[u16], o: &[u32]) -> u64 {
    let (width, mut sum) = (Width::new(6 * (((g.row.t as u64) << 40) / g.row.bw + (1 << 28))), 0);
    for p in 0..256 {
        let beta = u32::from(base[p]) % g.row.l0;
        sum += u64::from(width.tri(centred((CELL / g.row.l0 * beta + o[p]) % (Q - 1))));
    }
    sum
}
/// Whether an honest coordinator names this offset: it is short, and it centres row 0.
pub(crate) fn serves(g: &Group, base: &[u16], x: &Offset) -> bool {
    ring::signed_norm(&x.u0) < WIDEST && hints(g, base, &x.o) <= 8 << 17
}

impl File {
    /// Install: the tables of a file under the group's key and the name of its bytes. Any bytes of the length are safe.
    pub fn install(g: &Group, bytes: &[u8]) -> Result<File, Abort> {
        if bytes.len() != FILE_BYTES {
            return Err(Abort::Malformed);
        }
        Ok(File {
            gid: g.gid,
            fd: h(b"file").part(&g.gid).part(bytes).public(),
            dual: read_dual(bytes),
            mu: read_mu(bytes),
            y: read_y(bytes),
            v0: signed24(&bytes[Y_AT + 768 * DIM..]),
            high: high_part(g.row.set, &g.pk),
        })
    }
    /// The name fd.
    pub fn name(&self) -> &Digest {
        &self.fd
    }
    /// The key under which the file was installed.
    pub fn gid(&self) -> &Digest {
        &self.gid
    }
    /// Steps 1 and 2 of Centre.
    fn start(&self, w: &Poly) -> [i16; DIM] {
        let (mut f, mut g) = ([0u16; 256], [0i16; DIM]);
        for p in 0..256 {
            f[p] = sixteenth(w[p]);
        }
        for j in 0..DIM {
            let mut sum = 8u16;
            for p in 0..256 {
                sum = sum.wrapping_add(u16::from(self.dual[j][p]).wrapping_mul(f[p]));
            }
            g[j] = (sum & 15) as i16 - 8;
        }
        g
    }
    /// Step 3: nearest plane on the first rows.
    fn planes(&self, g: &mut [i16; DIM]) {
        for back in 0..PLANES {
            let j = PLANES - 1 - back;
            let mut a = 512 * i32::from(g[j]) + 4096;
            for i in (j + 1) & !31..DIM {
                a = a.wrapping_add(i32::from(self.mu[j][i]).wrapping_mul(i32::from(g[i])));
            }
            g[j] = i32::from(g[j]).wrapping_sub(16 * (a >> 13)) as i16;
        }
    }
    /// Centre: an offset from -2^19 on and below 2^19.
    pub(crate) fn centre(&self, w: &Poly) -> SignedPoly {
        let (mut g, mut y) = (self.start(w), [0i32; 256]);
        self.planes(&mut g);
        for j in 0..DIM {
            let c = i32::from(g[j]);
            for p in 0..256 {
                y[p] = y[p].wrapping_add(c.wrapping_mul(self.y[j][p]));
            }
        }
        for p in 0..256 {
            y[p] = y[p].wrapping_shl(8) >> 12;
        }
        y
    }
    /// Line 1 of Off and Centre, where base holds values whose residues mod L0 are beta.
    pub(crate) fn centre_for(&self, g: &Group, b: usize, base: &[u16]) -> SignedPoly {
        let (step, mut w) = (CELL / g.row.l0, [0u32; 256]);
        for p in 0..256 {
            let beta = u32::from(base[p]) % g.row.l0;
            w[p] = (step * beta + turned(&g.a1[0], b, p) + Q - self.high[0][p]) % Q;
        }
        self.centre(&w)
    }
    /// A (u0, X^b, 0, ...) - 2^13 t1 mod q.
    pub(crate) fn image(&self, g: &Group, u0: &SignedPoly, b: usize) -> Vec<u32> {
        let (first, mut o) = (first_column(g, u0), Vec::with_capacity(g.row.places()));
        for p in 0..g.row.places() {
            let (r, i) = (p / 256, p % 256);
            o.push((first[r][i] + turned(&g.a1[r], b, i) + Q - self.high[r][i]) % Q);
        }
        o
    }
    /// Off.
    pub(crate) fn off(&self, g: &Group, e: u16, base: &[u16]) -> Offset {
        let (b, turn) = (usize::from(e / 512), usize::from(e % 512));
        let mut u0 = self.centre_for(g, b, base);
        for i in 0..256 {
            u0[i] += turned_signed(&self.v0, turn, i);
        }
        let o = self.image(g, &u0, b);
        Offset { u0, b, o }
    }
    fn trial(&self, g: &Group, e: u16, beta: &[u8], sum: &mut Rate) {
        let mut base = [0u16; 256];
        for p in 0..256 {
            base[p] = u16::from(beta[p]);
        }
        let x = self.off(g, e, &base);
        sum.largest = sum.largest.max(ring::signed_norm(&x.u0));
        let row = hints(g, &base, &x.o);
        sum.most = sum.most.max(row);
        sum.hints += row;
        for p in 0..256 {
            sum.squares += u64::from(x.u0[p].unsigned_abs()) * u64::from(x.u0[p].unsigned_abs());
        }
    }
    /// Rate, for a file of the group's key, on 32 fresh bytes that the caller has drawn after it got the file. They are
    /// not zero, are public from here on and serve no other file.
    pub fn rate(&self, g: &Group, seed: &Key) -> Result<Rate, Abort> {
        ct::open_slice(seed);
        if self.gid != g.gid || same(seed, &[0; 32]) {
            return Err(Abort::Refused);
        }
        let short = ring::signed_norm(&self.v0);
        let turns = short != 0 && short <= 1 << 17;
        let (mut sum, mut whole) = (Rate { hints: 0, squares: 0, largest: 0, most: 0, turns }, true);
        for r in 0..TRIALS as u8 {
            let b = h(b"rate").part(&self.fd).part(seed).part(&[r]).stream(2 + room(g.row.l0, 256));
            match digits(&b.0[2..], g.row.l0, 256) {
                Some(beta) => self.trial(g, u16::from_le_bytes([b.0[0], b.0[1]]), &beta.0, &mut sum),
                None => whole = false,
            }
        }
        if whole { Ok(sum) } else { Err(Abort::Nobody) }
    }
}

#[cfg(feature = "trial-rows")]
pub mod units;

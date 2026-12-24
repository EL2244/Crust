//! The centred row (specs/glaze-centred.md, sections 4 to 7): the public file of a reduced basis, the rule Centre that
//! reads it, the public test of a file, and its installation under a name. All values here are public, every string of
//! the file's length decodes, and no sum saturates.
use crate::draw;
use crate::draw::Draw;
use crate::fips;
use crate::fips::Public;
use crate::list;
use crate::list::List;
use crate::params;
use crate::params::Q;
use crate::params::Row;
use crate::quick;
use crate::ring;
use crate::ring::Int;
use crate::steer;
use crate::steer::Table;
use mldsa::ring::Poly;
use mldsa::round;

/// Bytes of a file.
pub const FILE_BYTES: usize = 619_072;
/// Trials of the test of a file.
pub const TRIALS: usize = 4096;
const DIM: usize = 512;
const PLANES: usize = 192;
const MU_AT: usize = 65_536;
const Y_AT: usize = 225_088;

/// The steering name: the row's number, then a digest of its record, the file and the picks of the test.
pub type Name = [u8; 65];

/// The tables of a file.
pub struct File {
    dual: Vec<[u8; 256]>,
    /// Row j holds Mu[j][i] at place i > j, and zero elsewhere.
    mu: Vec<[i16; DIM]>,
    y: Vec<[i32; 256]>,
    v0: [i32; 256],
}

fn signed24(b: &[u8]) -> [i32; 256] {
    let mut out = [0i32; 256];
    for p in 0..256 {
        out[p] = u32::from_le_bytes([0, b[3 * p], b[3 * p + 1], b[3 * p + 2]]) as i32 >> 8;
    }
    out
}

impl File {
    /// Decodes a file; None unless it has FILE_BYTES bytes.
    pub fn read(b: &[u8]) -> Option<File> {
        if b.len() != FILE_BYTES {
            return None;
        }
        let mut dual = vec![[0u8; 256]; DIM];
        let mut y = Vec::with_capacity(DIM);
        for j in 0..DIM {
            for p in 0..256 {
                dual[j][p] = b[128 * j + p / 2] >> (4 * (p % 2)) & 15;
            }
            y.push(signed24(&b[Y_AT + 768 * j..]));
        }
        let mut mu = vec![[0i16; DIM]; PLANES];
        let mut at = MU_AT;
        for j in 0..PLANES {
            for i in j + 1..DIM {
                mu[j][i] = u16::from_le_bytes([b[at], b[at + 1]]) as i16;
                at += 2;
            }
        }
        Some(File { dual, mu, y, v0: signed24(&b[Y_AT + 768 * DIM..]) })
    }

    /// The short vector v0.
    pub fn v0(&self) -> &[i32; 256] {
        &self.v0
    }

    /// Steps 1 and 2 of Centre: the coefficients of the rounded target, mod 16.
    pub fn start(&self, w: &Poly) -> [i16; DIM] {
        let mut f = [0u16; 256];
        for p in 0..256 {
            f[p] = steer::phase(w[p] as i64).wrapping_add(128) >> 8 & 15;
        }
        let mut g = [0i16; DIM];
        for j in 0..DIM {
            let mut sum = 8u16;
            for p in 0..256 {
                sum = sum.wrapping_add((self.dual[j][p] as u16).wrapping_mul(f[p]));
            }
            g[j] = (sum & 15) as i16 - 8;
        }
        g
    }

    /// Step 3: nearest plane on the first rows.
    pub fn planes(&self, g: &mut [i16; DIM]) {
        for back in 0..PLANES {
            let j = PLANES - 1 - back;
            let mut a = 512 * g[j] as i32 + 4096;
            for i in (j + 1) & !31..DIM {
                a = a.wrapping_add((self.mu[j][i] as i32).wrapping_mul(g[i] as i32));
            }
            g[j] = (g[j] as i32).wrapping_sub(16 * (a >> 13)) as i16;
        }
    }

    /// Centre: an offset y in [-2^19, 2^19) that moves w + A_00 y toward the centres of the intervals of HighBits.
    pub fn centre(&self, w: &Poly) -> [i32; 256] {
        let mut g = self.start(w);
        self.planes(&mut g);
        let mut y = [0i32; 256];
        for j in 0..DIM {
            let c = g[j] as i32;
            for p in 0..256 {
                y[p] = y[p].wrapping_add(c.wrapping_mul(self.y[j][p]));
            }
        }
        for p in 0..256 {
            y[p] = y[p].wrapping_shl(8) >> 12;
        }
        y
    }
}

/// The digest bd of a file under the seed of A.
pub fn digest(rho: &[u8; 32], file: &[u8]) -> [u8; 64] {
    draw::labelled("glaze/basis", &[rho, file]).digest64()
}

/// 256 public normal values of this deviation.
pub fn noise(d: &mut Draw, dev: i64) -> Int {
    let mut out = [0i64; 256];
    for i in 0..128 {
        let (a, b) = quick::pair(d);
        out[2 * i] = quick::mul(dev as i128, a) as i64;
        out[2 * i + 1] = quick::mul(dev as i128, b) as i64;
    }
    out
}

/// 256 values of two bytes each, under the mask.
fn two_bytes(d: &mut Draw, mask: u16) -> [u16; 256] {
    let (mut b, mut out) = ([0u8; 512], [0u16; 256]);
    d.fill(&mut b);
    for i in 0..256 {
        out[i] = u16::from_le_bytes([b[2 * i], b[2 * i + 1]]) & mask;
    }
    out
}

/// Trial r of the test: whether it passes, and the commitment hash of its pick (zero if it is void). The trial sets the
/// table's t0.
pub fn trial(table: &mut Table, row: &Row, bd: &[u8; 64], r: u16) -> (bool, [u8; 64]) {
    let (k, set) = (row.format.k(), row.format.set());
    let mut d = Draw::new("glaze/rate", &[bd, &list::name(row), &r.to_le_bytes()]);
    let mut mu = [0u8; 64];
    d.fill(&mut mu);
    let (mut x, mut t0) = (Vec::with_capacity(k), vec![[0i64; 256]; k]);
    for _ in 0..k {
        x.push(two_bytes(&mut d, (1 << row.cell_bits) - 1));
    }
    for i in 0..k {
        let low = two_bytes(&mut d, 8191);
        for j in 0..256 {
            t0[i][j] = (low[j] as i64).wrapping_sub(4095);
        }
    }
    table.set_t0(t0.clone());
    let (pick, v) = match steer::steer_with_image(table, &mu, &x, row.signers) {
        Some(both) => both,
        None => return (false, [0; 64]),
    };
    let (y, u) = (noise(&mut d, row.dev1), steer::offset(row.format, &pick));
    let mut pass = true;
    for i in 0..256 {
        pass &= (y[i] + u[0][i]).abs() < fips::GAMMA1 - row.format.beta();
    }
    let mut ones = 0;
    for i in 0..k {
        let e = noise(&mut d, if i == 0 { row.dev0 } else { row.dev2 });
        let ct0 = ring::mul_sparse(&pick.c, &t0[i]);
        let mut seen = [0u32; 256];
        for j in 0..256 {
            seen[j] = (v[i][j] - e[j] + ct0[j]).rem_euclid(Q) as u32;
        }
        let hint = round::differences(&round::high_bits(set, &seen), &pick.w1[i]);
        pass &= round::use_hints(set, &hint, &seen) == pick.w1[i];
        ones += round::weight(&hint) as usize;
    }
    (pass && ones <= row.format.omega(), pick.c_tilde)
}

/// Rate: the count of trials that pass and the digest pd of all picks, or None once the row's bar is out of reach.
pub fn rate(table: &mut Table, row: &Row, bd: &[u8; 64]) -> Option<(i64, [u8; 64])> {
    let bytes = row.format.set().params().hash;
    let (mut count, mut picks) = (0, Vec::with_capacity(TRIALS * bytes));
    let mut r = 0;
    while r < TRIALS && count + ((TRIALS - r) as i64) >= row.bar {
        let (pass, pick) = trial(table, row, bd, r as u16);
        count += pass as i64;
        picks.extend_from_slice(&pick[..bytes]);
        r += 1;
    }
    if count < row.bar {
        return None;
    }
    Some((count, draw::labelled("glaze/rate-picks", &[&picks]).digest64()))
}

/// The steering name of a row, a file and the picks of its test.
pub fn name(row: &Row, bd: &[u8; 64], pd: &[u8; 64]) -> Name {
    let mut out = [row.number; 65];
    out[1..].copy_from_slice(&draw::labelled("glaze/steer-name", &[&list::record(row), bd, pd]).digest64());
    out
}

/// A pass of the test that a party may keep for this build, in the store that guards its key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Passed {
    /// The row's number.
    pub row: u8,
    /// The digest of the file.
    pub bd: [u8; 64],
    /// The digest of the picks.
    pub pd: [u8; 64],
}

/// The tables of a file for one key and row, under their name.
pub struct Installed {
    pub(crate) row: u8,
    pub(crate) tr: [u8; 64],
    pub(crate) table: Table,
    pub(crate) name: Name,
    passed: Passed,
}

impl Installed {
    /// The pass to keep.
    pub fn passed(&self) -> Passed {
        self.passed
    }

    /// The steering name.
    pub fn name(&self) -> Name {
        self.name
    }
}

/// Why a file is not installed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    /// (B2) The file has another length.
    Length,
    /// (B3) The row is no centred row of the key's list.
    Row,
    /// (B4) Fewer trials pass than the row's bar.
    Rate,
}

/// The digest of the picks in a pass for this row and file.
fn kept_for(kept: Option<Passed>, number: u8, bd: &[u8; 64]) -> Option<[u8; 64]> {
    let p = kept?;
    if p.row == number && p.bd == *bd { Some(p.pd) } else { None }
}

/// Install, on the application's approval (B1). The test runs unless kept is a pass for these bytes and this row.
pub fn install(
    public: &Public,
    list: &List,
    number: u8,
    bytes: &[u8],
    kept: Option<Passed>,
) -> Result<Installed, Refused> {
    let file = File::read(bytes).ok_or(Refused::Length)?;
    let row = list::row(number).ok_or(Refused::Row)?;
    if !row.centred() || !list.rows().contains(&number) || row.format != public.format {
        return Err(Refused::Row);
    }
    let bd = digest(&public.rho, bytes);
    let mut table = Table::centred(public, row.dev2, params::derive(&row).cell, file);
    let pd = match kept_for(kept, number, &bd) {
        Some(pd) => pd,
        None => {
            let (_, pd) = rate(&mut table, &row, &bd).ok_or(Refused::Rate)?;
            table.set_t0(public.t0.clone());
            pd
        }
    };
    let passed = Passed { row: number, bd, pd };
    Ok(Installed { row: number, tr: public.tr, table, name: name(&row, &bd, &passed.pd), passed })
}

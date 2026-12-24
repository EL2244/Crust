//! The values of the clear form that a signer computes and the coordinator computes again from what is opened. A nonce
//! is held as L times itself, for L = 1 or 2. At L = 2 pair seeds fix its residue mod 2, and the residues of the
//! signers sum to zero. Residue, Nonce and Short read secrets at a signer, with no branch on them.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::Party;
use crate::arith::Pair;
use crate::arith::dots;
use crate::arith::image;
use crate::arith::isqrt;
use crate::arith::mul_sparse;
use crate::arith::zeros;
use crate::audit::AUDITS;
use crate::audit::centre;
use crate::describe::Description;
use crate::fips::Poly;
use crate::fips::Q;
use crate::fips::mat_vec;
use crate::frame::NONCE;
use crate::frame::h;
use crate::frame::pair_number;
use crate::group::Group;
use crate::hash::f;
use crate::pack;
use crate::params::Form;
use crate::params::Row;
use crate::sample::gaussian;
use crate::session::high;
use crate::session::opened_sum;
use crate::sets;
use crate::spread::within;
use crate::steer;
use crate::steer::Pick;
use crate::wipe::Wiped;
use crate::wipe::cut;
use crate::wipe::xor;
use core::hint::black_box;
use gauss::Shape;

/// The purposes of F that the clear form adds: the pair seeds of residues, and the bits that smooth a nonce.
pub(crate) const RESIDUE: u8 = 11;
const DIGITS: u8 = 12;

/// A key of the clear form, with the identity keys that a dispute reads and the shape of its nonces.
pub struct ClearGroup {
    pub(crate) g: Box<Group>,
    pub(crate) d: Description,
    pub(crate) nonce: Shape,
}
impl ClearGroup {
    /// The key of recovery data that hold the trusted description, if it is of the clear form.
    pub fn new(description: &[u8], data: &[u8]) -> Result<Self, Abort> {
        Self::of(crate::group::group(description, data)?, description)
    }
    pub(crate) fn of(g: Group, description: &[u8]) -> Result<Self, Abort> {
        if g.row.form() != Form::Clear {
            return Err(Abort::Refused);
        }
        let nonce = nonce_shape(&g.row);
        Ok(Self { g: Box::new(g), d: Description::read(description)?, nonce })
    }
    /// The group of the key.
    pub fn group(&self) -> &Group {
        &self.g
    }
}
/// The shape of a draw: half of a nonce at variances 32 V - 1/4 and V - 1/4, or at L = 1 the nonce at 32 V and V.
fn nonce_shape(row: &Row) -> Shape {
    let (v, l, k) = (row.places[0].v, row.level.l, row.level.k);
    if row.d == 2 {
        Shape::new((128 * v - 1, 4), (4 * v - 1, 4), l, k)
    } else {
        Shape::new((32 * v, 1), (v, 1), l, k)
    }
}

/// K, the live attempts of a mode.
pub(crate) fn live_count(row: &Row, mode: u8) -> usize {
    row.modes[usize::from(mode)]
}
/// K', the attempts of a commitment.
pub(crate) fn drawn(row: &Row, mode: u8) -> usize {
    live_count(row, mode) + AUDITS
}
/// n, the coefficients of a nonce.
fn length(row: &Row) -> usize {
    256 * (row.level.l + row.level.k)
}
/// Bytes of the pair seeds of one attempt: 48 for each co-signer, and none at L = 1.
pub(crate) fn seeds_len(row: &Row) -> usize {
    48 * (usize::from(row.t) - 1) * (row.d as usize - 1)
}
/// Bytes of a Reveal value.
pub(crate) fn reveal_len(row: &Row) -> usize {
    48 + AUDITS * (48 + seeds_len(row)) + 32 * (usize::from(row.t) - 1)
}
/// b, the bits of a coefficient of a response.
fn width(row: &Row) -> u32 {
    19 + row.d as u32
}
pub(crate) fn response_len(row: &Row) -> usize {
    32 * width(row) as usize * row.level.l
}

pub(crate) fn handle(g: &Group, mode: u8, list: &[u8]) -> Digest {
    h(&g.row, b"handle").part(&[mode]).part(list).public()
}
pub(crate) fn token(g: &Group, l: Party, hd: &Digest, salt: &Key, s: Parties, hds: &[u8]) -> Digest {
    h(&g.row, b"token").part(&g.gid).word(l).part(hd).part(salt).word(s).part(hds).public()
}

/// What all signers of a session share from Commit on: the mode, the signer set, their handles and the label rl.
pub(crate) struct Frame {
    pub mode: u8,
    pub s: Parties,
    pub hds: Vec<u8>,
    pub rl: Digest,
}
impl Frame {
    pub(crate) fn new(g: &Group, mode: u8, s: Parties, hds: Vec<u8>) -> Self {
        let rl = h(&g.row, b"residue-label").part(&g.gid).word(s).part(&hds).public();
        Self { mode, s, hds, rl }
    }
    /// ssid, for the rising indexes that aud takes out.
    pub(crate) fn session_id(
        &self,
        g: &Group,
        mu: &Digest,
        audited: &[usize],
        aud: &Key,
        cms: &[u8],
        sum: &[u8],
    ) -> Digest {
        let mut packed = Vec::new();
        for m in 0..audited.len() {
            packed.extend_from_slice(&(audited[m] as u16).to_le_bytes());
        }
        let head = h(&g.row, b"session").part(&g.gid).part(mu).word(self.s).part(&self.hds);
        head.part(&[self.mode]).part(&packed).part(aud).part(cms).part(sum).public()
    }
    /// Residue: the bits that the pair seeds of signer i at attempt j give, summed mod 2.
    fn residue(&self, g: &Group, i: Party, j: usize, seeds: &[u8]) -> Wiped<Vec<u8>> {
        let (others, len) = (sets::others_in(self.s, i), length(&g.row) / 8);
        let mut bits = Wiped::new(vec![0; len]);
        for m in 0..seeds.len() / 48 {
            let pair = pair_number(i, others[m]).to_le_bytes();
            let head = h(&g.row, b"residue").part(&self.rl).part(&pair).word(j as u16);
            xor(&mut bits.0, &head.part(&seeds[48 * m..48 * m + 48]).stream(len).0);
        }
        bits
    }
    /// Nonce j of signer i, times L, from its opened seed, the token and its pair seeds, and whether the draw is good.
    pub(crate) fn nonce(
        &self,
        c: &ClearGroup,
        i: Party,
        j: usize,
        opened: &[u8; 160],
        tk: &Digest,
        seeds: &[u8],
    ) -> (Wiped<Pair>, bool) {
        let row = &c.g.row;
        let mut both: Wiped<[u8; 96]> = h(row, b"nonce").part(tk).word(j as u16).secret();
        xor(&mut both.0[..], &opened[64..]);
        let (key, label): (Wiped<Key>, Wiped<Digest>) = (cut(&both.0[..], 0), cut(&both.0[..], 32));
        let (mut y, good) = gaussian(&row.level, &c.nonce, &key.0, NONCE, &label.0);
        if row.d == 2 {
            let (bits, res) = (digits(row, &key.0, &label.0), self.residue(&c.g, i, j, seeds));
            smooth(&mut y.0.one, &bits.0, &res.0, 0);
            smooth(&mut y.0.two, &bits.0, &res.0, 256 * row.level.l);
        }
        (y, good)
    }
}

/// Three runs of n fair bits.
fn digits(row: &Row, key: &Key, label: &Digest) -> Wiped<Vec<u8>> {
    let blocks = f(key, DIGITS, 0, (3 * length(row)).div_ceil(1088), label);
    let mut out = Wiped::new(Vec::with_capacity(136 * blocks.0.len()));
    for m in 0..blocks.0.len() {
        out.0.extend_from_slice(&blocks.0[m]);
    }
    out
}
/// Bit p of a string, the lowest first.
fn bit(b: &[u8], p: usize) -> i32 {
    i32::from((b[p / 8] >> (p % 8)) & 1)
}
/// 2 x + d + ((res - d) mod 2) on the coefficients from number first on, where d is the sum of three bits less 2.
fn smooth_poly(x: &mut Poly, bits: &[u8], res: &[u8], first: usize) {
    let n = 8 * res.len();
    for c in 0..256 {
        let at = first + c;
        let d = (bit(bits, at) + bit(bits, n + at) + bit(bits, 2 * n + at)).wrapping_sub(2);
        x[c] = x[c].wrapping_mul(2).wrapping_add(d).wrapping_add(bit(res, at).wrapping_sub(d) & 1);
    }
}
fn smooth(x: &mut [Poly], bits: &[u8], res: &[u8], first: usize) {
    for l in 0..x.len() {
        smooth_poly(&mut x[l], bits, res, first + 256 * l);
    }
}

/// x / L mod q, for x in 0..q-1.
fn part(row: &Row, x: i32) -> i32 {
    if row.d == 2 { x.wrapping_add(Q & (x & 1).wrapping_neg()) >> 1 } else { x }
}
/// Divides each value by L mod q.
pub(crate) fn divide(row: &Row, x: &mut Poly) {
    for c in 0..256 {
        x[c] = part(row, x[c]);
    }
}
fn cells_poly(row: &Row, x: &mut Poly) {
    for c in 0..256 {
        x[c] = high(row, part(row, x[c]));
    }
}
/// Appends the cells of the image of the nonce Y / L.
pub(crate) fn put_cells(g: &Group, y: &Pair, out: &mut Vec<Poly>) {
    let mut w = image(&g.a, y);
    #[cfg(test)]
    crate::wipe::noted::polys(&[&y.one[..], &y.two, &w.0].concat());
    for l in 0..w.0.len() {
        cells_poly(&g.row, &mut w.0[l]);
    }
    #[cfg(test)]
    crate::wipe::noted::polys(&w.0);
    out.extend_from_slice(&w.0);
}
/// The pick of each of count live attempts.
pub(crate) fn picks(
    g: &Group,
    mu: &Digest,
    sum: &[u8],
    pads: &[Wiped<Vec<u8>>],
    count: usize,
) -> Vec<Option<Pick>> {
    let mut out = Vec::new();
    for m in 0..count {
        let w = opened_sum(g, sum, pads, m);
        out.push(steer::steer(&g.row.level, &g.steer, g.row.hidden, g.row.filter, 8, mu, &w));
    }
    out
}

fn gap_poly(d: i32, ct: &Poly, cells: &Poly, out: &mut Poly) {
    for c in 0..256 {
        let middle = ((u64::from(cells[c] as u32) * 2 + 1).wrapping_mul(Q as u64) >> 11) as i32;
        out[c] = centre(out[c].wrapping_sub(ct[c]).wrapping_sub(middle.wrapping_mul(d)));
    }
}
/// 1 if 5 |v|^2 is at most bound, else 0.
fn light(v: &[Poly], bound: u64) -> u8 {
    1 ^ (black_box((bound as i64).wrapping_sub(dots(v, v).wrapping_mul(5))) as u64 >> 63) as u8
}
/// Short on a response z under the challenge c, for the public vector t of the signer and the cells that it committed
/// to: 1 if it holds, else 0.
pub(crate) fn short(g: &Group, c: &Poly, z: &[Poly], t: &[Poly], cells: &[Poly]) -> u8 {
    let (d, v, l, k) = (g.row.d, g.row.places[0].v, g.row.level.l as u64, g.row.level.k as u64);
    let mut gap = Wiped::new(zeros(t.len()));
    mat_vec(&g.a, z, &mut gap.0);
    for m in 0..t.len() {
        gap_poly(d as i32, &mul_sparse(c, &t[m]), &cells[m], &mut gap.0[m]);
    }
    within(z, (d * isqrt(1058 * v)) as i64)
        & within(&gap.0, (d * (isqrt(529 * v / 16) + 4100)) as i64)
        & light(z, 6 * 256 * l * d * d * 32 * v)
        & light(&gap.0, 6 * 256 * k * d * d * (v + 5_592_406))
}

fn fold_poly(top: i32, x: &Poly, out: &mut Poly) {
    for c in 0..256 {
        out[c] = top.wrapping_sub(x[c]);
    }
}
/// 2^(b - 1) - x on each value, which maps a response to its encoding and back.
fn fold(row: &Row, z: &[Poly]) -> Wiped<Vec<Poly>> {
    let mut out = Wiped::new(zeros(z.len()));
    for l in 0..z.len() {
        fold_poly(1 << (width(row) - 1), &z[l], &mut out.0[l]);
    }
    out
}
/// Appends a response at b bits a value. A value that is not short loses its high bits.
pub(crate) fn put_response(row: &Row, z: &[Poly], out: &mut Vec<u8>) {
    pack::put(out, &fold(row, z).0, width(row));
}
/// The response that b encodes.
pub(crate) fn read_response(row: &Row, b: &[u8]) -> Vec<Poly> {
    fold(row, &pack::take(b, width(row), row.level.l)).0.to_vec()
}

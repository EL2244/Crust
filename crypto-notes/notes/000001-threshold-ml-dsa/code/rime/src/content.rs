//! The public values of the forms with one round after the message, which each signer and the coordinator compute for
//! themselves: the total of a batch of commitments, its digest, the content that a message gives, and the picks.
use crate::Digest;
use crate::Parties;
use crate::Party;
use crate::arith::Pair;
use crate::arith::add_mod;
use crate::arith::add_times;
use crate::arith::image;
use crate::arith::zeros;
use crate::fips::Poly;
use crate::fips::add_product;
use crate::fips::freeze;
use crate::fips::ntt;
use crate::fips::settle;
use crate::frame::Framed;
use crate::frame::h;
use crate::group::Group;
use crate::narrow::Digit;
use crate::narrow::narrow;
use crate::pack;
use crate::params::Form;
use crate::params::Row;
use crate::sets;
use crate::steer::Pick;
use crate::steer::steer;
use crate::wipe::Wiped;

/// Bytes of a stamp: the digest of a batch, then a counter.
pub(crate) const STAMP: usize = 66;
/// The most bytes of a context string, which follows the stamp.
pub(crate) const CONTEXT: usize = 255 - STAMP;
/// The words of two bytes that the string of a fresh offset holds after its ten bytes of signs.
const WORDS: usize = 403;

/// Bytes of the high parts of the K nonces, at ten bits a value.
fn highs_len(row: &Row) -> usize {
    320 * row.level.k * row.attempts
}
/// Bytes of a commitment and of a total: the high parts of the nonces, then those of the columns at 18 bits.
pub(crate) fn total_len(row: &Row) -> usize {
    highs_len(row) + 576 * row.level.k * row.bases.len()
}
fn modulo(modulus: u32, v: &mut [Poly]) {
    for p in 0..256 * v.len() {
        v[p / 256][p % 256] = (v[p / 256][p % 256] as u32 % modulus) as i32;
    }
}
/// Appends the sum of the count polynomials that begin at byte at of each commitment.
fn put_sum(all: &[Vec<u8>], at: usize, count: usize, bits: u32, modulus: u32, out: &mut Vec<u8>) {
    let mut sum = zeros(count);
    for m in 0..all.len() {
        add_times(1, &pack::take(&all[m][at..], bits, count), &mut sum);
    }
    modulo(modulus, &mut sum);
    pack::put(out, &sum, bits);
}
/// The total of the signers' commitments, place by place. The moduli times 2^13 and 2^5 are q - 1.
pub(crate) fn total(row: &Row, all: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::with_capacity(total_len(row));
    put_sum(all, 0, row.level.k * row.attempts, 10, 1023, &mut out);
    put_sum(all, highs_len(row), row.level.k * row.bases.len(), 18, 261_888, &mut out);
    out
}
/// The digest cm of party j's seed sd, then its pad, which is secret until Bind.
pub(crate) fn opened(g: &Group, j: Party, sd: &[u8]) -> Wiped<[u8; 128]> {
    h(&g.row, b"commit").part(&g.gid).word(j).part(sd).secret()
}
/// The digest of a batch, from the list of digests with the total, and the pads (stamped form) or mu (plain form).
pub(crate) fn batch_digest(g: &Group, s: Parties, listed: &[u8], last: &[u8]) -> Digest {
    h(&g.row, b"batch").part(&g.gid).word(s).part(listed).part(last).public()
}
/// The digest of a stamped batch from the signers' seeds, and the first signer whose seed does not open its digest
/// (V15), or 0.
pub(crate) fn opened_batch(g: &Group, s: Parties, listed: &[u8], sds: &[u8]) -> (Digest, Party) {
    let (signers, mut pads, mut failed) = (sets::members(s), Vec::new(), 0);
    for m in 0..signers.len() {
        let o = opened(g, signers[m], &sds[48 * m..48 * m + 48]);
        failed = sets::first(failed, signers[m], o.0[..64] == listed[64 * m..64 * m + 64]);
        pads.extend_from_slice(&o.0[64..]);
    }
    (batch_digest(g, s, listed, &pads), failed)
}

/// What a batch, a message and the coordinator's counter give.
pub(crate) struct Content {
    dg: Digest,
    /// What the streams hash beside dg: mu in the stamped form, and the salt in the plain form.
    pub key: Vec<u8>,
    /// The stamp, which is empty in the plain form.
    pub stamp: Vec<u8>,
    mu: Digest,
    pub ssid: Digest,
    /// The K m digit polynomials, by attempt and then by column, or none if ssid fails its test.
    pub digits: Vec<Digit>,
    pub passes: bool,
}
fn stream(row: &Row, dg: &Digest, key: &[u8], kind: u8, k: usize) -> Framed {
    let mut tail = pack::join(key, &[kind]);
    tail.extend_from_slice(&(k as u16).to_le_bytes());
    h(row, b"content").part(dg).part(&tail)
}
/// The least 256 / b * b over the bases.
fn top(bases: &[u8]) -> u32 {
    let mut least = 256;
    for a in 0..bases.len() {
        let whole = 256 / bases[a] as u32 * bases[a] as u32;
        if whole < least {
            least = whole;
        }
    }
    least
}
/// Appends for each base b the digits of zero bytes, which are -(b / 2).
fn put_least(bases: &[u8], out: &mut Vec<Digit>) {
    for a in 0..bases.len() {
        out.push([-((bases[a] / 2) as i16); 256]);
    }
}
/// Adds the residues of the first 256 m bytes below top, in order.
fn add_kept(bases: &[u8], b: &[u8], d: &mut [Digit]) {
    let (top, mut at) = (top(bases), 0);
    for x in 0..b.len() {
        if (b[x] as u32) < top && at < 256 * bases.len() {
            d[at / 256][at % 256] += (b[x] % bases[at / 256]) as i16;
            at += 1;
        }
    }
}
/// The digits of all attempts.
fn digits(row: &Row, dg: &Digest, key: &[u8]) -> Vec<Digit> {
    let (m, mut out) = (row.bases.len(), Vec::new());
    for k in 0..row.attempts {
        put_least(&row.bases, &mut out);
        add_kept(&row.bases, &stream(row, dg, key, 1, k).stream(280 * m).0, &mut out[m * k..]);
    }
    out
}
/// The content whose ssid must begin with this many zero bits.
pub(crate) fn content(row: &Row, dg: &Digest, key: &[u8], bits: u32, stamp: Vec<u8>, mu: &Digest) -> Content {
    let ssid: Digest = stream(row, dg, key, 0, 0).public();
    let low = u32::from_le_bytes([ssid[0], ssid[1], ssid[2], ssid[3]]) & ((1 << bits) - 1) == 0;
    let digits = if low { digits(row, dg, key) } else { Vec::new() };
    let passes = low && narrow(row.attempts, row.bases.len(), row.tilt, &digits);
    Content { dg: *dg, key: key.to_vec(), stamp, mu: *mu, ssid, digits, passes }
}
/// The content of the stamped form, for a counter, a context of at most 189 bytes and a message.
pub(crate) fn stamped(g: &Group, dg: &Digest, ctr: u16, ctx: &[u8], msg: &[u8]) -> Content {
    let stamp = pack::join(dg, &ctr.to_le_bytes());
    let mu = g.mu(&pack::join(&stamp, ctx), msg);
    content(&g.row, dg, &mu, 8, stamp, &mu)
}
/// The content of the plain form, for a salt of 32 bytes.
pub(crate) fn plain(g: &Group, dg: &Digest, salt: &[u8], mu: &Digest) -> Content {
    content(&g.row, dg, salt, 17, Vec::new(), mu)
}

/// Word number at of the string of an offset, mod 2,048.
fn word(b: &[u8; 816], at: usize) -> usize {
    (b[10 + 2 * at] as usize + 256 * b[11 + 2 * at] as usize) % 2048
}
/// The number of the first word from number at on that is at most last, or 403 if there is none.
fn scan(b: &[u8; 816], at: usize, last: usize) -> usize {
    let mut next = at;
    while next < WORDS && word(b, next) > last {
        next += 1;
    }
    next
}
/// Sets entry e, with the words from number at on, and gives the number of the next word to read.
fn set_entry(b: &[u8; 816], e: usize, at: usize, y: &mut [Poly]) -> usize {
    let last = 1712 + e;
    let found = scan(b, at, last);
    let x = if found < WORDS { word(b, found) } else { last };
    y[last / 256][last % 256] = y[x / 256][x % 256];
    y[x / 256][x % 256] = 1 - 2 * ((b[e / 8] >> (e % 8)) & 1) as i32;
    if found < WORDS { found + 1 } else { WORDS }
}
/// The fresh offset of attempt k: 80 entries of 1 or -1 among 1,792, which make the commitment new for each content.
pub(crate) fn fresh(row: &Row, c: &Content, k: usize) -> Vec<Poly> {
    let b: [u8; 816] = stream(row, &c.dg, &c.key, 2, k).public();
    let (mut y, mut at) = (zeros(7), 0);
    for e in 0..80 {
        at = set_entry(&b, e, at, &mut y);
    }
    y
}

/// The transform of each polynomial.
pub(crate) fn put_transforms(v: &[Poly], out: &mut Vec<Poly>) {
    for l in 0..v.len() {
        out.push(ntt(&v[l]));
    }
    #[cfg(test)]
    crate::wipe::noted::polys(out);
}
fn widened(d: &Digit) -> Poly {
    let mut o = [0i32; 256];
    for i in 0..256 {
        o[i] = d[i] as i32;
    }
    o
}
fn add_products(d: &Poly, column: &[Poly], sums: &mut [[i64; 256]]) {
    for l in 0..column.len() {
        add_product(d, &column[l], &mut sums[l]);
    }
}
/// The digits times the columns, mod q. The columns are transforms, width polynomials each, and can be secret.
pub(crate) fn mix(d: &[Digit], columns: &[Poly], width: usize) -> Wiped<Vec<Poly>> {
    let (mut sums, mut out) = (Wiped::new(vec![[0i64; 256]; width]), Wiped::new(zeros(width)));
    for a in 0..d.len() {
        add_products(&ntt(&widened(&d[a])), &columns[width * a..width * (a + 1)], &mut sums.0);
    }
    for l in 0..width {
        out.0[l] = settle(&sums.0[l]);
    }
    #[cfg(test)]
    crate::wipe::noted::polys(&out.0);
    out
}
/// (x unit + half) mod q, for the values x of the count polynomials with which b starts.
fn lift(b: &[u8], bits: u32, count: usize, unit: i32, half: i32) -> Vec<Poly> {
    let mut v = pack::take(b, bits, count);
    for p in 0..256 * count {
        v[p / 256][p % 256] = freeze(v[p / 256][p % 256] * unit + half);
    }
    v
}
/// The pick of each attempt, for a content that passes. Its offset lacks the fresh one, which Combine adds.
pub(crate) fn picks(g: &Group, total: &[u8], c: &Content) -> Vec<Option<Pick>> {
    let (row, t) = (&g.row, g.row.t as i32);
    let (k, m, choices) = (row.level.k, row.bases.len(), if row.form() == Form::Plain { 16 } else { 1 });
    let highs = lift(total, 10, k * row.attempts, 1 << 13, 4095 * t);
    let (mut columns, mut out) = (Vec::new(), Vec::new());
    put_transforms(&lift(&total[highs_len(row)..], 18, k * m, 1 << 5, 15 * t), &mut columns);
    for j in 0..row.attempts {
        let mut w = image(&g.a, &Pair { one: fresh(row, c, j), two: highs[k * j..k * (j + 1)].to_vec() });
        add_mod(1, &mix(&c.digits[m * j..m * (j + 1)], &columns, k).0, &mut w.0);
        out.push(steer(&row.level, &g.steer, row.hidden, row.filter, choices, &c.mu, &w.0));
    }
    out
}

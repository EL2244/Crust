//! The values of the open form that a signer computes and the coordinator computes again from what is opened.
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::Party;
use crate::arith::Pair;
use crate::arith::add_mod;
use crate::arith::mul_sparse;
use crate::arith::zeros;
use crate::ext;
use crate::fips::Poly;
use crate::fips::Q;
use crate::fips::freeze;
use crate::fips::mat_vec;
use crate::frame::NONCE;
use crate::frame::h;
use crate::group::Group;
use crate::pack;
use crate::pack::join;
use crate::sample::gaussian;
use crate::sets;
use crate::wipe::Wiped;
use crate::wipe::cut;
use crate::wipe::xor;

/// The nonces of a commitment that are opened in place of being used.
pub(crate) const AUDITS: usize = 4;
/// The context of session signatures.
const CONTEXT: [u8; 20] = *b"rime/open-65/session";

/// K', the nonces of a commitment.
pub(crate) fn nonces(g: &Group) -> usize {
    g.row.attempts + AUDITS
}
/// The handle that commits to a list of digests of seeds.
pub(crate) fn handle(g: &Group, list: &[u8]) -> Digest {
    h(&g.row, b"handle").part(list).public()
}
pub(crate) fn token(g: &Group, l: Party, hd: &Digest, salt: &Key, s: Parties) -> Digest {
    h(&g.row, b"token").part(&g.gid).word(l).part(hd).part(salt).word(s).public()
}
/// The digest cm, then the pad of all K' parts.
pub(crate) fn commitment(g: &Group, l: Party, s: Parties, sd: &[u8]) -> Wiped<Vec<u8>> {
    commitment_of(g, l, s, sd, nonces(g))
}
/// The same for count parts.
pub(crate) fn commitment_of(g: &Group, l: Party, s: Parties, sd: &[u8], count: usize) -> Wiped<Vec<u8>> {
    h(&g.row, b"commit").part(&g.gid).word(l).word(s).part(sd).stream(64 + g.row.part_len() * count)
}
pub(crate) fn session_id(g: &Group, mu: &Digest, s: Parties, aud: &Key, cms: &[u8], sum: &[u8]) -> Digest {
    h(&g.row, b"session").part(&g.gid).part(mu).word(s).part(aud).part(cms).part(sum).public()
}

/// The digest of the seed ns of nonce j, then the 96 bytes that enter the nonce.
pub(crate) fn nonce_seed(g: &Group, l: Party, j: usize, ns: &[u8]) -> Wiped<[u8; 160]> {
    h(&g.row, b"nonce-seed").part(&g.gid).word(l).word(j as u16).part(ns).secret()
}
/// The digest of the seed cs of coin j, then the 8 bytes that enter the coin.
pub(crate) fn coin_seed(g: &Group, l: Party, j: usize, cs: &[u8]) -> Wiped<[u8; 72]> {
    h(&g.row, b"coin-seed").part(&g.gid).word(l).word(j as u16).part(cs).secret()
}
/// Nonce j at the place at, and whether its draw is good. The token holds the coordinator's salt, which comes after
/// the handle, so that a signer cannot choose its nonces.
pub(crate) fn nonce(g: &Group, at: usize, j: usize, opened: &[u8; 160], tk: &Digest) -> (Wiped<Pair>, bool) {
    let mut both: Wiped<[u8; 96]> = h(&g.row, b"nonce").part(tk).word(j as u16).secret();
    xor(&mut both.0[..], &opened[64..]);
    let (key, label): (Wiped<Key>, Wiped<Digest>) = (cut(&both.0[..], 0), cut(&both.0[..], 32));
    gaussian(&g.row.level, &g.nonce[at], &key.0, NONCE, &label.0)
}
/// Coin j, which the session identifier fixes only after all commitments.
pub(crate) fn coin(g: &Group, l: Party, j: usize, opened: &[u8; 72], ssid: &Digest) -> u64 {
    let mut word: [u8; 8] = h(&g.row, b"excuse").part(ssid).word(l).word(j as u16).public();
    xor(&mut word, &opened[64..]);
    u64::from_le_bytes(word)
}

/// The blur of attempt j.
pub(crate) fn blur(x: &Pair, j: usize) -> i64 {
    x.one[j / 256][j % 256] as i64 * 4096 + x.two[j / 256][j % 256] as i64
}

/// The list without its entry number at.
fn without(list: &[usize], at: usize) -> Vec<usize> {
    let mut out = Vec::new();
    for m in 0..list.len() {
        if m != at {
            out.push(list[m]);
        }
    }
    out
}
/// The indexes below count that the list lacks, rising.
pub(crate) fn others(count: usize, list: &[usize]) -> Vec<usize> {
    let mut out = Vec::new();
    for j in 0..count {
        if sets::index_of(list, j) == list.len() {
            out.push(j);
        }
    }
    out
}
/// The K live indexes: all below K' but the four that aud takes out, rising.
pub(crate) fn live(g: &Group, aud: &Key) -> Vec<usize> {
    live_of(nonces(g), aud)
}
/// The same among count indexes.
pub(crate) fn live_of(count: usize, aud: &Key) -> Vec<usize> {
    let mut list = others(count, &[]);
    for m in 0..AUDITS {
        let word = u32::from_le_bytes([aud[4 * m], aud[4 * m + 1], aud[4 * m + 2], aud[4 * m + 3]]);
        list = without(&list, word as usize % list.len());
    }
    list
}
/// cm and the live parts of the pad.
pub(crate) fn live_pad(g: &Group, stream: &[u8], live: &[usize]) -> Wiped<Vec<u8>> {
    let len = g.row.part_len();
    let mut out = Wiped::new(Vec::with_capacity(64 + len * live.len()));
    out.0.extend_from_slice(&stream[..64]);
    for m in 0..live.len() {
        out.0.extend_from_slice(&stream[64 + len * live[m]..64 + len * (live[m] + 1)]);
    }
    out
}

fn session_message(g: &Group, l: Party, ssid: &Digest) -> Vec<u8> {
    join(&join(&g.gid, &l.to_le_bytes()), ssid)
}
/// The signature of party l on the session, under the seed of its session key, unless signing does not end.
pub(crate) fn sign_session(g: &Group, l: Party, ssid: &Digest, seed: &Key, rnd: &Key) -> Option<Vec<u8>> {
    ext::sign(seed, &CONTEXT, &session_message(g, l, ssid), rnd)
}
pub(crate) fn signed_session(g: &Group, l: Party, ssid: &Digest, sig: &[u8]) -> bool {
    ext::verify(&g.ids[usize::from(l) - 1][64..], &CONTEXT, &session_message(g, l, ssid), sig)
}

/// The public image of the share of l in s.
pub(crate) fn share_image(g: &Group, l: Party, s: Parties) -> Vec<Poly> {
    let (all, mut t) = (sets::pieces(g.row.t, g.row.n), zeros(g.row.level.k));
    for m in 0..all.len() {
        add_mod(g.row.weight(l, s, all[m]), &g.images[m], &mut t);
    }
    t
}
/// a mod q in -(q-1)/2..(q-1)/2.
pub(crate) fn centre(a: i32) -> i32 {
    let r = freeze(a);
    r.wrapping_sub((((Q - 1) / 2).wrapping_sub(r) >> 31) & Q)
}
fn residue_poly(ct: &Poly, high: &Poly, out: &mut Poly) {
    for i in 0..256 {
        out[i] = centre(out[i].wrapping_sub(ct[i]).wrapping_sub(high[i] * 8192 + 4096));
    }
}
/// A z - c t - (2^13 hi + 2^12), centred mod q, for the share's image t and the commitment hi of the attempt.
pub(crate) fn residue(g: &Group, z: &[Poly], c: &Poly, t: &[Poly], high: &[Poly]) -> Wiped<Vec<Poly>> {
    let mut out = Wiped::new(zeros(t.len()));
    mat_vec(&g.a, z, &mut out.0);
    for l in 0..t.len() {
        residue_poly(&mul_sparse(c, &t[l]), &high[l], &mut out.0[l]);
    }
    out
}

fn fold_poly(x: &Poly, out: &mut Poly) {
    for i in 0..256 {
        out[i] = (1i32 << 19).wrapping_sub(x[i]);
    }
}
/// 2^19 - x on each value, which maps a response to its encoding and back.
fn fold(z: &[Poly]) -> Wiped<Vec<Poly>> {
    let mut out = Wiped::new(zeros(z.len()));
    for l in 0..z.len() {
        fold_poly(&z[l], &mut out.0[l]);
    }
    out
}
/// Appends a clear response at 20 bits a value. A value that is not short loses its high bits.
pub(crate) fn put_response(out: &mut Vec<u8>, z: &[Poly]) {
    pack::put(out, &fold(z).0, 20);
}
/// The response that b encodes. Each string of whole polynomials decodes.
pub(crate) fn read_response(b: &[u8]) -> Vec<Poly> {
    fold(&pack::take(b, 20, b.len() / 640)).0.to_vec()
}

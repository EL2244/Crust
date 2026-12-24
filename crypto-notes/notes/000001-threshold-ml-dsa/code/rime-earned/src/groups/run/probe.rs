//! Cheats, faults and views that need the state of a run, for tests alone.
use super::KeyGen;
use super::Source;
use super::points;
use super::public;
use super::store;
use crate::Digest;
use crate::Key;
use crate::wipe::Wiped;
use mldsa::Poly;
use mldsa::SignedPoly;

type Own = (Wiped<Vec<SignedPoly>>, Wiped<Digest>);
/// The second draws, changed as a fault would.
pub(crate) fn bent(mut x: Own, bend: u8) -> Own {
    x.0.0[14][255] = x.0.0[14][255].wrapping_add(i32::from(bend == 1));
    x.0.0[0][0] = x.0.0[0][0].wrapping_add(i32::from(bend == 3));
    x.0.0[7][100] = x.0.0[7][100].wrapping_add(i32::from(bend == 4));
    x.1.0[63] ^= u8::from(bend == 2);
    x
}
/// Makes the second draw of the part (1, 3, 4) or of Drawn (2) differ.
pub fn bend(k: &mut KeyGen, bend: u8) {
    k.bend = bend;
}
/// Flips a bit of the share (0), the own seed (1), the last shared seed (2), Drawn (3), the last root (4), the first
/// seed that the party deals (5), the last sum (6), or a high bit (7) or the first value (8) of the share.
/// From 9 on it changes the number, the seed of the run, of the key of ML-KEM or of the identity key, the hedge, the own
/// digest, sid, the salt, rho, the last list or the opening.
pub fn fault(k: &mut KeyGen, which: u8) {
    match which {
        9 => k.i ^= 1,
        10 => k.run.0[63] ^= 1,
        11 => k.kem.0[63] ^= 1,
        12 => k.identity.0[31] ^= 1,
        13 => k.hedge.0[31] ^= 1,
        14 => k.own[63] ^= 1,
        15 => k.sid[63] ^= 1,
        16 => k.salt[63] ^= 1,
        17 => k.rho[31] ^= 1,
        18 => *k.listed.last_mut().expect("a list") ^= 1,
        19 => *k.opening.0.last_mut().expect("an opening") ^= 1,
        0 => k.share.0[6][255] ^= 1,
        1 => k.seeds.own.0[31] ^= 1,
        2 => k.seeds.shared.0.last_mut().expect("a seed")[31] ^= 1,
        3 => k.drawn.0[63] ^= 1,
        4 => k.roots.0.last_mut().expect("a root")[63] ^= 1,
        5 => k.seeds.shared.0[super::dealt_by(&k.dealers, k.i)[0]][0] ^= 1,
        7 => k.share.0[6][255] ^= 1 << 31,
        8 => k.share.0[0][0] ^= 1,
        _ => k.sums.0.last_mut().expect("a sum")[255] ^= 1,
    }
}
/// Takes the guard again, as a party that cheats would.
pub fn reseal(k: &mut KeyGen) {
    k.guard = k.waiting();
}
fn place(k: &KeyGen, j: usize) -> usize {
    j - usize::from(j > k.i)
}
/// The value agree on other bytes for party j.
pub fn agree(k: &KeyGen, j: usize, sent: &[u8]) -> Key {
    *k.agree(k.i, j, place(k, j), sent).0
}
/// Whether the key of ML-KEM, the seed of the run, the links and the sums are gone.
pub fn dropped(k: &KeyGen) -> [bool; 4] {
    [*k.kem.0 == [0; 64], *k.run.0 == [0; 64], k.sent.is_empty(), k.sums.0.is_empty()]
}
/// The opening, and the commitment to any opening of this party.
pub fn opening(k: &KeyGen) -> Vec<u8> {
    k.opening.0.to_vec()
}
/// See opening.
pub fn commitment(k: &KeyGen, opening: &[u8]) -> Digest {
    public::commitment(&k.sid, k.i, opening)
}
/// The point or cover between this party and another one, in the direction named.
pub fn derived(k: &KeyGen, from: usize, to: usize) -> Vec<Poly> {
    k.derived(from, to, place(k, from + to - k.i)).0.to_vec()
}
/// The secret of the part, before round 3 drops it.
pub fn centre(k: &KeyGen) -> Digest {
    *k.draw::<64>(5, 0).0
}
/// After round 3: the image of the part with no mask, and the point of f_i for party j with no cover.
pub fn bare(k: &KeyGen, centre: &Digest, j: usize) -> (Vec<Poly>, Vec<Poly>) {
    let part = Source::new(&k.d.class, &k.sid, &k.salt).part(k.i, &k.seeds, centre).expect("a part");
    let image = super::image(&k.d.class, &k.rho, &part.0).expect("a matrix").0.to_vec();
    let (places, values) = k.fixed_points(&part.0);
    (image, points::through(&places, &values, j as u32 + 1).0.to_vec())
}
/// The share so far.
pub fn share(k: &KeyGen) -> Vec<Poly> {
    k.share.0.to_vec()
}
/// The value at x of the polynomial through these points.
pub fn through(places: &[u32], values: &[Vec<Poly>], x: u32) -> Vec<Poly> {
    let values: Vec<_> = values.iter().map(|v| Wiped::new(v.clone())).collect();
    points::through(places, &values, x).0.to_vec()
}
/// Whether two draws differ.
pub fn apart(a: &[SignedPoly], b: &[SignedPoly]) -> bool {
    super::differ(a, b) != 0
}
/// One polynomial of values below p' from a stream.
pub fn below(x: mldsa::Xof) -> Poly {
    points::below(x, (1 << 20) - 1, crate::prime::PRIME, 1).0[0]
}
/// A string under the host's tag, of the kind for runs (1) or for deals (2).
pub fn seal(host_key: &Key, kind: u8, string: &[u8]) -> Vec<u8> {
    let mut out = string.to_vec();
    store::seal(host_key, kind, &mut out);
    out
}
/// The record that the store of a run lies under, with its name.
pub fn inner(description: &[u8], record: &[u8]) -> (Vec<u8>, Digest) {
    let x = public::inner(&public::for_runs(description).expect("a description"), record).expect("a record");
    let name = x.name();
    (x.bytes, name)
}
/// The name of any record.
pub fn kid(record: &[u8]) -> Digest {
    public::kid(record)
}
/// The string of step 13 for any body.
pub fn string(kid: &Digest, i: usize, record: &[u8], body: &[u8]) -> Vec<u8> {
    public::string(kid, i, record, body).0.to_vec()
}
/// Secret values with their names.
pub type Named = Vec<(&'static str, Vec<u8>)>;
/// The seeds of the identity key and of the key of ML-KEM.
pub fn lasting(seed: &[u8; 64]) -> (Key, Digest) {
    (*super::identity_seed(seed).0, *super::kem_seed(seed).0)
}
/// The secrets of a run between two rounds, with those that the round in hand formed and dropped.
pub fn secrets(k: &KeyGen) -> Named {
    let words = |x: &[u32]| x[..8].iter().flat_map(|v| v.to_le_bytes()).collect::<Vec<_>>();
    let mut out = vec![("hedge", k.hedge.0.to_vec()), ("own seed", k.seeds.own.0.to_vec())];
    out.extend(k.seeds.shared.0.iter().filter(|x| **x != [0; 32]).map(|x| ("seed", x.to_vec())));
    if k.round == 1 {
        out.extend([("run", k.run.0.to_vec()), ("centre", centre(k).to_vec())]);
        for (a, link) in k.sent.iter().enumerate() {
            let pad = public::keyed(b"pad", &k.d.did, k.i, k.other(a), &k.own, &link.ct, &link.ss.0);
            out.extend([
                ("coins", k.draw::<32>(2, k.other(a)).0.to_vec()),
                ("shared key", link.ss.0.to_vec()),
            ]);
            out.push(("pad", super::stream(pad, 32).0.to_vec()));
        }
        return out;
    }
    out.extend(k.roots.0.iter().map(|x| ("root", x.to_vec())));
    if k.round == 3 {
        let mut copy = vec![[0; 256]; k.d.class.polys()];
        assert!(Source::new(&k.d.class, &k.sid, &k.salt).copy(k.i, &k.seeds, 1 << k.i, 1 << k.i, &mut copy));
        out.push(("own copy", words(&copy[0].map(|v| v as u32))));
        out.extend(k.sums.0.chunks(k.d.class.polys()).map(|x| ("Sum", words(&x[0].map(|v| v as u32)))));
        for a in 0..k.n() - 1 {
            let mask = super::hk(b"mask").with(&k.salt).with(&public::named(k.pair(a))).with(&k.roots.0[a]);
            out.push(("mask", words(&points::below(mask, (1 << 23) - 1, mldsa::ring::Q, 1).0[0])));
            out.push(("derived", words(&k.derived(k.i, k.other(a), a).0[0])));
            out.push(("derived", words(&k.derived(k.other(a), k.i, a).0[0])));
        }
    }
    if k.round >= 3 {
        out.extend([("Drawn", k.drawn.0.to_vec()), ("guard", k.guard.0.to_vec())]);
        out.push(("share", words(&k.share.0[0])));
    }
    out
}
/// After round 3: the part, under the centre that round 1 shows.
pub fn part(k: &KeyGen, centre: &Digest) -> Vec<SignedPoly> {
    Source::new(&k.d.class, &k.sid, &k.salt).part(k.i, &k.seeds, centre).expect("a part").0.to_vec()
}
/// The pair keys under the name of the key.
pub fn pair_keys(k: &KeyGen, kid: &Digest) -> Vec<Key> {
    k.pair_keys(kid).0.iter().copied().filter(|x| *x != [0; 32]).collect()
}

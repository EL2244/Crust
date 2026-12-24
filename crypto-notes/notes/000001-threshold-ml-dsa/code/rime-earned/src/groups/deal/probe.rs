//! Inner values and faults, for tests alone.
use super::*;
use crate::Parties;
use crate::groups::copies::Seeds;
use crate::groups::rests::FINE;
use crate::groups::rests::WHOLE;
use crate::groups::sets::choose;
use crate::params::Row;
use crate::signer::Secret;

/// A fault in a body.
#[derive(Clone, Copy, Debug)]
pub enum Bend {
    /// No fault.
    Nothing,
    /// A pair key of zeros.
    ZeroKey,
    /// Two equal pair keys.
    EqualKeys,
    /// A value of p' in the share.
    Wide,
    /// The value p' - 1 in the share, which is in range.
    Edge,
    /// A polynomial of zeros in the share.
    ZeroPolynomial,
    /// Another digest Drawn.
    Drawn,
    /// Another own seed.
    OwnSeed,
    /// Another last shared seed.
    SharedSeed,
    /// Another pair key.
    OtherKey,
    /// A chosen value in the share, at a polynomial and a place.
    Value(usize, usize, u32),
    /// A polynomial of zeros in the share, but for the value 1 at a place below 256.
    Lone(usize, usize),
    /// The pair key of the first party takes the bytes of that of the second, from a place on.
    Copied(usize, usize, usize),
    /// A high bit in the last value of the share, which its bytes do not hold.
    HighBit,
    /// Two values of p', in the first polynomial of the share and in a chosen one.
    WideTwice(usize),
    /// A polynomial of zeros in the share, but for two values 1.
    TwoOnes,
    /// Three equal pair keys.
    ThreeKeys,
}
fn bend(b: &mut Body, i: usize, how: Bend) {
    let (n, last) = (b.pairs.0.len(), b.share.0.len() - 1);
    let (j, l) = ((i + 1) % n, (i + 2) % n);
    match how {
        Bend::Nothing => (),
        Bend::ZeroKey => b.pairs.0[j] = ct::secret([0; 32]),
        Bend::EqualKeys => b.pairs.0[j] = b.pairs.0[l],
        Bend::Wide => b.share.0[last][255] = ct::secret(prime::PRIME),
        Bend::Edge => b.share.0[last][255] = prime::PRIME - 1,
        Bend::ZeroPolynomial => b.share.0[last] = [0; 256],
        Bend::Drawn => b.drawn.0[63] ^= 1,
        Bend::OwnSeed => b.seeds.own.0[0] ^= 1,
        Bend::SharedSeed => b.seeds.shared.0.last_mut().expect("a seed")[0] ^= 1,
        Bend::HighBit => b.share.0[last][255] |= 1 << 31,
        Bend::Value(l, c, x) => b.share.0[l][c] = x,
        Bend::Lone(l, c) => b.share.0[l] = core::array::from_fn(|x| u32::from(x == c)),
        Bend::Copied(j, l, from) => {
            let key = b.pairs.0[l];
            b.pairs.0[j][from..].copy_from_slice(&key[from..]);
        }
        Bend::OtherKey => b.pairs.0[j][0] ^= 1,
        Bend::WideTwice(l) => (b.share.0[0][0], b.share.0[l][9]) = (prime::PRIME, prime::PRIME),
        Bend::TwoOnes => b.share.0[last] = core::array::from_fn(|x| u32::from(x < 2)),
        Bend::ThreeKeys => (b.pairs.0[j], b.pairs.0[(l + 1) % n]) = (b.pairs.0[l], b.pairs.0[l]),
    }
}
std::thread_local! {
    static HOOKS: core::cell::Cell<(u32, usize)> = const { core::cell::Cell::new((0, usize::MAX)) };
}
/// On this thread, from now on: the set whose copies fail in each new source, and the party whose share a deal spoils.
pub fn hook(fails: u32, spoiled: usize) {
    HOOKS.set((fails, spoiled));
}
pub(crate) fn failing() -> u32 {
    HOOKS.get().0
}
pub(crate) fn spoil(bodies: &mut [Body]) {
    bodies.iter_mut().skip(HOOKS.get().1).take(1).for_each(|b| b.share.0[0][0] ^= 1);
}
/// The fault that hooks::strike names, on a store that a load has just formed: in sid, the salt, gid, the own key or
/// the class (1 to 8), or in a pair key, the own seed, the share or Drawn (9 to 12).
pub(crate) fn strike(x: &mut store::Store) {
    let bends = [Bend::OtherKey, Bend::OwnSeed, Bend::HighBit, Bend::Drawn];
    match usize::from(crate::hooks::strikes()) {
        n @ 1..9 => x.bend(n - 1),
        n @ 9..13 => bend(&mut x.body, 0, bends[n - 9]),
        _ => (),
    }
}
/// The faults 13 and 14, in the row and in the name of the group.
pub(crate) fn struck(mut g: Box<Group>) -> Box<Group> {
    g.row.x2 ^= u64::from(crate::hooks::strikes() == 13);
    g.gid[63] ^= u8::from(crate::hooks::strikes() == 14);
    g
}
/// A fault in the number (0) or in the name of the group (1) that the steps of a session read.
pub fn bend_seat(s: &mut Signer, which: usize) {
    s.i ^= Party::from(which == 0);
    s.g.gid[0] ^= u8::from(which == 1);
}
/// The string of party i with a fault under a true tag and a true keyed tag.
pub fn bent_string(description: &[u8], i: usize, string: &[u8], host_key: &Key, how: Bend) -> Vec<u8> {
    let d = Description::read(description).expect("a description");
    let at = Record::len(&d.class);
    let record = Record::read(&d, &string[..at]).expect("a record");
    let mut body = store::read(&record, i, &string[at..string.len() - store::SEAL]).expect("a store");
    bend(&mut body, i, how);
    sealed(host_key, DEALT, &crate::pack::join(&record.bytes, &store::write(&record, i, &body).0))
}
/// A string under the keyed tag of a kind.
pub fn sealed(host_key: &Key, kind: u8, string: &[u8]) -> Vec<u8> {
    let mut out = string.to_vec();
    store::seal(host_key, kind, &mut out);
    out
}
/// The string of party i under another record, with true tags.
pub fn moved_string(description: &[u8], i: usize, string: &[u8], host_key: &Key, other: &[u8]) -> Vec<u8> {
    let d = Description::read(description).expect("a description");
    let (old, new) = (Record::read(&d, &string[..other.len()]), Record::read(&d, other).expect("a record"));
    let body = store::read(&old.expect("a record"), i, &string[other.len()..string.len() - store::SEAL]);
    sealed(host_key, DEALT, &crate::pack::join(other, &store::write(&new, i, &body.expect("a store")).0))
}
/// A fault in the body of party i of a deal, before its parcels are made.
pub fn bend_deal(deal: &mut Deal, i: usize, how: Bend) {
    bend(&mut deal.bodies[i], i, how);
    deal.guard = waiting(deal);
}
/// No fault, or one in an own seed, a shared seed, a share, sid, the salt, a pair key, the last or first link key, the
/// record, the key of the deal, the seed that signs, or did, then the same at other places, but for the own seed, sid, the salt and did.
pub fn flip(d: &mut Deal, which: u8) {
    match which {
        0 => (),
        1 => d.bodies[0].seeds.own.0[31] ^= 1,
        2 => d.bodies[9].seeds.shared.0.last_mut().expect("a seed")[31] ^= 1,
        3 => d.bodies[4].share.0[6][255] ^= 1,
        4 => d.source.sid[63] ^= 1,
        5 => d.source.salt[63] ^= 1,
        6 => d.bodies[9].pairs.0[8][31] ^= 1,
        7 => d.links[9][0] ^= 1,
        8 => d.links[0][0] ^= 1,
        9 => d.record.bytes[300] ^= 1,
        10 => *d.key.0 = [0; 64],
        11 => d.signing.0[31] ^= 1,
        12 => d.d.did[63] ^= 1,
        13 => d.bodies[4].seeds.shared.0[0][0] ^= 1,
        14 => d.bodies[4].share.0[0][0] ^= 1,
        15 => d.bodies[4].pairs.0[0][0] ^= 1,
        16 => d.bodies[4].pairs.0[9][31] ^= 1,
        17 => d.key.0[63] ^= 1,
        18 => d.key.0[0] ^= 1,
        19 => d.signing.0[0] ^= 1,
        20 => *d.record.bytes.last_mut().expect("a record") ^= 1,
        _ => *d.links[4].last_mut().expect("a key") ^= 1,
    }
}
/// A parcel with another record or box, under a true signature of the seed's identity key for the link of an ask.
pub fn signed_parcel(seed: &[u8; 64], description: &[u8], i: usize, ask: &[u8], body: &[u8]) -> Vec<u8> {
    let msg = signed(&crate::groups::description_id(description), i, &ask[..KEM], body);
    crate::pack::join(body, &ext::sign(&identity_seed(seed).0, CONTEXT, &msg, &[0; 32]).expect("a signature"))
}
/// An ask for a chosen link key, under a true signature of the seed's identity key.
pub fn signed_ask(seed: &[u8; 64], description: &[u8], i: usize, ek: &[u8]) -> Vec<u8> {
    let msg = asked(&crate::groups::description_id(description), i, ek);
    crate::pack::join(ek, &ext::sign(&identity_seed(seed).0, CONTEXT, &msg, &[0; 32]).expect("a signature"))
}
/// The name of the bytes of a record, as a deal forms it.
pub fn name_of(record: &[u8]) -> Digest {
    hx(b"id").part(record).public()
}
/// A fault in sid, the salt, gid, the own key (0 to 3) or the class (from 4) in the memory of a loaded key.
pub fn bend_names(s: &mut Signer, which: usize) {
    if let Secret::Groups(x) = &mut s.secret {
        x.bend(which);
    }
}
/// A fault in the memory of a loaded key.
pub fn bend_signer(s: &mut Signer, how: Bend) {
    if let Secret::Groups(x) = &mut s.secret {
        bend(&mut x.body, usize::from(s.i), how);
    }
}
/// Makes the copies of the set z fail, in a loaded key or in a deal.
pub fn fail_signer(s: &mut Signer, z: u32) {
    if let Secret::Groups(x) = &mut s.secret {
        x.source.fails = z;
    }
}
/// See fail_signer.
pub fn fail_deal(deal: &mut Deal, z: u32) {
    deal.source.fails = z;
}
/// Sets the variances that the range test of a loaded key reads, under a new seal.
pub fn set_range(s: &mut Signer, x1: u64, x2: u64) {
    (s.g.row.x1, s.g.row.x2) = (x1, x2);
    crate::session::units::reseal(s);
}
/// The rest and the answering share for a set.
#[allow(clippy::type_complexity)]
pub fn formed(s: &Signer, set: Parties) -> Result<(Vec<[i64; 256]>, Vec<SignedPoly>), Abort> {
    let x = s.form(set)?;
    Ok((x.rest.0.to_vec(), x.answer.0.to_vec()))
}
/// The own key and the key with party l.
pub fn keys(s: &Signer, l: Party) -> (Key, Key) {
    (*s.own(), *s.pair(l).0)
}
/// Sum(i, j) from the seeds of a loaded key.
pub fn sum_with(s: &Signer, j: usize) -> Vec<SignedPoly> {
    match &s.secret {
        Secret::Groups(x) => x.source.sum(usize::from(s.i), &x.body.seeds, j).expect("a sum").0.to_vec(),
        _ => Vec::new(),
    }
}
/// A value of the share in memory.
pub fn share_value(s: &Signer, l: usize, c: usize) -> u32 {
    match &s.secret {
        Secret::Groups(x) => x.body.share.0[l][c],
        _ => 0,
    }
}
/// The pair keys of the store, by party.
pub fn stored_keys(s: &Signer) -> Vec<Key> {
    match &s.secret {
        Secret::Groups(x) => x.body.pairs.0.to_vec(),
        _ => Vec::new(),
    }
}

/// Step 5 on shares of a polynomial of this degree, after a change of the share of party i or of the key.
pub fn step_five(row: &Row, degree: usize, change: impl Fn(&mut [Vec<Poly>], &mut [Poly])) -> bool {
    let class = Class::of(row).expect("a class");
    let mut bodies: Vec<Body> = (0..class.n()).map(|_| Body::blank(&class)).collect();
    let mut first = vec![[3; 256]; class.l()];
    share_out(degree + 1, &[9; 64], &first, &mut bodies);
    let mut shares: Vec<Vec<Poly>> = bodies.iter().map(|b| b.share.0.to_vec()).collect();
    change(&mut shares, &mut first);
    bodies.iter_mut().zip(shares).for_each(|(b, x)| *b.share.0 = x);
    adds_up(class.t(), &bodies, &first)
}

/// The row under other sizes and widths, for the comparison with Glaze's vectors.
pub fn reshaped(row: &Row, t: usize, n: usize, h: usize, widths: (u64, u64)) -> Row {
    let mut row = row.clone();
    (row.t, row.n, row.h, row.p1, row.p2) = (t, n, h, widths.0, widths.1);
    row
}
/// The variances and the weights for T signers.
pub fn numbers(row: &Row) -> (Vec<[u64; 2]>, Vec<[i64; 3]>) {
    let class = Class::of(row).expect("a class");
    ((1..=class.m()).map(|z| class.steps(z)).collect(), class.weights(row.t)[..class.m()].to_vec())
}
/// The digest cd.
pub fn class_digest(row: &Row) -> Digest {
    Class::of(row).expect("a class").digest()
}
/// The least R1 and R2 that bound 2^20 times the variance of a rest, and those of the row.
pub fn variances(row: &Row) -> ([u64; 2], [u64; 2]) {
    let class = Class::of(row).expect("a class");
    let (w, idle, mut sum) = (class.weights(row.t), class.m() - 1, [0u128; 2]);
    for z in 1..=class.m() {
        for j in 1..=if z <= class.small() { z } else { 1 } {
            let count = (choose(row.t - 1, j - 1) * choose(idle, z - j)) as u128 * class.kappa(z) as u128;
            let weight = u128::from(w[z - 1][j - 1].unsigned_abs());
            (0..2).for_each(|p| sum[p] += count * weight * weight * u128::from(class.steps(z)[p]));
        }
    }
    let unit = u128::from(row.den()) * class.kappa_bar() as u128;
    (sum.map(|x| x.div_ceil((unit * unit) << 38) as u64), [row.x1, row.x2])
}
/// The draws of a party on the fixed inputs of Glaze's vectors.
pub struct Fixed {
    source: Source,
    seeds: Seeds,
}
impl Fixed {
    /// The own seed has 32 bytes of value 255, seed x has 32 of value x mod 251, sid has ones and the salt twos.
    pub fn new(row: &Row) -> Fixed {
        let class = Class::of(row).expect("a class");
        let mut seeds = Seeds::blank(&class);
        *seeds.own.0 = [255; 32];
        seeds.shared.0.iter_mut().enumerate().for_each(|(x, seed)| *seed = [(x % 251) as u8; 32]);
        Fixed { source: Source::new(&class, &[1; 64], &[2; 64]), seeds }
    }
    /// Whether the sum of a rest fails once the copies of z fail.
    pub fn rest_fails(&mut self, z: u32, i: usize, set: u32) -> bool {
        self.source.fails = z;
        self.source.sums(i, &self.seeds, &[set]).is_none()
    }
    /// Root.
    pub fn root(&self, i: usize, group: u32) -> Digest {
        *self.source.root(i, &self.seeds, group).0
    }
    /// Part, on 64 bytes of value 3.
    pub fn part(&self, i: usize) -> Vec<SignedPoly> {
        self.source.part(i, &self.seeds, &[3; 64]).expect("a part").0.to_vec()
    }
    /// Drawn.
    pub fn drawn(&self, i: usize) -> Digest {
        *self.source.drawn(i, &self.seeds).expect("a digest").0
    }
    /// Sum, in four bytes a value.
    pub fn sums(&self, i: usize) -> Vec<u8> {
        let mut out = Vec::new();
        assert!(self.source.put_sums(i, &self.seeds, &mut out));
        out
    }
    /// The weighted sum, D times the rest and 2^10 D times the rest, with kappa-bar.
    pub fn rests(&self, i: usize, set: u32) -> ([Vec<[i64; 256]>; 3], i64) {
        let sum = self.source.sums(i, &self.seeds, &[set]).expect("a sum").0.to_vec();
        let (mut whole, mut fine) = (sum.clone(), sum.clone());
        self.source.round(&mut whole, WHOLE);
        self.source.round(&mut fine, FINE);
        ([sum, whole, fine], self.source.class.kappa_bar())
    }
    /// The rounding of given sums.
    pub fn rounded(&self, sums: &[[i64; 256]]) -> Vec<[i64; 256]> {
        let mut out = sums.to_vec();
        self.source.round(&mut out, FINE);
        out
    }
    /// Whether Part, Sum(i, j) and Drawn are formed while the copies of the set z fail.
    pub fn failing(&mut self, z: u32, i: usize, j: usize) -> [bool; 3] {
        self.source.fails = z;
        let (part, sum) = (self.source.part(i, &self.seeds, &[3; 64]), self.source.sum(i, &self.seeds, j));
        [part.is_some(), sum.is_some(), self.source.drawn(i, &self.seeds).is_some()]
    }
    /// The salt.
    pub fn salt(&self) -> Digest {
        self.source.salt
    }
}
/// The secrets of a deal on the dealer's seed and fresh bytes.
pub fn of_deal(x: &Deal, seed: &[u8; 64], fresh: &[u8; 64]) -> Vec<(&'static str, Vec<u8>)> {
    let words = |x: &[u32]| x[..8].iter().flat_map(|v| v.to_le_bytes()).collect::<Vec<_>>();
    let bytes: Wiped<Digest> = h(b"deal-bytes").part(&x.d.did).part(seed).part(fresh).secret();
    let mut out = vec![("key of the deal", x.key.0.to_vec()), ("bytes of the deal", bytes.0.to_vec())];
    let (mut s, mut next) = (vec![[0; 256]; x.d.class.polys()], vec![[0; 256]; x.d.class.l()]);
    let mut copy = s.clone();
    for (i, b) in x.bodies.iter().enumerate() {
        assert!(add_part(&x.source, &x.key.0, i, b, &mut s));
        let coins = draw::<32>(&x.key.0, 4, 1 << i);
        let (ct, shared) = ext::encaps(&x.links[i], &coins.0);
        let centre = draw::<64>(&x.key.0, 3, 1 << i);
        let part = x.source.part(i, &b.seeds, &centre.0).expect("a part");
        assert!(x.source.copy(i, &b.seeds, 1 << i, 1 << i, &mut copy));
        out.extend([("centre", centre.0.to_vec()), ("part", words(&part.0[0].map(|v| v as u32)))]);
        out.push(("own copy", words(&copy[0].map(|v| v as u32))));
        out.push(("coin of a signature", draw::<32>(&x.key.0, 5, 1 << i).0.to_vec()));
        out.extend([("coins", coins.0.to_vec()), ("shared key", shared.0.to_vec())]);
        out.push(("pad", pad(&x.d.did, i, &ct, &shared.0, 32).0.to_vec()));
        out.extend([("own seed", b.seeds.own.0.to_vec()), ("share", words(&b.share.0[0]))]);
        out.extend(b.seeds.shared.0.iter().map(|x| ("seed", x.to_vec())));
        out.extend(b.pairs.0.iter().filter(|x| **x != [0; 32]).map(|x| ("pair key", x.to_vec())));
    }
    let mut d = hx(b"deal-shares").part(&x.key.0[..]).stream();
    for _ in 1..x.d.class.t() {
        fill(&mut d, &mut next);
        out.push(("coefficient", words(&next[0])));
    }
    out.push(("key", words(&s[0].map(|v| v as u32))));
    out.push(("key mod p'", words(&residues(&s[..1]).0[0])));
    out.push(("key mod q", words(&ring::lifted(&s[0]))));
    out
}
/// The link key of a receiver on a seed and fresh bytes, and the coin of its ask.
pub fn of_receiver(x: &Receiver, seed: &[u8; 64], fresh: &[u8; 64]) -> (Digest, Key) {
    let both: Wiped<[u8; 96]> = h(b"link").part(&x.d.did).word(x.i as u16).part(seed).part(fresh).secret();
    (*x.dz.0, *cut::<32>(&both.0[..], 64).0)
}

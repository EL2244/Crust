//! What a party keeps of a key, the tests of a load, and the rest and the share for a signer set.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::Party;
use crate::frame::h;
use crate::group::Group;
use crate::groups::class::Class;
use crate::groups::copies::Seeds;
use crate::groups::copies::Source;
use crate::groups::draw::hx;
use crate::groups::record::Record;
use crate::groups::rests::FINE;
use crate::groups::sets;
use crate::groups::shamir;
use crate::params::Row;
use crate::signer::Formed;
use crate::signer::Secret;
use crate::signer::Signer;
use crate::test;
use crate::wipe::Wiped;
use crate::wipe::same;
use core::hint::black_box;
use mldsa::Poly;
use mldsa::encode;

/// Bytes of the tag of a store, of its name and of the keyed tag of a string.
const TAG: usize = 32;
const NAME: usize = 16;
pub(crate) const SEAL: usize = 32;

/// The secrets of a party.
pub(crate) struct Body {
    /// The pair keys by party. The own place holds zeros, which fit reads and no stored byte holds.
    pub pairs: Wiped<Vec<Key>>,
    pub seeds: Seeds,
    /// f(i + 1), as residues.
    pub share: Wiped<Vec<Poly>>,
    pub drawn: Wiped<Digest>,
}
impl Body {
    /// A body of zeros, to be written in place.
    pub(crate) fn blank(class: &Class) -> Self {
        Self {
            pairs: Wiped::new(vec![[0; 32]; class.n()]),
            seeds: Seeds::blank(class),
            share: Wiped::new(vec![[0; 256]; class.l()]),
            drawn: Wiped::new([0; 64]),
        }
    }
    /// The N - 1 pair keys, joined, in a vector with room for this many bytes.
    fn keys(&self, i: usize, room: usize) -> Wiped<Vec<u8>> {
        let mut out = Wiped::new(Vec::with_capacity(room));
        for j in 0..self.pairs.0.len() {
            if j != i {
                out.0.extend_from_slice(&self.pairs.0[j]);
            }
        }
        out
    }
    /// The bytes before the tag, for a share with values below 2^20, in a vector with room for tag and name.
    fn bytes(&self, class: &Class, i: usize) -> Wiped<Vec<u8>> {
        let mut out = self.keys(i, size(class));
        out.0.extend_from_slice(&self.seeds.own.0[..]);
        for j in 0..self.seeds.shared.0.len() {
            out.0.extend_from_slice(&self.seeds.shared.0[j]);
        }
        let at = out.0.len();
        out.0.resize(at + 640 * class.l(), 0);
        for l in 0..class.l() {
            encode::pack(&self.share.0[l], 20, &mut out.0, at + 640 * l);
        }
        out.0.extend_from_slice(&self.drawn.0[..]);
        out
    }
    /// The body in the bytes of a store of their length.
    fn read(class: &Class, i: usize, b: &[u8]) -> Self {
        let (mut x, n) = (Body::blank(class), class.n());
        for j in 0..n - 1 {
            x.pairs.0[j + usize::from(j >= i)].copy_from_slice(&b[32 * j..32 * (j + 1)]);
        }
        x.seeds.own.0.copy_from_slice(&b[32 * (n - 1)..32 * n]);
        for j in 0..class.seeds() {
            x.seeds.shared.0[j].copy_from_slice(&b[32 * (n + j)..32 * (n + j + 1)]);
        }
        let at = 32 * (n + class.seeds());
        for l in 0..class.l() {
            x.share.0[l] = encode::unpack(b, at + 640 * l, 20);
        }
        x.drawn.0.copy_from_slice(&b[at + 640 * class.l()..at + 640 * class.l() + 64]);
        x
    }
}

/// Bytes of a store.
pub(crate) fn size(class: &Class) -> usize {
    32 * (class.n() + class.seeds()) + 640 * class.l() + 64 + TAG + NAME
}
/// The tag, which has no key and finds faults only.
fn tag(name: &Digest, i: usize, body: &[u8]) -> Wiped<[u8; TAG]> {
    hx(b"store").part(name).part(&(i as u16).to_le_bytes()).part(body).secret()
}
/// The first 14 bytes of the record's name, and the party.
fn label(name: &Digest, i: usize) -> Vec<u8> {
    crate::pack::join(&name[..NAME - 2], &(i as u16).to_le_bytes())
}
/// The store of party i under a record: the body, its tag and the name.
pub(crate) fn write(record: &Record, i: usize, body: &Body) -> Wiped<Vec<u8>> {
    let (name, mut out) = (record.name(), body.bytes(&record.class, i));
    let made = tag(&name, i, &out.0);
    out.0.extend_from_slice(&made.0[..]);
    out.0.extend_from_slice(&label(&name, i));
    out
}

/// 1 if x is zero, for x below 2^31.
#[inline(always)]
fn zero(x: u32) -> u32 {
    x.wrapping_sub(1) >> 31
}
/// Not zero if a polynomial has a value of p' or more, or is zero.
pub(crate) fn unfit(x: &Poly) -> u32 {
    let (mut over, mut any) = (0, 0);
    for c in 0..256 {
        over |= (x[c] >> 20) | (x[c].wrapping_add(3) >> 20);
        any |= x[c];
    }
    over | zero(any)
}
/// 1 if two keys are equal.
fn equal(a: &Key, b: &Key) -> u32 {
    let mut d = 0;
    for x in 0..32 {
        d |= a[x] ^ b[x];
    }
    zero(u32::from(d))
}
/// Not zero if key j equals a key at a lower place.
fn repeated(keys: &[Key], j: usize) -> u32 {
    let mut any = 0;
    for l in 0..j {
        any |= equal(&keys[j], &keys[l]);
    }
    any
}
/// Whether the share is in range with no zero polynomial, and the pair keys are unlike. The own place holds zeros,
/// so a key of zeros fails too. Only the verdict shows.
fn fit(body: &Body) -> bool {
    let mut bad = 0;
    for l in 0..body.share.0.len() {
        bad |= unfit(&body.share.0[l]);
    }
    for j in 0..body.pairs.0.len() {
        bad |= repeated(&body.pairs.0, j);
    }
    ct::open(black_box(bad) == 0)
}
/// The tests of a load on a store, but for Drawn.
pub(crate) fn read(record: &Record, i: usize, b: &[u8]) -> Result<Body, Abort> {
    let (class, name) = (&record.class, record.name());
    if i >= class.n() || b.len() != size(class) {
        return Err(Abort::Malformed);
    }
    let end = b.len() - TAG - NAME;
    if !same(&b[end + TAG..], &label(&name, i)) {
        return Err(Abort::Refused);
    }
    if !same(&tag(&name, i, &b[..end]).0[..], &b[end..end + TAG]) {
        return Err(Abort::Nobody);
    }
    let body = Body::read(class, i, b);
    if fit(&body) { Ok(body) } else { Err(Abort::Nobody) }
}
/// Whether Drawn comes out as a body holds it, with no failed draw.
pub(crate) fn draws(source: &Source, i: usize, body: &Body) -> bool {
    match source.drawn(i, &body.seeds) {
        Some(x) => same(&x.0[..], &body.drawn.0[..]),
        None => false,
    }
}

/// The keyed tag of a string of one kind, under the host's key.
fn keyed(host_key: &Key, kind: u8, b: &[u8]) -> Wiped<[u8; SEAL]> {
    h(b"sealed").part(host_key).part(&[kind]).part(b).secret()
}
/// Appends the keyed tag to a string, in a vector that has room for it.
pub(crate) fn seal(host_key: &Key, kind: u8, string: &mut Vec<u8>) {
    let made = keyed(host_key, kind, string);
    string.extend_from_slice(&made.0[..]);
}
/// The length of a string without its keyed tag, if the tag holds and the key is not zero.
pub(crate) fn unseal(host_key: &Key, kind: u8, b: &[u8]) -> Result<usize, Abort> {
    if b.len() < SEAL {
        return Err(Abort::Malformed);
    }
    let end = b.len() - SEAL;
    if !same(host_key, &[0; 32]) && same(&keyed(host_key, kind, &b[..end]).0[..], &b[end..]) {
        Ok(end)
    } else {
        Err(Abort::Fault)
    }
}

/// A loaded store.
pub(crate) struct Store {
    gid: Digest,
    i: usize,
    /// The name of the record, and the tag that the store had at its load.
    name: Digest,
    tag: Wiped<[u8; TAG]>,
    pub(crate) source: Source,
    pub(crate) body: Body,
    own: Wiped<Key>,
    /// The digest held, from a second derivation of what the load formed beside the store.
    seal: Wiped<Key>,
}
/// kappa_i, from the pair keys.
fn own_key(gid: &Digest, i: usize, body: &Body) -> Wiped<Key> {
    h(b"own").part(gid).word(i as u16).part(&body.keys(i, 32 * body.pairs.0.len()).0).secret()
}
/// The store of a body that was read from the bytes b, with no seal yet.
fn formed(record: &Record, gid: &Digest, i: usize, body: Body, b: &[u8]) -> Box<Store> {
    let own = own_key(gid, i, &body);
    let (name, tag, source) = (record.name(), crate::wipe::cut(b, b.len() - TAG - NAME), record.source());
    Box::new(Store { gid: *gid, i, name, tag, source, body, own, seal: Wiped::new([0; 32]) })
}
/// Held on a second derivation from the record and the bytes of the store.
#[inline(never)]
fn again(record: &Record, gid: &Digest, i: usize, b: &[u8]) -> Wiped<Key> {
    formed(record, gid, i, Body::read(&record.class, i, b), b).held(&record.class.row)
}
/// The signer of a store under a record that passed its tests and the name gid of the key: all tests of a load,
/// Drawn, and step 1 of Keys on the values in memory. A failed test on a secret is a fault.
pub(crate) fn load(record: &Record, gid: &Digest, i: usize, b: &[u8]) -> Result<Signer, Abort> {
    let mut store = formed(record, gid, i, fault(read(record, i, b))?, b);
    #[cfg(feature = "trial-rows")]
    crate::groups::deal::probe::strike(&mut store);
    store.seal = again(black_box(record), black_box(gid), black_box(i), black_box(b));
    if !store.draws() {
        return Err(Abort::Fault);
    }
    let g = record.group(gid)?;
    #[cfg(feature = "trial-rows")]
    let g = crate::groups::deal::probe::struck(g);
    if !store.serves(&g, i as Party) {
        return Err(Abort::Fault);
    }
    Ok(Signer { g, i: i as Party, secret: Secret::Groups(store) })
}

impl Store {
    /// Held: the digest of the names, the own key, the class and the row of the group.
    fn held(&self, row: &Row) -> Wiped<Key> {
        let x = h(b"held").part(&self.gid).word(self.i as u16).part(&self.source.sid).part(&self.source.salt);
        x.part(&self.own.0[..]).part(&self.source.class.numbers()).part(&row.record()).secret()
    }
    /// Whether Drawn comes out as stored, with no failed draw.
    fn draws(&self) -> bool {
        match self.source.drawn(self.i, &self.body.seeds) {
            Some(x) => same(&x.0[..], &self.body.drawn.0[..]),
            None => false,
        }
    }
    #[cfg(feature = "trial-rows")]
    pub(crate) fn bend(&mut self, which: usize) {
        match which {
            0 => self.source.sid[0] ^= 1,
            1 => self.source.salt[0] ^= 1,
            2 => self.gid[0] ^= 1,
            3 => self.own.0[0] ^= 1,
            _ => self.source.class.bend(which - 4),
        }
    }
    #[cfg(feature = "trial-rows")]
    pub(crate) fn spoil(&mut self, which: usize) -> bool {
        let last = self.body.pairs.0.len() - 1;
        match which {
            0 => self.body.pairs.0.fill([0; 32]),
            1 => self.body.pairs.0[last][31] ^= 1,
            2 => self.body.pairs.0[self.i + 1][0] ^= 1,
            3 => self.i ^= 1,
            4 => self.seal.0[31] ^= 1,
            5..8 => self.bend(which - 3),
            _ => return false,
        }
        true
    }
    #[cfg(feature = "trial-rows")]
    pub(crate) fn reseal(&mut self, row: &Row) {
        self.seal = self.held(row);
    }
    /// Step 1 of Keys: the share is in range, and tag and held come out as at the load.
    fn sound(&self, row: &Row) -> bool {
        let bytes = self.body.bytes(&self.source.class, self.i);
        let tagged = same(&tag(&self.name, self.i, &bytes.0).0[..], &self.tag.0[..]);
        fit(&self.body) && tagged && same(&self.held(row).0[..], &self.seal.0[..])
    }
    /// Whether step 1 of Keys passes, and the signer's group and number are those of the store.
    fn serves(&self, g: &Group, i: Party) -> bool {
        usize::from(i) == self.i && same(&g.gid, &self.gid) && self.sound(&g.row)
    }
    /// Paired: group and number are those of the store, the pair keys give the own key, and held comes out.
    pub(crate) fn paired(&self, g: &Group, i: Party) -> bool {
        let named = usize::from(i) == self.i && same(&g.gid, &self.gid);
        named && self.owns() && same(&self.held(&g.row).0[..], &self.seal.0[..])
    }
    /// Whether the pair keys in memory give the own key in memory.
    fn owns(&self) -> bool {
        same(&own_key(&self.gid, self.i, &self.body).0[..], &self.own.0[..])
    }
    /// kappa_i.
    pub(crate) fn own(&self) -> &Key {
        &self.own.0
    }
    /// kappa_il.
    pub(crate) fn pair(&self, l: Party) -> Wiped<Key> {
        let (i, key) = (self.i as Party, &self.body.pairs.0[usize::from(l)]);
        let (low, high) = if i < l { (i, l) } else { (l, i) };
        h(b"pair").part(&self.gid).word(low).word(high).part(key).secret()
    }
    /// Keys, for a set of T parties that holds i: the tag again, the rest with its range test, and the share under the
    /// weight of this set.
    pub(crate) fn form(&self, g: &Group, i: Party, set: Parties) -> Result<Formed, Abort> {
        if !self.serves(g, i) {
            return Err(Abort::Nobody);
        }
        let mut rest = match self.source.sums(self.i, &self.body.seeds, &[set as u32]) {
            Some(x) => x,
            None => return Err(Abort::Nobody),
        };
        self.source.round(&mut rest.0, FINE);
        if !ct::open(test::in_range(&g.row, &rest.0)) {
            return Err(Abort::Nobody);
        }
        let weight = shamir::weight(&sets::members(set as u32), self.i, 0);
        Ok(Formed { rest, answer: shamir::scaled(&self.body.share.0, weight) })
    }
}
/// At a load the store is the party's own, so a failed test of its tag, its share or its keys is a fault.
fn fault(read: Result<Body, Abort>) -> Result<Body, Abort> {
    match read {
        Err(Abort::Nobody) => Err(Abort::Fault),
        other => other,
    }
}

//! The description, the record with its certificate, and the store from which a party takes its keys.
use crate::Abort;
use crate::Digest;
use crate::STACK;
use crate::Workers;
use crate::class::Class;
use crate::drawn;
use crate::draws::Source;
use crate::hash;
use crate::list;
use crate::list::List;
use crate::number;
use crate::params;
use crate::rests;
use crate::rests::Direct;
use crate::same;
use crate::secret;
use crate::sets;
use crate::space;
use glaze::centred::Installed;
use glaze::dealer;
use glaze::fips::Public;
use glaze::key;
use glaze::params::Row;
use glaze::ring::Int;
use glaze::session;
use glaze::session::Group;
use glaze::session::Key;
#[cfg(feature = "joined")]
use glaze_joined::{form::Form, install, keys};
use glaze_proof::Params;
use mldsa::ring;
use mldsa::ring::Poly;
use pingo::ext;
use pingo::ext::IDENTITY;
use pingo::ext::KEM;
use pingo::ext::SIGNATURE;
use pingo::wire;
use pingo::wire::Reader;
use std::sync::Arc;
use zeroize::Zeroizing;

/// The list that a key of glaze keeps.
#[cfg(not(feature = "joined"))]
macro_rules! kept {
    ($list:expr) => {
        Some(Box::new($list.clone()))
    };
}
#[cfg(feature = "joined")]
macro_rules! kept {
    ($list:expr) => {
        $list.centred().cloned().map(Box::new)
    };
}

/// Forms a value in frames that were just overwritten, so that its padding takes nothing from earlier work.
#[cfg(not(lean))]
macro_rules! cleared {
    ($value:expr) => {{
        ct::wiping::<{ 1 << 15 }, _>(|| ());
        ct::wiping::<{ 1 << 15 }, _>(|| $crate::store::deeper(|| $value))
    }};
}

/// The translation to Lean reads the value alone.
#[cfg(lean)]
macro_rules! cleared {
    ($value:expr) => {
        $value
    };
}

#[cfg(feature = "joined")]
pub mod formed;

/// The first byte of a description in version 1. Versions 2, 3 and 4 have the next three values, which they take
/// from here. A build that changes the key check or the test on the length of a rest raises this constant until no
/// description, of this crate or of another, has taken any of the four values.
pub(crate) const VERSION: u8 = 1;
/// Bytes of one party's keys.
const KEYS: usize = IDENTITY + KEM;
/// Bytes of a polynomial modulo q.
pub(crate) const PACKED: usize = 736;
/// Bytes of a record before u_0 and t: did, sid, lst, the salt and rho.
const NAMES: usize = 288;
/// Where all sets serve and a party has more rests than this, the check takes sums over subsets.
const FEW: usize = 256;
/// The context of the signatures of a certificate.
pub(crate) const CONTEXT: &[u8] = b"glaze/certify";

pub(crate) fn identity_seed(seed: &[u8; 64]) -> Zeroizing<[u8; 32]> {
    secret(hash("glaze/enrol-identity", &[seed]))
}

pub(crate) fn kem_seed(seed: &[u8; 64]) -> Zeroizing<[u8; 64]> {
    secret(hash("glaze/enrol-kem", &[seed]))
}

/// The identity key and the encapsulation key of a party's lasting seed. A seed of zeros, as an erased one, gives none.
pub fn enrol(seed: &[u8; 64]) -> Vec<u8> {
    ct::wiped!(STACK, {
        if same(seed, &[0; 64]) {
            return Vec::new();
        }
        // A run forms the keys again, and a fault can make them differ from the listed ones, so these copies are wiped.
        let identity = Zeroizing::new(ext::identity(&identity_seed(seed)));
        let kem = Zeroizing::new(ext::kem_public(&kem_seed(seed)));
        let mut out = Vec::with_capacity(KEYS);
        out.extend_from_slice(&identity);
        out.extend_from_slice(&kem);
        out
    })
}

/// Whether a lasting seed gives these keys.
pub(crate) fn enrolled(seed: &[u8; 64], keys: &[u8]) -> bool {
    *keys == Zeroizing::new(enrol(seed))[..]
}

/// The part of a description before the keys.
fn head(class: &Class, level: u8) -> Vec<u8> {
    let mut out = vec![VERSION, level, class.list.rows().len() as u8];
    #[cfg(feature = "joined")]
    if class.list.joined().is_some() {
        out[0] = VERSION + 1;
    }
    out.extend_from_slice(class.list.rows());
    out.extend_from_slice(&(class.list.sets().len() as u32).to_le_bytes());
    for x in 0..class.list.sets().len() {
        out.extend_from_slice(&class.list.sets()[x].to_le_bytes());
    }
    out.extend_from_slice(&class.digest());
    out
}

/// The description of a group: the list of rows and sets, the level of the argument (192 or 228) and the keys of each
/// party. It must reach parties and verifiers over a channel that they trust.
pub fn describe(list: &glaze::list::List, level: u8, keys: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
    if !whole(keys) {
        return Err(Abort::Malformed);
    }
    let mut out = head(&Class::new(listed!(list)).ok_or(Abort::Refused)?, level);
    for j in 0..keys.len() {
        out.extend_from_slice(&keys[j]);
    }
    Setup::read(&out)?;
    Ok(out)
}

/// The same for rows of the joined form, in version 2, which has one level. Its digest cd names the plain or the
/// tossed form.
#[cfg(feature = "joined")]
pub fn describe_joined(list: &keys::List, keys: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
    if !whole(keys) {
        return Err(Abort::Malformed);
    }
    let class = Class::new(&List::Joined(list.clone())).ok_or(Abort::Refused)?;
    let out = [head(&class, 192), keys.concat()].concat();
    Setup::read(&out).map(|_| out)
}

/// Whether each entry has the length of a party's keys, since the bytes of a description do not part the entries.
fn whole(keys: &[Vec<u8>]) -> bool {
    let mut ok = true;
    for j in 0..keys.len() {
        ok &= keys[j].len() == KEYS;
    }
    ok
}

/// Sets in 4 bytes each.
fn words(b: &[u8]) -> Vec<u32> {
    let mut out = Vec::with_capacity(b.len() / 4);
    for x in 0..b.len() / 4 {
        out.push(u32::from_le_bytes([b[4 * x], b[4 * x + 1], b[4 * x + 2], b[4 * x + 3]]));
    }
    out
}

/// The class of a list of rows and sets.
fn class_of(rows: &[u8], sets: &[u32]) -> Option<Class> {
    let first = list::row(*rows.first()?)?;
    Class::new(&List::new(&first, rows, sets)?)
}

/// The class of the same rows and sets in the tossed form.
#[cfg(feature = "joined")]
fn tossed(class: &Class) -> Option<Class> {
    let list = class.list.joined()?;
    Class::new(&List::Joined(keys::List::formed(Form::TOSSED, list.rows(), list.sets())?))
}

/// What a description fixes.
pub(crate) struct Setup {
    pub class: Class,
    pub did: Digest,
    pub few: usize,
    proof: Params,
    keys: Vec<u8>,
}

impl Setup {
    /// (G0).
    pub fn read(description: &[u8]) -> Result<Setup, Abort> {
        let mut r = Reader::new(description);
        let start: [u8; 3] = r.array()?;
        let rows = r.take(start[2] as usize)?;
        let count = u32::from_le_bytes(r.array()?) as usize;
        let listed = r.take(count.checked_mul(4).ok_or(Abort::Malformed)?)?;
        let class = class_of(rows, &words(listed)).ok_or(Abort::Refused)?;
        #[cfg(feature = "joined")]
        if class.list.joined().is_some() && start[1] != 192 {
            return Err(Abort::Refused);
        }
        #[cfg(feature = "joined")]
        let class = tossed(&class).filter(|c| description.starts_with(&head(c, 192))).unwrap_or(class);
        let proof = match start[1] {
            192 => Params::level192(),
            228 => Params::level228(),
            _ => return Err(Abort::Refused),
        };
        r.take(64)?;
        let keys = r.take(KEYS * class.n())?.to_vec();
        r.done()?;
        let named = description[..description.len() - keys.len()] == head(&class, start[1])[..];
        let did = hash("glaze/key-description", &[description]).digest64();
        let s = Setup { class, did, few: FEW, proof, keys };
        if s.valid() && named { Ok(s) } else { Err(Abort::Refused) }
    }

    /// Whether all keys are valid and distinct.
    fn valid(&self) -> bool {
        let mut fine = true;
        for j in 0..self.class.n() {
            fine &= self.fine(j);
        }
        fine
    }

    /// Whether the keys of j are valid and differ from those before.
    fn fine(&self, j: usize) -> bool {
        let mut fine = ext::kem_valid(self.kem(j));
        for l in 0..j {
            fine &= self.apart(j, l);
        }
        fine
    }

    fn apart(&self, j: usize, l: usize) -> bool {
        self.kem(j) != self.kem(l) && self.identity(j) != self.identity(l)
    }

    /// Both keys of party j.
    pub fn both(&self, j: usize) -> &[u8] {
        &self.keys[KEYS * j..KEYS * (j + 1)]
    }

    fn identity(&self, j: usize) -> &[u8] {
        &self.both(j)[..IDENTITY]
    }

    pub fn kem(&self, j: usize) -> &[u8] {
        &self.both(j)[IDENTITY..]
    }

    /// The polynomials of a record, and of an opening off the grid: any parts of u_0 or U, then the image.
    pub fn opened(&self) -> usize {
        #[cfg(feature = "joined")]
        if self.class.list.grid() > 0 {
            return self.class.parts().1
                + self.class.polys() * (1 + usize::from(self.class.centre.is_some()));
        }
        self.class.parts().1 + if self.class.centre.is_some() { self.class.polys() } else { 0 }
    }

    /// Bytes of the secrets in the stored string of party i: pair keys, then seeds and the digest of its draws, or the
    /// entries of its sets.
    fn body(&self, i: usize) -> usize {
        let c = &self.class;
        let seeds = if c.list.sets().is_empty() { sets::choose(c.n() - 1, c.m() - 1) + 1 } else { 0 };
        #[cfg(feature = "joined")]
        if c.list.grid() > 0 {
            return 32 * (c.n() - 1 + seeds) + 3 * PACKED * c.polys() * c.own_sets(i).len();
        }
        32 * (c.n() - 1 + seeds) + 2 * PACKED * c.polys() * c.own_sets(i).len()
    }
}

/// Appends polynomials modulo q.
pub(crate) fn pack(x: &[Poly], out: &mut Vec<u8>) {
    for j in 0..x.len() {
        wire::pack(&x[j], 23, out);
    }
}

/// Reads public polynomials, and refuses a value of q or more.
pub(crate) fn unpack(b: &[u8]) -> Result<Vec<Poly>, Abort> {
    let values = wire::unpack(b, 23, 256 * (b.len() / PACKED))?;
    let (mut out, mut below) = (vec![[0u32; 256]; b.len() / PACKED], true);
    for c in 0..values.len() {
        below &= values[c] < ring::Q;
        out[c / 256][c % 256] = values[c];
    }
    if below { Ok(out) } else { Err(Abort::Malformed) }
}

/// Appends an integer vector modulo q.
pub(crate) fn pack_long(x: &[Int], out: &mut Vec<u8>) {
    for j in 0..x.len() {
        wire::pack(&Zeroizing::new(glaze::fips::reduce(&x[j]))[..], 23, out);
    }
}

/// Reads a secret vector that this party packed, as centred values.
pub(crate) fn unpack_long(b: &[u8]) -> Vec<Int> {
    let mut out = vec![[0i64; 256]; b.len() / PACKED];
    for c in 0..256 * out.len() {
        let value = ring::reduce_once(word(b, 23 * c / 8) >> (23 * c % 8) & ((1 << 23) - 1));
        out[c / 256][c % 256] = ring::centre(value) as i64;
    }
    out
}

/// Four bytes from a place on, or those that are left.
fn word(b: &[u8], at: usize) -> u32 {
    let mut w = 0u32;
    for x in 0..4.min(b.len() - at) {
        w |= (b[at + x] as u32) << (8 * x);
    }
    w
}

/// The same values in 64 bits.
fn widened(x: &[i32; 256]) -> Int {
    let mut out = [0; 256];
    for c in 0..256 {
        out[c] = x[c] as i64;
    }
    out
}

/// The values of a polynomial modulo q, as integers from 0.
fn plain(x: &Poly) -> Int {
    let mut out = [0; 256];
    for c in 0..256 {
        out[c] = x[c] as i64;
    }
    out
}

/// u_0 as centred values, on a recentred key.
fn centred(class: &Class, x: &[Poly]) -> Option<Vec<Int>> {
    class.centre?;
    let mut out = Vec::with_capacity(x.len());
    for j in 0..x.len() {
        out.push(widened(&ring::centred(&x[j])));
    }
    Some(out)
}

/// What party j signs to certify a key.
pub(crate) fn certifies(kid: &Digest, j: usize) -> Vec<u8> {
    let mut out = kid.to_vec();
    out.extend_from_slice(&number(j));
    out
}

/// The name kid of a record. A caller files the string of its run under kid and the party's number.
pub fn kid(record: &[u8]) -> Digest {
    hash("glaze/key-id", &[record]).digest64()
}

/// The tag at the end of a stored string.
pub(crate) fn tag(kid: &Digest, i: usize, body: &[u8]) -> Zeroizing<[u8; 32]> {
    secret(hash("glaze/key-store", &[kid, &number(i), body]))
}

/// The own key of party i, from all its pair keys.
fn own_key(kid: &Digest, i: usize, pairs: &[u8]) -> Zeroizing<[u8; 32]> {
    secret(hash("glaze/key-own", &[kid, &number(i), pairs]))
}

/// A certified key, as parties, coordinators and verifiers read it.
pub struct Record {
    s: Setup,
    kid: Digest,
    rho: [u8; 32],
    centre: Option<Vec<Int>>,
    t: Vec<Poly>,
}

/// The key of a record, if it names the description that the caller trusts, has the kid that the group uses, and all
/// parties have certified it.
pub fn verify(description: &[u8], kid: &Digest, record: &[u8], certificate: &[u8]) -> Result<Record, Abort> {
    certified(Setup::read(description)?, kid, record, certificate)
}

/// The name g of the public key in a record, which a host tests before it sends its signature.
pub fn name(description: &[u8], record: &[u8]) -> Result<Digest, Abort> {
    Ok(session::key_name(&read(Setup::read(description)?, record)?.public()))
}

/// (G8).
fn certified(s: Setup, kid: &Digest, record: &[u8], certificate: &[u8]) -> Result<Record, Abort> {
    let out = read(s, record)?;
    if out.kid != *kid {
        return Err(Abort::Refused);
    }
    if certificate.len() != SIGNATURE * out.s.class.n() {
        return Err(Abort::Malformed);
    }
    if signed(&out.s, &out.kid, certificate) { Ok(out) } else { Err(Abort::Refused) }
}

/// Whether the signature of each party verifies on kid and the party's number.
fn signed(s: &Setup, kid: &Digest, certificate: &[u8]) -> bool {
    for j in 0..s.class.n() {
        if !signed_by(s, kid, j, &certificate[SIGNATURE * j..SIGNATURE * (j + 1)]) {
            return false;
        }
    }
    true
}

fn signed_by(s: &Setup, kid: &Digest, j: usize, sig: &[u8]) -> bool {
    ext::verify(s.identity(j), CONTEXT, &certifies(kid, j), sig)
}

fn read(s: Setup, record: &[u8]) -> Result<Record, Abort> {
    if record.len() != NAMES + PACKED * s.opened() {
        return Err(Abort::Malformed);
    }
    let mut r = Reader::new(record);
    let did: Digest = r.array()?;
    r.take(192)?;
    let (rho, image) = (r.array()?, record.len() - PACKED * s.class.parts().1);
    let (centre, t) = (unpack(&record[NAMES..image])?, unpack(&record[image..])?);
    if s.did != did {
        return Err(Abort::Refused);
    }
    #[cfg(feature = "joined")]
    if s.class.list.grid() > 0 {
        let centre = Some(formed::centre(&s.class, &centre)?);
        return Ok(Record { s, kid: kid(record), rho, centre, t });
    }
    let centre = centred(&s.class, &centre);
    Ok(Record { s, kid: kid(record), rho, centre, t })
}

impl Record {
    /// The name of the record.
    pub fn kid(&self) -> &Digest {
        &self.kid
    }

    /// The rows and sets that the key may sign at.
    pub fn list(&self) -> &List {
        &self.s.class.list
    }

    /// The public key, with t0.
    pub fn public(&self) -> Public {
        let (mut t1, mut t0) = (Vec::new(), Vec::new());
        for j in 0..self.t.len() {
            let (high, low) = mldsa::round::power2rounds(&self.t[j]);
            t1.push(plain(&high));
            t0.push(widened(&low));
        }
        Public::from_parts(self.s.class.rows[0].format, self.rho, &t1, &t0)
    }

    /// The group at a listed row. A centred row takes the tables that were installed for this key and row.
    pub fn group(&self, row: u8, installed: Option<Installed>) -> Result<Arc<Group>, Abort> {
        if !self.list().rows().contains(&row) {
            return Err(Abort::Refused);
        }
        match dealer::group_listed(row, self.s.proof, self.public(), self.centre.clone(), installed) {
            Ok(group) => Ok(group),
            Err(_) => Err(Abort::Refused),
        }
    }
}

#[cfg(feature = "joined")]
impl Record {
    #[cfg(test)]
    pub(crate) fn centre(&self) -> Option<&Vec<Int>> {
        self.centre.as_ref()
    }

    /// The group of a key of version 2 or 4, at the listed row for which these tables were installed.
    pub fn joined_group(&self, installed: install::Installed) -> Result<Arc<keys::Group>, Abort> {
        if !self.list().joined().is_some_and(|l| l.rows().contains(&installed.name()[0])) {
            return Err(Abort::Refused);
        }
        let u0 = self.centre.as_ref().cloned();
        let group = keys::group(self.public(), u0, installed).map_err(|_| Abort::Refused)?;
        let formed = self.list().joined().is_some_and(|l| l.form() == group.row.form);
        if formed { Ok(Arc::new(group)) } else { Err(Abort::Refused) }
    }
}

/// What a party holds of a certified key.
pub struct Store {
    record: Record,
    i: usize,
    /// The stored string after the party's number: the record, the secrets and the tag.
    pub(crate) kept: Zeroizing<Vec<u8>>,
}

/// The last step, which any process may run, at any time: the store from the string that a run left on disk under
/// this kid and party, once certificate and tag hold. No failure changes anything. Test shows a damaged string.
pub fn load(
    description: &[u8],
    filed: (&Digest, usize),
    stored: &[u8],
    certificate: &[u8],
) -> Result<Store, Abort> {
    ct::wiped!(STACK, { loaded(Setup::read(description)?, filed, stored, certificate) })
}

pub(crate) fn loaded(
    s: Setup,
    filed: (&Digest, usize),
    stored: &[u8],
    certificate: &[u8],
) -> Result<Store, Abort> {
    let mut r = Reader::new(stored);
    let (i, record) = (r.number()?, r.take(NAMES + PACKED * s.opened())?);
    if i >= s.class.n() || i != filed.1 {
        return Err(Abort::Refused);
    }
    r.take(s.body(i) + 32)?;
    r.done()?;
    let mut kept = Zeroizing::new(space(stored.len() - 2)?);
    kept.extend_from_slice(&stored[2..]);
    let store = Store { record: certified(s, filed.0, record, certificate)?, i, kept };
    store.body()?;
    Ok(store)
}

impl Store {
    /// The key, as all read it.
    pub fn record(&self) -> &Record {
        &self.record
    }

    /// (G9): sid, the salt and the secrets, if the tag holds on the bytes that they are read from, and these are
    /// those of the certified record.
    fn body(&self) -> Result<([Digest; 2], &[u8]), Abort> {
        let (from, to) = (NAMES + PACKED * self.record.s.opened(), self.kept.len() - 32);
        let (record, body, end) = (&self.kept[..from], &self.kept[from..to], &self.kept[to..]);
        let mut r = Reader::new(record);
        r.take(64)?;
        let sid = r.array()?;
        r.take(64)?;
        let (salt, named) = (r.array()?, kid(record));
        if same(&tag(&named, self.i, body)[..], end) && named == self.record.kid {
            Ok(([sid, salt], body))
        } else {
            Err(Abort::Test)
        }
    }

    /// The keys for signing at these rows and sets, which the caller has approved. Where all sets serve, the call makes
    /// all draws again, once for the whole list. Refused changes nothing. Test shows a faulty store or build, and a sound
    /// one may serve again. Own is a failed key check, which ends the key if a second call confirms it.
    pub fn keys<W: Workers + ?Sized>(&self, asked: &[(u8, &[usize])], workers: &W) -> Result<Keys, Abort> {
        ct::wiped!(STACK, {
            #[cfg(feature = "joined")]
            if self.record.list().centred().is_none() {
                return Err(Abort::Refused);
            }
            let mut owned = space(asked.len())?;
            copy(asked, 0, asked.len(), &mut owned);
            self.derive(&owned, workers)
        })
    }

    fn derive<W: Workers + ?Sized>(&self, asked: &[Ask], workers: &W) -> Result<Keys, Abort> {
        let (class, (rows, masks)) = (&self.record.s.class, self.admit_all(asked)?);
        let (names, body) = self.body()?;
        let (pairs, body) = (&body[..32 * (class.n() - 1)], &body[32 * (class.n() - 1)..]);
        let out = space(asked.len())?;
        if class.list.sets().is_empty() {
            let made = self.redraw(&names, body, &masks, workers)?;
            self.each_key(asked, &rows, &masks, &Some(made), pairs, body, out)
        } else {
            self.each_key(asked, &rows, &masks, &None, pairs, body, out)
        }
    }

    /// The row and the set of each request.
    fn admit_all(&self, asked: &[Ask]) -> Result<(Vec<Row>, Vec<u32>), Abort> {
        let (mut rows, mut masks) = (space(asked.len())?, space(asked.len())?);
        for x in 0..asked.len() {
            rows.push(self.admit(asked[x].0, &asked[x].1)?);
            masks.push(list::mask(&asked[x].1));
        }
        Ok((rows, masks))
    }

    fn each_key(
        &self,
        asked: &[Ask],
        rows: &[Row],
        masks: &[u32],
        made: &Option<Direct>,
        pairs: &[u8],
        body: &[u8],
        mut out: Vec<Key>,
    ) -> Result<Keys, Abort> {
        let (own, group) = (self.record.s.class.own_sets(self.i), session::key_name(&self.record.public()));
        for x in 0..asked.len() {
            let held = self.held(made, &own, x, masks[x], body)?;
            out.push(self.key(&rows[x], &asked[x].1, held, pairs, &group)?);
        }
        Ok(Keys(out))
    }

    /// The share and the rest for request x, as drawn again or as stored.
    fn held(
        &self,
        made: &Option<Direct>,
        own: &[u32],
        x: usize,
        set: u32,
        body: &[u8],
    ) -> Result<Held, Abort> {
        match made {
            Some(made) => Ok(packed(made, x)),
            None => self.entry(own, set, body),
        }
    }

    /// (G10): the row of a request.
    fn admit(&self, number: u8, set: &[usize]) -> Result<Row, Abort> {
        let (class, row) =
            (&self.record.s.class, row_of!(self.record.s.class.list, number).ok_or(Abort::Refused)?);
        let mut rising = true;
        for x in 0..set.len() {
            rising &= set[x] < class.n() && (x == 0 || set[x - 1] < set[x]);
        }
        if !rising || !set.contains(&self.i) || !class.list.serves(&row, set) {
            return Err(Abort::Refused);
        }
        Ok(row)
    }

    /// (G11): all draws again, from the stored seeds.
    fn redraw<W: Workers + ?Sized>(
        &self,
        names: &[Digest; 2],
        body: &[u8],
        masks: &[u32],
        workers: &W,
    ) -> Result<Direct, Abort> {
        let (seeds, digest) = (&body[..body.len() - 32], &body[body.len() - 32..]);
        let source = Source::new(&self.record.s.class, &names[0], &names[1], self.i);
        let made = match rests::direct(&source, seeds, masks, workers) {
            Ok(made) => made,
            Err(Abort::Own) => return Err(Abort::Test),
            Err(other) => return Err(other),
        };
        if same(&drawn(&names[1], self.i, &made.totals.common)[..], digest) {
            Ok(made)
        } else {
            Err(Abort::Test)
        }
    }

    /// The stored share and rest of a listed set.
    fn entry(&self, own: &[u32], set: u32, body: &[u8]) -> Result<Held, Abort> {
        let half = PACKED * self.record.s.class.polys();
        let at = 2 * half * place(own, set).ok_or(Abort::Refused)?;
        let share = Zeroizing::new(body[at..at + half].to_vec());
        Ok((share, Zeroizing::new(unpack_long(&body[at + half..at + 2 * half]))))
    }

    /// The key for one row and set, if the rest passes the key check.
    fn key(&self, row: &Row, set: &[usize], held: Held, pairs: &[u8], group: &Digest) -> Result<Key, Abort> {
        let (class, i, (share, mut rest)) = (&self.record.s.class, self.i, held);
        let scale = class.scale();
        let rest = key::Rest { x: core::mem::take(&mut rest), scale };
        let tested = match key::test(row, &params::derive(row), rest) {
            Ok(tested) => tested,
            Err(_) => return Err(Abort::Own),
        };
        #[cfg(feature = "joined")]
        if crate::joined::thin(row, &tested.rest) {
            return Err(Abort::Own);
        }
        let mut keys = vec![[0u8; 32]; class.n()];
        for j in 0..class.n() - 1 {
            keys[j + usize::from(j >= i)].copy_from_slice(&pairs[32 * j..32 * j + 32]);
        }
        keys[i] = *own_key(&self.record.kid, i, pairs);
        let (share, set, list) = (unpack_long(&share), set.to_vec(), kept!(class.list));
        Ok(Key { id: i, share, scale, tested, pairs: keys, set, group: *group, list })
    }
}

#[cfg(feature = "joined")]
impl Store {
    /// The same for a key of version 2 or 4.
    pub fn joined_keys<W: Workers + ?Sized>(
        &self,
        asked: &[(u8, &[usize])],
        workers: &W,
    ) -> Result<JoinedKeys, Abort> {
        ct::wiped!(STACK, {
            let list = self.record.list().joined().ok_or(Abort::Refused)?.clone();
            let mut owned = space(asked.len())?;
            copy(asked, 0, asked.len(), &mut owned);
            if self.record.list().grid() > 0 {
                let entries = self.on_grid(&owned, workers)?;
                return Ok(JoinedKeys { group: session::key_name(&self.record.public()), list, entries });
            }
            let (mut made, mut entries) = (self.derive(&owned, workers)?, space(asked.len())?);
            for x in 0..asked.len() {
                cleared!(entries.push(Some(moved(&mut made.0[x], asked[x].0, list.form()))));
            }
            Ok(JoinedKeys { group: session::key_name(&self.record.public()), list, entries })
        })
    }
}

/// Moves the parts of a key into an entry of the joined form at this row. All its secrets lie behind pointers.
#[cfg(feature = "joined")]
fn moved(from: &mut Key, row: u8, form: Form) -> keys::Entry {
    let mut kappa = Box::new([0; 128]);
    for t in 0..128 {
        kappa[t] = from.tested.kappa[t] as i32;
    }
    let (share, rest) = (core::mem::take(&mut from.share), core::mem::take(&mut from.tested.rest.x));
    let (pairs, set) = (core::mem::take(&mut from.pairs), core::mem::take(&mut from.set));
    let (id, scale, digest) = (from.id, from.scale, Box::new([0; 64]));
    keys::Entry { id, row, form, set, share, rest, scale, kappa, pairs, digest }
}

/// The keys of one call on a key of version 2 or 4, in the order of the request.
#[cfg(feature = "joined")]
pub struct JoinedKeys {
    group: Digest,
    list: keys::List,
    entries: Vec<Option<keys::Entry>>,
}

#[cfg(feature = "joined")]
impl JoinedKeys {
    #[cfg(test)]
    pub(crate) fn entry(&mut self, x: usize) -> keys::Entry {
        self.entries[x].take().unwrap()
    }

    /// Gives a key, once. The joined form tests the range of the share and the pair keys, and runs its check again,
    /// which must give the same kappa. The rest has passed before, so a failure is Test.
    pub fn take(&mut self, x: usize) -> Result<keys::Key, Abort> {
        let entry = self.entries.get_mut(x).and_then(Option::take).ok_or(Abort::Refused)?;
        keys::checked(&self.group, &self.list, entry).map_err(|_| Abort::Test)
    }
}

/// A row and a set.
type Ask = (u8, Vec<usize>);

/// Copies a run of requests, by halves. A loop over borrowed sets does not translate to Lean.
fn copy(asked: &[(u8, &[usize])], from: usize, to: usize, out: &mut Vec<Ask>) {
    if to - from == 1 {
        out.push((asked[from].0, asked[from].1.to_vec()));
    } else if to > from {
        let half = from + (to - from) / 2;
        copy(asked, from, half, out);
        copy(asked, half, to, out);
    }
}

/// A packed share (its residue modulo q, or in versions 2 and 4 its centred residue modulo p'), and a rest.
type Held = (Zeroizing<Vec<u8>>, Zeroizing<Vec<Int>>);

/// The share and the rest at place x of what was drawn again.
fn packed(made: &Direct, x: usize) -> Held {
    let mut share = Zeroizing::new(Vec::with_capacity(PACKED * made.share(x).len()));
    pack_long(made.share(x), &mut share);
    (share, Zeroizing::new(made.rest(x).to_vec()))
}

/// The place of a set in a list.
fn place(sets: &[u32], set: u32) -> Option<usize> {
    for x in 0..sets.len() {
        if sets[x] == set {
            return Some(x);
        }
    }
    None
}

/// The keys of one call, in the order of the request.
pub struct Keys(pub(crate) Vec<Key>);

impl Keys {
    /// Moves a key out. An empty key stays at its place.
    pub fn take(&mut self, x: usize) -> Option<Key> {
        if x >= self.0.len() {
            return None;
        }
        let id = self.0[x].id;
        Some(core::mem::replace(&mut self.0[x], empty(id)))
    }
}

impl core::ops::Deref for Keys {
    type Target = [Key];

    fn deref(&self) -> &[Key] {
        &self.0
    }
}

/// A key that holds nothing and signs nowhere.
pub fn empty(id: usize) -> Key {
    let tested = cleared!(Box::new(key::Tested {
        rest: key::Rest { x: Vec::new(), scale: 1 },
        kappa: [0; 256],
        inverse: [0; 256],
        phi: [0; 256],
        variances: [(1, 1); 2],
        wide: (1, 1),
        row: 0,
        bound: (0, 0),
        l: 0,
    }));
    let (share, pairs, set) = (Vec::new(), Vec::new(), Vec::new());
    Key { id, share, scale: 1, tested, pairs, set, group: [0; 64], list: None }
}

/// Runs a step below a gap. The head of a wipe's frame is not zero: it holds saved registers and, in an incremental
/// build for AArch64, the address of the zeros.
#[cfg(not(lean))]
#[inline(always)]
fn deeper<T>(step: impl FnOnce() -> T) -> T {
    core::hint::black_box(&mut [0u8; 256]);
    ct::wiping::<256, _>(step)
}

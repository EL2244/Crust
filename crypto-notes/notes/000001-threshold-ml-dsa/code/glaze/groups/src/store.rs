//! What a party keeps of a key, and the key that it forms from this for one signer set.
use crate::class::Class;
use crate::copies::Seeds;
use crate::copies::Source;
use crate::rests::Table;
use crate::shamir;
use core::hint::black_box;
use glaze::centred::Passed;
use glaze::draw::Draw;
use glaze::fips::Public;
use glaze::key::Tested;
use glaze::ring::Int;
use glaze::session::key_name;
use glaze_joined::install;
use glaze_joined::keys;
use glaze_joined::keys::Entry;
use glaze_joined::keys::Group;
use glaze_joined::keys::Key;
use glaze_joined::wire;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// Why a call refuses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    /// The bytes, the row, the set or the file do not fit. The call read no secret, and the caller may go on.
    Form,
    /// The store or the build is faulty: a tag, a range, a test on zeros, a draw or the digest of the draws fails, or a
    /// second run gives another result. The party drops its pools and signs only once a sound copy loads on a sound build.
    Faulty,
    /// The key check fails on a rest that passed it before. The party stops, drops table, keys and pools, and keeps
    /// a mark. The specification says when this ends the key.
    Check,
}

/// What is public of a key: the list, the digests cd of its class and did of its committee, sid, the salt, rho and t.
#[derive(Clone)]
pub struct Record {
    class: Class,
    bytes: Vec<u8>,
    /// Whether a run of key generation made the key. Its name then takes another label than that of a deal.
    run: bool,
}

/// Bytes of a record between the list and t: cd, did, sid, the salt and rho.
const NAMES: usize = 64 + 64 + 64 + 64 + 32;

/// The list as bytes, the digest of its class, and did.
fn head(class: &Class, did: &[u8; 64]) -> Vec<u8> {
    let (rows, sets) = (class.list().rows(), class.list().sets());
    let mut out = vec![rows.len() as u8];
    out.extend_from_slice(rows);
    out.extend_from_slice(&(sets.len() as u32).to_le_bytes());
    for x in 0..sets.len() {
        out.extend_from_slice(&sets[x].to_le_bytes());
    }
    out.extend_from_slice(&class.digest());
    out.extend_from_slice(did);
    out
}

/// The numbers of four bytes each that fill b.
fn words(b: &[u8]) -> Vec<u32> {
    let mut out = Vec::new();
    for x in 0..b.len() / 4 {
        out.push(u32::from_le_bytes([b[4 * x], b[4 * x + 1], b[4 * x + 2], b[4 * x + 3]]));
    }
    out
}

/// Whether t1 and t0, which have as many rows, lie in the ranges of Power2Round.
fn rounded(public: &Public) -> bool {
    let mut fits = true;
    for x in 0..256 * public.t1.len() {
        let (high, low) = (public.t1[x / 256][x % 256], public.t0[x / 256][x % 256]);
        fits &= high < 1024;
        fits &= low > -4096;
        fits &= low <= 4096;
    }
    fits
}

impl Record {
    /// The record of a key from a run of key generation, if t has k rows in the ranges of Power2Round and passes the tests
    /// of a reader. Only that run and its load, with the certificate, may call this.
    pub fn of_run(
        class: &Class,
        did: &[u8; 64],
        sid: &[u8; 64],
        salt: &[u8; 64],
        public: &Public,
    ) -> Option<Record> {
        let k = class.polys() - class.l();
        if public.t1.len() != k || public.t0.len() != k {
            return None;
        }
        if !rounded(public) {
            return None;
        }
        let mut record = Record::new(class, did, sid, salt, public);
        record.run = true;
        if record.sound() { Some(record) } else { None }
    }

    /// The record of a dealt key, whose public part has k rows from Power2Round.
    pub(crate) fn new(
        class: &Class,
        did: &[u8; 64],
        sid: &[u8; 64],
        salt: &[u8; 64],
        public: &Public,
    ) -> Record {
        let (mut bytes, mut t) = (head(class, did), Vec::with_capacity(256 * public.t1.len()));
        bytes.extend_from_slice(sid);
        bytes.extend_from_slice(salt);
        bytes.extend_from_slice(&public.rho);
        for r in 0..public.t1.len() {
            for c in 0..256 {
                t.push((public.t1[r][c] << 13) + (4096 - public.t0[r][c]) as u32);
            }
        }
        wire::pack_bits(&t, 23, &mut bytes);
        Record { class: class.clone(), bytes, run: false }
    }

    /// The record of a deal, from bytes and a name kid that came over a trusted channel, for the description did that the application itself
    /// approved. It refuses another length or name, a list with no class, the digest
    /// of another class, a value of t outside [0, q) and a polynomial of t1 with under 128 different values. Neither name may come from the
    /// bytes.
    pub fn read(bytes: &[u8], did: &[u8; 64], kid: &[u8; 64]) -> Option<Record> {
        let at = 1 + *bytes.first()? as usize;
        let count = bytes.get(at..at + 4)?;
        let count = u32::from_le_bytes([count[0], count[1], count[2], count[3]]) as usize;
        let sets = words(bytes.get(at + 4..(at + 4).checked_add(count.checked_mul(4)?)?)?);
        let cd = at + 4 + 4 * count;
        let class = Class::named(&bytes[1..at], &sets, bytes.get(cd..cd + 64)?)?;
        let size = at + 4 + 4 * count + NAMES + 736 * (class.polys() - class.l());
        if bytes.len() != size || !bytes.starts_with(&head(&class, did)) {
            return None;
        }
        let record = Record { class, bytes: bytes.to_vec(), run: false };
        if record.kid() == *kid && record.sound() { Some(record) } else { None }
    }

    /// Whether t lies in [0, q) and each polynomial of t1 has 128 different values.
    fn sound(&self) -> bool {
        let (public, mut fits) = (self.public(), true);
        for x in 0..256 * public.t1.len() {
            let t = ((public.t1[x / 256][x % 256] as i64) << 13) + public.t0[x / 256][x % 256];
            fits &= (t as u64) < glaze::params::Q as u64;
        }
        for r in 0..public.t1.len() {
            let mut values = public.t1[r].to_vec();
            values.sort_unstable();
            values.dedup();
            fits &= values.len() >= 128;
        }
        fits
    }

    /// The class.
    pub fn class(&self) -> &Class {
        &self.class
    }

    /// The bytes.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// The place of t.
    fn end(&self) -> usize {
        self.bytes.len() - 736 * (self.class.polys() - self.class.l())
    }

    fn source(&self) -> Source {
        let (at, mut sid, mut salt) = (self.end() - 160, [0u8; 64], [0u8; 64]);
        sid.copy_from_slice(&self.bytes[at..at + 64]);
        salt.copy_from_slice(&self.bytes[at + 64..at + 128]);
        Source::new(&self.class, &sid, &salt)
    }

    /// The name kid of the record.
    pub fn kid(&self) -> [u8; 64] {
        let mut out = [0u8; 64];
        if self.run {
            Draw::new("glaze-groups/run-id", &[&self.bytes]).fill(&mut out);
        } else {
            Draw::new("glaze-groups/id", &[&self.bytes]).fill(&mut out);
        }
        out
    }

    /// The public part of the key.
    pub fn public(&self) -> Public {
        let (k, at, mut rho) = (self.class.polys() - self.class.l(), self.end(), [0u8; 32]);
        rho.copy_from_slice(&self.bytes[at - 32..at]);
        let t = wire::unpack_bits(&self.bytes[at..], 23, 256 * k).unwrap_or_default();
        let (mut t1, mut t0) = (vec![[0i64; 256]; k], vec![[0i64; 256]; k]);
        for x in 0..t.len() {
            let (high, low) = ((t[x] >> 13) as i64, 4096 - (t[x] & 8191) as i64);
            t1[x / 256][x % 256] = high;
            t0[x / 256][x % 256] = low;
        }
        Public::from_parts(self.class.rows()[0].core.format, rho, &t1, &t0)
    }

    /// The group of the joined form at a listed row, on the application's approval of the file. The test of the file
    /// runs unless kept is a pass for these bytes and this row. It gives the pass to keep.
    pub fn group(&self, row: u8, file: &[u8], kept: Option<Passed>) -> Result<(Group, Passed), Refused> {
        let public = self.public();
        let tables =
            install::install(&public, self.class.list(), row, file, kept).map_err(|_| Refused::Form)?;
        let passed = tables.passed();
        Ok((keys::group(public, None, tables).map_err(|_| Refused::Form)?, passed))
    }
}

/// The secrets of a party. They are wiped when they are dropped.
pub struct Body {
    /// The pair keys by party. The own place is not read: each key takes the derived own key there.
    pub pairs: Vec<[u8; 32]>,
    /// The seeds.
    pub seeds: Seeds,
    /// The share of the first part of the key, as residues.
    pub share: Vec<[u32; 256]>,
    /// The digest of Table::drawn, from the build that ran the check.
    pub drawn: Box<[u8; 64]>,
}

impl Drop for Body {
    fn drop(&mut self) {
        self.pairs.zeroize();
        self.share.zeroize();
        self.drawn.zeroize();
    }
}

/// A party's store: its number, the record and the body.
pub struct Store {
    i: usize,
    record: Record,
    source: Source,
    body: Body,
    tag: Box<Zeroizing<[u8; 32]>>,
}

fn tag(kid: &[u8; 64], i: usize, body: &[u8]) -> Zeroizing<[u8; 32]> {
    Zeroizing::new(Draw::new("glaze-groups/store", &[kid, &(i as u16).to_le_bytes(), body]).key())
}

/// Writes the own key, a hash of kid, the party and its N - 1 pair keys, at the own place.
fn own(kid: &[u8; 64], i: usize, pairs: &mut [[u8; 32]]) {
    ct::wiped!(1 << 12, {
        let mut all = Zeroizing::new(Vec::with_capacity(32 * pairs.len()));
        for j in 0..pairs.len() {
            if j != i {
                all.extend_from_slice(&pairs[j]);
            }
        }
        Draw::new("glaze-groups/own", &[kid, &(i as u16).to_le_bytes(), &all]).fill(&mut pairs[i]);
    })
}

/// The first 14 bytes of kid and the party, which tell the store of another key or party from a faulty one.
fn label(record: &Record, i: usize) -> [u8; 16] {
    let mut out = [0u8; 16];
    out[..14].copy_from_slice(&record.kid()[..14]);
    out[14..].copy_from_slice(&(i as u16).to_le_bytes());
    out
}

fn same(a: &[u8], b: &[u8]) -> bool {
    let mut differ = 0u8;
    for x in 0..a.len() {
        differ |= a[x] ^ b[x];
    }
    ct::open(black_box(differ) == 0)
}

/// Whether each value of a share lies below p'. The verdict is opened.
fn in_range(share: &[[u32; 256]]) -> bool {
    let mut over = 0u32;
    for x in 0..256 * share.len() {
        let value = share[x / 256][x % 256];
        over |= value >> 20 | value.wrapping_add(3) >> 20;
    }
    ct::open(over == 0)
}

/// Whether no polynomial of the share is zero and no seed is zero. In a run the party that deals a shared seed may choose
/// any value, so there only the own seed is read. The verdicts are opened.
fn filled(body: &Body, run: bool) -> bool {
    let mut zero = false;
    for j in 0..body.share.len() {
        let mut any = 0;
        for c in 0..256 {
            any |= body.share[j][c];
        }
        zero |= any == 0;
    }
    let mut zero = ct::open(zero) | keys::blank(&body.seeds.own[..]);
    for j in 0..if run { 0 } else { body.seeds.shared.len() } {
        zero |= keys::blank(&body.seeds.shared[j]);
    }
    !zero
}

impl Store {
    /// From a deal or a run of key generation, in which all rests of the party have passed the check. It refuses
    /// other lengths, a value of p' or more or a zero polynomial in the share, an own seed of zeros and, for a deal, a
    /// shared seed of zeros.
    pub fn new(i: usize, record: Record, body: Body) -> Option<Store> {
        let class = &record.class;
        let mut fits = i < class.n() && body.pairs.len() == class.n();
        fits &= body.seeds.shared.len() == class.seeds() && body.share.len() == class.l();
        if !fits || !in_range(&body.share) || !filled(&body, record.run) {
            return None;
        }
        let mut out =
            Store { i, source: record.source(), record, body, tag: Box::new(Zeroizing::new([0; 32])) };
        out.seal();
        Some(out)
    }

    /// The record.
    pub fn record(&self) -> &Record {
        &self.record
    }

    /// The name g of the public key, which names each approval.
    pub fn group(&self) -> [u8; 64] {
        key_name(&self.record.public())
    }

    /// The secret bytes to keep: the body, a tag that finds faults only, and the names of record and party.
    pub fn write(&self) -> Zeroizing<Vec<u8>> {
        let mut out = self.bytes();
        out.extend_from_slice(&self.tag[..]);
        out.extend_from_slice(&label(&self.record, self.i));
        out
    }

    fn seal(&mut self) {
        ct::wiped!(1 << 13, {
            let made = tag(&self.record.kid(), self.i, &self.bytes());
            self.tag.copy_from_slice(&made[..]);
        })
    }

    /// Whether the body in memory still has its range, which the tag does not read whole, and the tag that it had when
    /// the store was made or read.
    fn sound(&self) -> bool {
        in_range(&self.body.share) && same(&tag(&self.record.kid(), self.i, &self.bytes())[..], &self.tag[..])
    }

    /// The share under the weight of the party in this set, times the scale.
    fn scaled(&self, set: &[usize]) -> Vec<Int> {
        let class = &self.record.class;
        let factor = wire::prime::mul(shamir::weight(set, self.i, 0), class.scale() as u32);
        let out = shamir::scaled(&self.body.share, factor, class.polys());
        #[cfg(test)]
        let out = tests::formed(out);
        out
    }

    fn bytes(&self) -> Zeroizing<Vec<u8>> {
        ct::wiped!(1 << 13, {
            let (b, size) = (&self.body, Store::size(&self.record.class));
            let mut out = Zeroizing::new(Vec::with_capacity(size));
            for j in 0..b.pairs.len() {
                if j != self.i {
                    out.extend_from_slice(&b.pairs[j]);
                }
            }
            out.extend_from_slice(&b.seeds.own[..]);
            for j in 0..b.seeds.shared.len() {
                out.extend_from_slice(&b.seeds.shared[j]);
            }
            for j in 0..b.share.len() {
                wire::pack_bits(&b.share[j], 20, &mut out);
            }
            out.extend_from_slice(&b.drawn[..]);
            out
        })
    }

    /// The length of these bytes.
    pub fn size(class: &Class) -> usize {
        32 * (class.n() + class.seeds()) + 640 * class.l() + 64 + 32 + 16
    }

    /// The store of party i from these bytes, under its record.
    pub fn read(record: &Record, i: usize, bytes: &[u8]) -> Result<Store, Refused> {
        ct::wiped!(1 << 13, { Store::open(record, i, bytes) })
    }

    fn open(record: &Record, i: usize, bytes: &[u8]) -> Result<Store, Refused> {
        let class = &record.class;
        if i >= class.n() || bytes.len() != Store::size(class) || !bytes.ends_with(&label(record, i)) {
            return Err(Refused::Form);
        }
        let (bytes, n) = (&bytes[..bytes.len() - 16], class.n());
        let end = bytes.len() - 32;
        if !same(&tag(&record.kid(), i, &bytes[..end])[..], &bytes[end..]) {
            return Err(Refused::Faulty);
        }
        let seeds = Seeds { own: Box::new([0; 32]), shared: vec![[0; 32]; class.seeds()] };
        let (pairs, share) = (vec![[0; 32]; n], vec![[0; 256]; class.l()]);
        let mut b = Body { pairs, seeds, share, drawn: Box::new([0; 64]) };
        for j in 0..n - 1 {
            b.pairs[j + (j >= i) as usize].copy_from_slice(&bytes[32 * j..32 * (j + 1)]);
        }
        b.seeds.own.copy_from_slice(&bytes[32 * (n - 1)..32 * n]);
        for j in 0..class.seeds() {
            b.seeds.shared[j].copy_from_slice(&bytes[32 * (n + j)..32 * (n + 1 + j)]);
        }
        let from = 32 * (n + class.seeds());
        for x in 0..256 * class.l() {
            let at = from + 5 * x / 2;
            let word = bytes[at] as u32 | (bytes[at + 1] as u32) << 8 | (bytes[at + 2] as u32) << 16;
            let value = word >> (4 * (x % 2)) & 0xf_ffff;
            b.share[x / 256][x % 256] = value;
        }
        b.drawn.copy_from_slice(&bytes[end - 64..end]);
        let out = Store::new(i, record.clone(), b).ok_or(Refused::Faulty)?;
        if same(&out.tag[..], &bytes[end..]) { Ok(out) } else { Err(Refused::Faulty) }
    }

    /// The table of the store, once it gives the digest of the build that ran the check. One table serves many sets.
    pub fn drawn(&self) -> Result<Drawn<'_>, Refused> {
        ct::wiped!(1 << 15, {
            let mut made = Zeroizing::new([0u8; 64]);
            let table = Table::new(&self.source, self.i, &self.body.seeds).map_err(|_| Refused::Faulty)?;
            if table.drawn(&mut made).is_err() || !same(&made[..], &self.body.drawn[..]) {
                return Err(Refused::Faulty);
            }
            Ok(Drawn { store: self, table })
        })
    }

    /// For tests: the secrets.
    #[cfg(feature = "lab")]
    pub fn body(&mut self) -> &mut Body {
        &mut self.body
    }

    /// For tests: a true tag on changed secrets.
    #[cfg(feature = "lab")]
    pub fn retag(&mut self) {
        self.seal();
    }
}

/// The table of a store, after its test.
pub struct Drawn<'a> {
    store: &'a Store,
    table: Table<'a>,
}

/// Whether the set rises, lies below N and holds party i.
fn rises(class: &Class, set: &[usize], i: usize) -> bool {
    let mut fits = set.contains(&i);
    for x in 0..set.len() {
        fits &= set[x] < class.n() && (x == 0 || set[x - 1] < set[x]);
    }
    fits
}

/// Writes kappa_0..kappa_127.
fn halve(kappa: &[i64; 256], out: &mut [i32; 128]) {
    for t in 0..128 {
        out[t] = kappa[t] as i32;
    }
}

/// Whether two lists of polynomials are equal. The verdict is opened.
fn equal(a: &[Int], b: &[Int]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut other = 0i64;
    for x in 0..256 * a.len() {
        other |= a[x / 256][x % 256] ^ b[x / 256][x % 256];
    }
    ct::open(black_box(other) == 0)
}

/// Whether two runs of the check agree in all but the rest. The verdict is opened.
fn alike(a: &Tested, b: &Tested) -> bool {
    let v = [a.variances[0], a.variances[1], a.wide, a.bound];
    let w = [b.variances[0], b.variances[1], b.wide, b.bound];
    let mut other = (a.l != b.l) as i128 | (a.row != b.row) as i128;
    for p in 0..4 {
        other |= ((v[p].0 ^ w[p].0) | (v[p].1 ^ w[p].1)) as i128;
    }
    for x in 0..256 {
        other |= (a.kappa[x] ^ b.kappa[x]) as i128 | (a.inverse[x] ^ b.inverse[x]) | (a.phi[x] ^ b.phi[x]);
    }
    ct::open(black_box(other) == 0)
}

impl Drawn<'_> {
    /// The key for a listed row and a set of its size that holds the party, rising, on the application's approval.
    pub fn key(&self, row: u8, set: &[usize]) -> Result<Key, Refused> {
        ct::wiped!(1 << 18, { self.form(row, set) })
    }

    fn form(&self, number: u8, set: &[usize]) -> Result<Key, Refused> {
        let (s, class) = (self.store, &self.store.record.class);
        let row = class.list().row(number).ok_or(Refused::Form)?;
        if !rises(class, set, s.i) || !class.list().serves(&row, set) {
            return Err(Refused::Form);
        }
        if !s.sound() {
            return Err(Refused::Faulty);
        }
        let rest = self.table.rest(glaze::list::mask(set)).map_err(|_| Refused::Faulty)?;
        let copy = glaze::key::Rest { x: rest.x.clone(), scale: rest.scale };
        // The check runs here and again in checked, so that a passing fault in one of the runs shows as a difference.
        let tested = keys::tested(&row, copy).map_err(|_| Refused::Check)?;
        #[cfg(test)]
        let tested = tests::shaped(tested);
        let mut e = Entry {
            id: s.i,
            row: number,
            form: row.form,
            set: set.to_vec(),
            share: s.scaled(set),
            rest: rest.x.clone(),
            scale: class.scale(),
            kappa: Box::new([0; 128]),
            pairs: s.body.pairs.clone(),
            digest: Box::new([0; 64]),
        };
        #[cfg(test)]
        tests::named(&mut e.set);
        own(&s.record.kid(), s.i, &mut e.pairs);
        halve(&tested.kappa, &mut e.kappa);
        let key = keys::checked(&s.group(), class.list(), e).map_err(|_| Refused::Faulty)?;
        // checked tests only the range of the share, so it is formed again, for the set that the key names.
        let again = Zeroizing::new(black_box(s).scaled(black_box(&key.set)));
        if alike(&key.tested, &tested) && equal(&key.share, &again) { Ok(key) } else { Err(Refused::Faulty) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::deal::Deal;
    use crate::rests;
    use std::cell::Cell;

    thread_local! {
        /// A passing fault: the value, its place, and the count of formings that pass before it.
        static SLIP: Cell<Option<(u8, usize, usize)>> = const { Cell::new(None) };
    }

    /// A place with this number added is struck in a high bit, and else in the lowest.
    const HIGH: usize = 1 << 12;

    /// The place of a fault in this forming of the value.
    fn slips(value: u8) -> Option<usize> {
        let (planned, place, later) = SLIP.get().filter(|s| s.0 == value)?;
        SLIP.set(later.checked_sub(1).map(|later| (planned, place, later)));
        (later == 0).then_some(place)
    }

    pub fn shaped(mut x: Box<Tested>) -> Box<Tested> {
        slips(0).into_iter().for_each(|at| x.kappa[at % HIGH] ^= 1 << (40 * (at / HIGH)));
        slips(1).into_iter().for_each(|at| x.inverse[at % HIGH] ^= 1 << (100 * (at / HIGH)));
        slips(2).into_iter().for_each(|at| x.phi[at % HIGH] ^= 1 << (100 * (at / HIGH)));
        if let Some(at) = slips(4) {
            let [first, second] = &mut x.variances;
            let pair = [first, second, &mut x.wide, &mut x.bound].into_iter().nth(at / 2).unwrap();
            *[&mut pair.0, &mut pair.1][at % 2] ^= 1;
        }
        slips(5).into_iter().for_each(|_| x.l ^= 1);
        slips(6).into_iter().for_each(|_| x.row ^= 1);
        x
    }

    pub fn named(set: &mut [usize]) {
        slips(7).into_iter().for_each(|at| set[at] ^= 1);
    }

    /// A fault in a value, or at the place past the end in the length.
    pub fn formed(mut x: Vec<Int>) -> Vec<Int> {
        match slips(3) {
            Some(at) if at % HIGH < 256 * x.len() => x[at % HIGH / 256][at % 256] ^= 1 << (10 * (at / HIGH)),
            Some(_) => x.truncate(x.len() - 1),
            None => {}
        }
        x
    }

    #[test]
    fn a_passing_fault_gives_no_key() {
        let class = Class::of(&keys::List::new(&[148], &[127, 191]).unwrap()).unwrap();
        let deal = Deal::new(&class, &[5; 64], &[6; 64]).unwrap();
        let jobs = (0..10).flat_map(|i| rests::jobs(&class, i, 1).into_iter().map(move |job| (i, job)));
        let passes: Vec<_> = jobs.map(|(i, job)| deal.table(i).unwrap().check(job).unwrap()).collect();
        let stores = deal.finish(&passes).unwrap();
        let drawn = stores[2].drawn().unwrap();
        let key = |slip| {
            SLIP.set(slip);
            let made = drawn.key(148, &[0, 1, 2, 3, 4, 5, 6]).err();
            assert!(SLIP.get().is_none(), "{slip:?}");
            made
        };
        assert_eq!(key(None), None);
        let shapes = [0, 1, 2].map(|v| [0, 127, 129, 255, HIGH + 200].map(|at| (v, at, 0)));
        let shares = [0, 1].map(|later| [0, 1791, 3839, 3840, HIGH + 3000].map(|at| (3, at, later)));
        // The numbers of the row, and the other listed set in place of the one that was asked.
        let numbers = (0..8).map(|at| (4, at, 0)).chain([(5, 0, 0), (6, 0, 0), (7, 6, 0)]);
        for slip in shapes.concat().into_iter().chain(shares.concat()).chain(numbers) {
            assert_eq!(key(Some(slip)), Some(Refused::Faulty), "{slip:?}");
            assert_eq!(key(None), None);
        }
    }
}

//! What is public of a key: the row, cd, did, sid, the salt, rho and t.
use crate::Abort;
use crate::Digest;
use crate::group::Group;
use crate::groups::class::Class;
use crate::groups::copies::Source;
use crate::groups::describe::Description;
use crate::groups::draw::hx;
use crate::pack::digest_at;
use crate::wipe::same;
use mldsa::Poly;
use mldsa::Q;
use mldsa::SignedPoly;
use mldsa::encode;

/// The places of sid, of the salt, of rho and of t.
const SID: usize = 6 + 64 + 64;
const SALT: usize = SID + 64;
const RHO: usize = SALT + 64;
const IMAGE: usize = RHO + 32;

/// A record of its length under a class.
pub(crate) struct Record {
    pub class: Class,
    pub bytes: Vec<u8>,
    /// Whether a run of the five rounds made the key. Its name then takes another label than that of a deal.
    run: bool,
}

/// The list of one row and no sets, cd and did.
fn head(d: &Description) -> Vec<u8> {
    let mut out = vec![1, d.class.row.number, 0, 0, 0, 0];
    out.extend_from_slice(&d.class.digest());
    out.extend_from_slice(&d.did);
    out
}
/// 2^13 t1 + 4096 - t0.
fn lifted(t: &Poly) -> Poly {
    let ((high, low), mut out) = (mldsa::round::power2rounds(t), [0; 256]);
    for c in 0..256 {
        out[c] = (high[c] << 13) + (4096 - low[c]) as u32;
    }
    out
}
/// Whether each value of t lies from 0 on and below q, and t1 takes 128 different values or more.
fn sound_row(x: &Poly) -> bool {
    let (mut seen, mut count, mut fits) = ([false; 1024], 0, true);
    for c in 0..256 {
        let high = (x[c] >> 13) as usize;
        let t = ((high as i64) << 13) + 4096 - i64::from(x[c] & 8191);
        fits &= 0 <= t && t < i64::from(Q);
        count += usize::from(!seen[high]);
        seen[high] = true;
    }
    fits && count >= 128
}

impl Record {
    /// Bytes of a record.
    pub(crate) fn len(class: &Class) -> usize {
        IMAGE + 736 * class.row.k2()
    }
    /// The record of a key with the public image t mod q, of the kind that the description serves, if it passes the
    /// tests of a reader.
    pub(crate) fn new(
        d: &Description,
        sid: &Digest,
        salt: &Digest,
        rho: &[u8; 32],
        t: &[Poly],
    ) -> Result<Record, Abort> {
        let mut bytes = head(d);
        bytes.extend_from_slice(sid);
        bytes.extend_from_slice(salt);
        bytes.extend_from_slice(rho);
        bytes.resize(Record::len(&d.class), 0);
        for r in 0..t.len() {
            encode::pack(&lifted(&t[r]), 23, &mut bytes, IMAGE + 736 * r);
        }
        Record::read(d, &bytes)
    }
    /// The tests of a reader, but for the name: the length, the row, the own cd and did, and the values of t.
    pub(crate) fn read(d: &Description, bytes: &[u8]) -> Result<Record, Abort> {
        if bytes.len() != Record::len(&d.class) {
            return Err(Abort::Malformed);
        }
        if !same(&bytes[..SID], &head(d)) {
            return Err(Abort::Refused);
        }
        let record = Record { class: d.class.clone(), bytes: bytes.to_vec(), run: !d.dealt };
        if record.sound() { Ok(record) } else { Err(Abort::Malformed) }
    }
    fn values(&self, r: usize) -> Poly {
        encode::unpack(&self.bytes, IMAGE + 736 * r, 23)
    }
    fn sound(&self) -> bool {
        let mut fits = true;
        for r in 0..self.class.row.k2() {
            fits &= sound_row(&self.values(r));
        }
        fits
    }
    /// The name: kid of a deal, or the inner name of a run.
    pub(crate) fn name(&self) -> Digest {
        if self.run { hx(b"run-id").part(&self.bytes).public() } else { hx(b"id").part(&self.bytes).public() }
    }
    pub(crate) fn source(&self) -> Source {
        Source::new(&self.class, &digest_at(&self.bytes, SID), &digest_at(&self.bytes, SALT))
    }
    /// t1 and t0 of row r.
    fn split(&self, r: usize) -> (Poly, SignedPoly) {
        let (mut high, mut low) = (self.values(r), [0; 256]);
        for c in 0..256 {
            low[c] = 4096 - (high[c] & 8191) as i32;
            high[c] >>= 13;
        }
        (high, low)
    }
    /// The group of the key under its name gid.
    pub(crate) fn group(&self, gid: &Digest) -> Result<Box<Group>, Abort> {
        let (row, mut high, mut low, mut rho) = (&self.class.row, Vec::new(), Vec::new(), [0; 32]);
        for r in 0..row.k2() {
            let both = self.split(r);
            high.push(both.0);
            low.push(both.1);
        }
        rho.copy_from_slice(&self.bytes[RHO..IMAGE]);
        let mut pk = vec![0; row.set.pk_len()];
        encode::pk_encode(row.set, &rho, &high, &mut pk);
        Group::new(row, &digest_at(&self.bytes, SID - 64), gid, &pk, low, Vec::new())
    }
}

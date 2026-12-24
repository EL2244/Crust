//! The group that recovery data fix: the public key and the tables that follow from its row.
use crate::Abort;
use crate::Digest;
use crate::Parties;
use crate::Party;
use crate::accept;
use crate::arith::add_mod;
use crate::arith::zeros;
use crate::describe::Description;
use crate::describe::identity_verify;
use crate::fips::Matrix;
use crate::fips::Poly;
use crate::fips::expand_a;
use crate::fips::power2round;
use crate::frame::hk;
use crate::pack::Reader;
use crate::pack::join;
use crate::pack::put;
use crate::params::Form;
use crate::params::Row;
use crate::params::SIGNATURE;
use crate::piece::piece_shape;
use crate::sets;
use crate::steer;
use crate::wipe::same;
use gauss::Shape;

/// A public key with all that follows from the recovery data.
pub struct Group {
    pub(crate) row: Row,
    pub(crate) pid: Digest,
    pub(crate) gid: Digest,
    pub(crate) sid: Digest,
    /// The identifiers that each party listed in round 3.
    pub(crate) ids: Vec<Vec<u8>>,
    pub(crate) a: Matrix,
    /// The image of each piece, in the order of the sets.
    pub(crate) images: Vec<Vec<Poly>>,
    pub(crate) pk: Vec<u8>,
    /// The parameter set, and the public key as mldsa holds it, which only the assembly of signatures reads.
    pub(crate) set: mldsa::Set,
    pub(crate) public: Option<mldsa::PublicKey>,
    pub(crate) tr: Digest,
    pub(crate) steer: steer::Table,
    pub(crate) piece: Shape,
    /// The nonce's shape and the thresholds of the rejection test, at each place.
    pub(crate) nonce: Vec<Shape>,
    pub(crate) trials: Vec<[u64; 64]>,
    /// The shape of the blur in the open form, and none in the others.
    pub(crate) blur: Vec<Shape>,
    /// The shapes of a free part and of a column, where the row has columns.
    pub(crate) wide: Vec<Shape>,
}

/// The name of a key.
pub(crate) fn key_name(pid: &Digest, view: &Digest, public: &[u8]) -> Digest {
    hk(b"group").part(pid).part(view).part(&hk(b"public").part(public).public::<64>()).public()
}
/// The message that party i's identity key signs to certify its box.
pub(crate) fn certified(gid: &Digest, i: Party, boxed: &[u8]) -> Digest {
    hk(b"certify").part(gid).word(i).part(boxed).public()
}

/// The public data of a key, as they decode.
struct Published {
    rho: [u8; 32],
    sid: Digest,
    ids: Vec<Vec<u8>>,
    images: Vec<Vec<Poly>>,
}
fn read_ids(r: &mut Reader, b: &[u8], row: &Row, n: u16) -> Result<Vec<Vec<u8>>, Abort> {
    let (mut ids, mut ok) = (Vec::new(), true);
    for j in 1..n + 1 {
        if ok {
            match r.take(b, row.ids_len(j)) {
                Ok(x) => ids.push(x),
                Err(_) => ok = false,
            }
        }
    }
    if ok { Ok(ids) } else { Err(Abort::Malformed) }
}
fn read_images(r: &mut Reader, b: &[u8], count: usize, k: usize) -> Result<Vec<Vec<Poly>>, Abort> {
    let (mut images, mut ok) = (Vec::new(), true);
    for _ in 0..count {
        if ok {
            match r.mod_q(b, k) {
                Ok(t) => images.push(t),
                Err(_) => ok = false,
            }
        }
    }
    if ok { Ok(images) } else { Err(Abort::Malformed) }
}
fn read_published(row: &Row, b: &[u8]) -> Result<Published, Abort> {
    let mut r = Reader::new(Abort::Malformed);
    let rho = r.array(b)?;
    let sid = r.array(b)?;
    let ids = read_ids(&mut r, b, row, row.n)?;
    let images = read_images(&mut r, b, sets::pieces(row.t, row.n).len(), row.level.k)?;
    r.done(b)?;
    Ok(Published { rho, sid, ids, images })
}
/// The key t, the sum of the images mod q.
fn sum_images(images: &[Vec<Poly>], k: usize) -> Vec<Poly> {
    let mut key = zeros(k);
    for m in 0..images.len() {
        add_mod(1, &images[m], &mut key);
    }
    key
}
fn split_poly(p: &Poly) -> (Poly, Poly) {
    let (mut high, mut low) = ([0; 256], [0; 256]);
    for i in 0..256 {
        let (a, b) = power2round(p[i]);
        high[i] = a;
        low[i] = b;
    }
    (high, low)
}
/// The high part t1 and the low part t0 of the key.
fn split(key: &[Poly]) -> (Vec<Poly>, Vec<Poly>) {
    let (mut t1, mut t0) = (Vec::new(), Vec::new());
    for l in 0..key.len() {
        let (high, low) = split_poly(&key[l]);
        t1.push(high);
        t0.push(low);
    }
    (t1, t0)
}
fn nonce_shape(row: &Row, at: usize) -> Shape {
    let v = row.places[at].v;
    Shape::new((32 * v, 1), (v, 1), row.level.l, row.level.k)
}
/// The nonce's shape and the thresholds of the rejection test, at each of count places.
fn place_tables(row: &Row, count: usize) -> (Vec<Shape>, Vec<[u64; 64]>) {
    let (mut nonce, mut trials) = (Vec::new(), Vec::new());
    for m in 0..count {
        nonce.push(nonce_shape(row, m));
        trials.push(accept::trials(row.z(m)));
    }
    (nonce, trials)
}
/// The shape of the blur in the open form. ClearSigner::recover makes the same shape for the clear form.
fn blur_shapes(row: &Row) -> Vec<Shape> {
    let mut out = Vec::new();
    if row.form() == Form::Open {
        out.push(Shape::new(((1 << 32) - 16, 1), (1 << 28, 1), row.level.l, row.level.k));
    }
    out
}
/// The shapes of a free part and of a column, where the row has columns.
fn wide_shapes(row: &Row) -> Vec<Shape> {
    let mut out = Vec::new();
    if !row.bases.is_empty() {
        out.push(Shape::new((row.wide[0], 1), (row.wide[1], 1), row.level.l, row.level.k));
        out.push(Shape::new((row.wide[2], 1), (row.wide[3], 1), row.level.l, row.level.k));
    }
    out
}
fn set_of(k: usize) -> mldsa::Set {
    if k == 6 { mldsa::Set::MlDsa65 } else { mldsa::Set::MlDsa87 }
}

impl Group {
    /// The group of a description, the last view and the public data.
    pub(crate) fn new(d: &Description, view: &Digest, public: &[u8]) -> Result<Self, Abort> {
        let row = &d.row;
        let x = read_published(row, public)?;
        let (t1, t0) = split(&sum_images(&x.images, row.level.k));
        let mut pk = x.rho.to_vec();
        put(&mut pk, &t1, 10);
        let a = expand_a(&row.level, &x.rho);
        let (nonce, trials) = place_tables(row, row.places.len());
        let (set, tr) = (set_of(row.level.k), crate::frame::key_hash(&pk));
        Ok(Self {
            set,
            public: mldsa::PublicKey::with_matrix(set, &pk, &a, &tr),
            piece: piece_shape(row),
            blur: blur_shapes(row),
            wide: wide_shapes(row),
            steer: steer::table(&a, &t0),
            tr,
            gid: key_name(&d.pid, view, public),
            pid: d.pid,
            row: row.clone(),
            sid: x.sid,
            ids: x.ids,
            a,
            images: x.images,
            pk,
            nonce,
            trials,
        })
    }
    /// The public key, in the encoding of FIPS 204.
    pub fn public_key(&self) -> &[u8] {
        &self.pk
    }
    /// The name of the key.
    pub fn gid(&self) -> &Digest {
        &self.gid
    }
    /// The name of the group description, which a relying party compares with the description that it trusts.
    pub fn description_id(&self) -> &Digest {
        &self.pid
    }
    /// The parameters.
    pub fn row(&self) -> &Row {
        &self.row
    }
    /// The image of piece c.
    pub(crate) fn image(&self, c: Parties) -> &[Poly] {
        &self.images[sets::index(&sets::pieces(self.row.t, self.row.n), c)]
    }
    /// The identifier that party min(i, j) listed for the key of i and j.
    pub(crate) fn key_id(&self, i: Party, j: Party) -> &[u8] {
        let at = 64 * usize::from(i.max(j) - i.min(j));
        &self.ids[usize::from(i.min(j)) - 1][at..at + 64]
    }
    /// The identifier that the dealer of c listed for its seed, where keys come from seeds.
    pub(crate) fn seed_id(&self, c: Parties) -> &[u8] {
        let dealer = sets::dealer(c);
        let at = 64 * sets::index(&sets::dealt(self.row.t, self.row.n, dealer), c);
        &self.ids[usize::from(dealer) - 1][at..at + 64]
    }
    /// The message hash of FIPS 204 under this key, for a context of at most 255 bytes.
    pub(crate) fn mu(&self, ctx: &[u8], msg: &[u8]) -> Digest {
        crate::frame::message_hash(&self.tr, ctx, msg)
    }
}

/// The checked recovery data: the group, and the box of each party.
pub(crate) struct Checked {
    pub g: Group,
    pub description: Description,
    pub boxes: Vec<Vec<u8>>,
}

/// The boxes of all parties, and the signatures on them.
struct Certifications {
    boxes: Vec<Vec<u8>>,
    sigs: Vec<Vec<u8>>,
}
fn read_box(r: &mut Reader, b: &[u8], len: usize, all: &mut Certifications) -> Result<(), Abort> {
    let boxed = r.take(b, len)?;
    let sig = r.take(b, SIGNATURE)?;
    all.boxes.push(boxed);
    all.sigs.push(sig);
    Ok(())
}
/// Reads n boxes of len bytes, each with its signature, and says whether all are there.
fn read_boxes(r: &mut Reader, b: &[u8], len: usize, n: u16, all: &mut Certifications) -> bool {
    let mut ok = true;
    for _ in 0..n {
        if ok {
            ok = read_box(r, b, len, all).is_ok();
        }
    }
    ok
}
fn certifies(d: &Description, gid: &Digest, j: Party, boxed: &[u8], sig: &[u8]) -> bool {
    identity_verify(d.key(j), b"certify", &certified(gid, j, boxed), sig)
}
/// Whether each party certified its box.
fn all_certify(d: &Description, gid: &Digest, boxes: &[Vec<u8>], sigs: &[Vec<u8>]) -> bool {
    let mut fine = true;
    for a in 0..boxes.len() {
        if fine {
            fine = certifies(d, gid, a as Party + 1, &boxes[a], &sigs[a]);
        }
    }
    fine
}

/// Check (V10): the recovery data decode, and each party certified the key.
pub(crate) fn check(data: &[u8]) -> Result<Checked, Abort> {
    let mut r = Reader::new(Abort::Malformed);
    let len = u32::from_le_bytes(r.array(data)?) as usize;
    let d = Description::read(&r.take(data, len)?)?;
    let view: Digest = r.array(data)?;
    let public = r.take(data, d.row.public_len())?;
    let mut all = Certifications { boxes: Vec::new(), sigs: Vec::new() };
    if !read_boxes(&mut r, data, d.row.secret_len() + 64, d.row.n, &mut all) {
        return Err(Abort::Malformed);
    }
    r.done(data)?;
    let g = Group::new(&d, &view, &public)?;
    if !all_certify(&d, &g.gid, &all.boxes, &all.sigs) {
        return Err(Abort::Nobody);
    }
    Ok(Checked { g, description: d, boxes: all.boxes })
}

/// Refuses recovery data that hold another description than the trusted one, since Check does not say which group the
/// data belong to.
pub(crate) fn holds(description: &[u8], data: &[u8]) -> Result<(), Abort> {
    let head = join(&(description.len() as u32).to_le_bytes(), description);
    if data.len() >= head.len() && same(&data[..head.len()], &head) { Ok(()) } else { Err(Abort::Refused) }
}

/// Check on recovery data of the trusted description.
pub(crate) fn check_for(description: &[u8], data: &[u8]) -> Result<Checked, Abort> {
    holds(description, data)?;
    check(data)
}

/// The group of recovery data that hold the trusted description, for a coordinator or a relying party. Several runs on
/// one description can give several keys, so the caller also compares gid with the one in use.
pub fn group(description: &[u8], data: &[u8]) -> Result<Group, Abort> {
    Ok(check_for(description, data)?.g)
}

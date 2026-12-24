//! A trusted dealer, who is none of the parties, the link that carries a store to its party, and the load of a deal.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Party;
use crate::ext;
use crate::ext::KEM;
use crate::ext::SIGNATURE;
use crate::frame::h;
use crate::group::Group;
use crate::group::matrix;
use crate::groups::class::Class;
use crate::groups::copies::Source;
use crate::groups::describe::Description;
use crate::groups::describe::dealer_key;
use crate::groups::describe::identity_seed;
use crate::groups::draw::Draw;
use crate::groups::draw::hk;
use crate::groups::draw::hx;
use crate::groups::public::secret;
use crate::groups::record::Record;
use crate::groups::sets;
use crate::groups::shamir;
use crate::groups::store;
use crate::groups::store::Body;
use crate::pack::digest_at;
use crate::prime;
use crate::signer::Signer;
use crate::wipe::DEEP;
use crate::wipe::STEP;
use crate::wipe::Wiped;
use crate::wipe::cut;
use crate::wipe::same;
use crate::wipe::xor;
use core::hint::black_box;
use mldsa::Poly;
use mldsa::SignedPoly;
use mldsa::Xof;
use mldsa::ring;

/// The kind of string under the keyed tag, and the context of the signatures on the link.
const DEALT: u8 = 2;
const CONTEXT: &[u8] = b"rime-earned/deal";

/// A deal before its digests Drawn. It lives in memory, and all its secrets are erased when it is dropped.
pub struct Deal {
    d: Description,
    /// The seed of the dealer's identity key, and the key of the deal.
    signing: Wiped<Key>,
    key: Wiped<Digest>,
    /// The link key of each party.
    links: Vec<Vec<u8>>,
    source: Source,
    record: Record,
    bodies: Vec<Body>,
    guard: Wiped<Key>,
}
/// The digest Drawn of one party of one deal.
pub struct Drawn {
    sid: Digest,
    i: usize,
    digest: Wiped<Digest>,
}
/// What a dealer hands out.
pub struct Dealt {
    /// The name of the key, which the dealer gives to verifiers and coordinators over a channel that they trust.
    pub kid: Digest,
    /// The record.
    pub record: Vec<u8>,
    /// The parcel of each party.
    pub parcels: Vec<Vec<u8>>,
}
/// The string that a party files under kid and its number. It is secret, and it is erased when it is dropped.
pub struct Taken {
    kid: Digest,
    i: Party,
    string: Wiped<Vec<u8>>,
}

/// Draw: the secret of a kind and a set under the key of the deal.
fn draw<const N: usize>(key: &Digest, kind: u8, set: u32) -> Wiped<[u8; N]> {
    hx(b"deal-draw").part(key).part(&[kind]).part(&set.to_le_bytes()).secret()
}
/// Step 2 of K4, the dealer of the key on small groups, for party i.
fn seeded(class: &Class, key: &Digest, i: usize) -> Body {
    let (mut b, groups) = (Body::blank(class), sets::holders(class.n(), class.h(), i));
    b.seeds.own = draw(key, 1, 1 << i);
    for x in 0..groups.len() {
        b.seeds.shared.0[x].copy_from_slice(&draw::<32>(key, 1, groups[x]).0[..]);
    }
    for j in 0..class.n() {
        if j != i {
            b.pairs.0[j].copy_from_slice(&draw::<32>(key, 2, (1 << i) | (1 << j)).0[..]);
        }
    }
    b
}
/// Adds the part of party i, and says whether its draws are good.
fn add_part(source: &Source, key: &Digest, i: usize, b: &Body, sum: &mut [SignedPoly]) -> bool {
    match source.part(i, &b.seeds, &draw::<64>(key, 3, 1 << i).0) {
        Some(x) => {
            for p in 0..256 * sum.len() {
                sum[p / 256][p % 256] = sum[p / 256][p % 256].wrapping_add(x.0[p / 256][p % 256]);
            }
            true
        }
        None => false,
    }
}
fn fill(d: &mut Draw, out: &mut [Poly]) {
    for p in 0..256 * out.len() {
        out[p / 256][p % 256] = d.below_prime();
    }
}
fn step_all(bodies: &mut [Body], next: &[Poly]) {
    for i in 0..bodies.len() {
        shamir::step(&mut bodies[i].share.0, i, next);
    }
}
/// Step 4 of K4: the coefficients of degree T - 1 down to 1 are uniform, and the last is the first part of the key.
fn share_out(t: usize, key: &Digest, first: &[Poly], bodies: &mut [Body]) {
    let (mut d, mut next) = (hx(b"deal-shares").part(key).stream(), Wiped::new(vec![[0; 256]; first.len()]));
    for _ in 1..t {
        fill(&mut d, &mut next.0);
        step_all(bodies, &next.0);
    }
    step_all(bodies, first);
}
/// The value at x of the polynomial through the first count shares.
fn through(bodies: &[Body], count: usize, x: usize) -> Wiped<Vec<Poly>> {
    let set = sets::members(sets::all(count));
    let mut sum = Wiped::new(vec![[0; 256]; bodies[0].share.0.len()]);
    for i in 0..count {
        shamir::add_times(&mut sum.0, &bodies[i].share.0, shamir::weight(&set, i, x));
    }
    sum
}
/// The bits in which two polynomials differ.
fn apart(a: &Poly, b: &Poly) -> u32 {
    let mut d = 0;
    for c in 0..256 {
        d |= a[c] ^ b[c];
    }
    d
}
fn differ(a: &[Poly], b: &[Poly]) -> u32 {
    let mut d = 0;
    for l in 0..a.len() {
        d |= apart(&a[l], &b[l]);
    }
    d
}
/// Not zero if the two vectors have a polynomial in common.
fn meet(a: &[Poly], b: &[Poly]) -> u32 {
    let mut any = 0;
    for l in 0..a.len() {
        any |= apart(&a[l], &b[l]).wrapping_sub(1) >> 31;
    }
    any
}
fn unfit(share: &[Poly]) -> u32 {
    let mut bad = 0;
    for l in 0..share.len() {
        bad |= store::unfit(&share[l]);
    }
    bad
}
/// Step 5 of K4, which finds gross faults of a build. Only the verdict shows.
pub(crate) fn adds_up(t: usize, bodies: &[Body], first: &[Poly]) -> bool {
    let mut bad = differ(&through(bodies, t, 0).0, first) | meet(&through(bodies, t - 1, 0).0, first);
    for i in t..bodies.len() {
        bad |= differ(&through(bodies, t, i + 1).0, &bodies[i].share.0);
    }
    for i in 0..bodies.len() {
        bad |= unfit(&bodies[i].share.0);
    }
    ct::open(black_box(bad) == 0)
}
fn residues(s: &[SignedPoly]) -> Wiped<Vec<Poly>> {
    let mut out = Wiped::new(vec![[0; 256]; s.len()]);
    for p in 0..256 * s.len() {
        out.0[p / 256][p % 256] = prime::reduce_signed(i64::from(s[p / 256][p % 256]));
    }
    out
}
/// The image of a short vector mod q, which is still secret.
pub(crate) fn image(class: &Class, rho: &[u8; 32], s: &[SignedPoly]) -> Result<Wiped<Vec<Poly>>, Abort> {
    let (a, l) = (matrix(class.row.set, rho)?, class.l());
    let (mut lifted, mut t) = (Wiped::new(vec![[0; 256]; s.len()]), Wiped::new(vec![[0; 256]; s.len() - l]));
    for r in 0..s.len() {
        lifted.0[r] = ring::lifted(&s[r]);
    }
    a.times(&lifted.0[..l], &mut t.0);
    for r in 0..s.len() - l {
        ring::add_assign(&mut t.0[r], &lifted.0[l + r]);
    }
    Ok(t)
}
/// The pad of the parcel of party i.
fn pad(did: &Digest, i: usize, ct: &[u8], shared: &Key, len: usize) -> Wiped<Vec<u8>> {
    h(b"parcel-pad").part(did).word(i as u16).part(ct).part(shared).stream(len)
}
/// What the dealer signs of a parcel under the link key ek, and what a party signs of this key.
fn signed(did: &Digest, i: usize, ek: &[u8], body: &[u8]) -> Digest {
    h(b"parcel").part(did).word(i as u16).part(ek).part(body).public()
}
fn asked(did: &Digest, i: usize, ek: &[u8]) -> Digest {
    h(b"ask").part(did).word(i as u16).part(ek).public()
}
/// Whether an ask holds a valid link key under the signature of party i.
fn true_ask(d: &Description, i: usize, ask: &[u8]) -> bool {
    ask.len() == KEM + SIGNATURE
        && ext::kem_valid(&ask[..KEM])
        && ext::verify(d.identity(i), CONTEXT, &asked(&d.did, i, &ask[..KEM]), &ask[KEM..])
}
/// The link keys of N asks, if all are true. A false ask names nobody, since anyone on the link can change it.
fn link_keys(d: &Description, asks: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
    let (mut out, mut good) = (Vec::new(), true);
    for i in 0..asks.len() {
        good = good && true_ask(d, i, &asks[i]);
        if good {
            out.push(asks[i][..KEM].to_vec());
        }
    }
    if good { Ok(out) } else { Err(Abort::Malformed) }
}
fn absorb(x: &mut Xof, b: &Body) {
    x.absorb(&b.seeds.own.0[..]);
    for a in 0..b.seeds.shared.0.len() {
        x.absorb(&b.seeds.shared.0[a]);
    }
    for p in 0..256 * b.share.0.len() {
        x.absorb(&b.share.0[p / 256][p % 256].to_le_bytes());
    }
    for a in 0..b.pairs.0.len() {
        x.absorb(&b.pairs.0[a]);
    }
}
/// A digest of the bodies, the link keys, did, the record, both keys of the dealer, sid and the salt.
fn waiting(d: &Deal) -> Wiped<Key> {
    let mut x = hk(b"guard");
    for i in 0..d.bodies.len() {
        absorb(&mut x, &d.bodies[i]);
    }
    for i in 0..d.links.len() {
        x.absorb(&d.links[i]);
    }
    x.absorb(&d.d.did);
    x.absorb(&d.record.bytes);
    x.absorb(&d.key.0[..]);
    x.absorb(&d.signing.0[..]);
    secret(x.with(&d.source.sid).with(&d.source.salt))
}
fn guarded(d: &Deal) -> bool {
    same(&waiting(d).0[..], &d.guard.0[..])
}
/// Whether the description names the identity key of this seed as the dealer's.
fn deals(d: &Description, seed: &[u8; 64]) -> bool {
    match dealer_key(seed) {
        Ok(vk) => same(d.dealer(), &Wiped::new(vk).0),
        Err(_) => false,
    }
}

impl Deal {
    /// Step 3 of Deal and steps 1 to 5 of K4, on a description for a deal, the asks of all parties in order and 64 fresh
    /// secret bytes, which the caller erases. A seed whose identity key is not the dealer's is a fault. After
    /// Abort::Nobody the caller deals again on fresh bytes, and after Abort::Malformed it asks again. A description
    /// that fails (G0) gives these two errors too, so the caller bounds both loops.
    pub fn new(
        seed: &[u8; 64],
        description: &[u8],
        asks: &[Vec<u8>],
        fresh: &[u8; 64],
    ) -> Result<Deal, Abort> {
        ct::wiped!(DEEP, {
            let d = for_deal(description)?;
            if !deals(&d, seed) {
                return Err(Abort::Fault);
            }
            if same(fresh, &[0; 64]) || same(fresh, seed) || asks.len() != d.class.n() {
                return Err(Abort::Refused);
            }
            let links = link_keys(&d, asks)?;
            let bytes: Wiped<Digest> = h(b"deal-bytes").part(&d.did).part(seed).part(fresh).secret();
            let key: Wiped<Digest> =
                hx(b"deal").part(&d.did).part(&d.class.digest()).part(&bytes.0[..]).secret();
            let names = draw::<160>(&key.0, 0, 0);
            ct::open_slice(&names.0[..]);
            let (sid, salt) = (digest_at(&names.0[..], 0), digest_at(&names.0[..], 64));
            let rho = crate::rows::matrix_seed(&d.class.row, *cut::<32>(&names.0[..], 128).0);
            let (source, mut bodies, mut good) = (Source::new(&d.class, &sid, &salt), Vec::new(), true);
            let mut s = Wiped::new(vec![[0; 256]; d.class.polys()]);
            for i in 0..d.class.n() {
                bodies.push(seeded(&d.class, &key.0, i));
                good &= add_part(&source, &key.0, i, &bodies[i], &mut s.0);
            }
            let first = residues(&s.0[..d.class.l()]);
            share_out(d.class.t(), &key.0, &first.0, &mut bodies);
            #[cfg(feature = "trial-rows")]
            probe::spoil(&mut bodies);
            if !good || !adds_up(d.class.t(), &bodies, &first.0) {
                return Err(Abort::Nobody);
            }
            let t = image(&d.class, &rho, &s.0)?;
            ct::open_slice(&t.0);
            #[cfg(feature = "trial-rows")]
            let t = crate::hooks::flattened(t);
            match Record::new(&d, &sid, &salt, &rho, &t.0) {
                Ok(record) => {
                    let (signing, guard) = (identity_seed(seed), Wiped::new([0; 32]));
                    let mut deal = Deal { signing, d, key, links, source, record, bodies, guard };
                    deal.guard = waiting(&deal);
                    Ok(deal)
                }
                Err(_) => Err(Abort::Nobody),
            }
        })
    }
    /// Drawn for party i, from 0 (step 6 of K4). Calls may run side by side, and a failure ends the deal. A failed
    /// guard is a fault.
    pub fn drawn(&self, i: usize) -> Result<Drawn, Abort> {
        ct::wiped!(STEP, {
            if !guarded(self) {
                return Err(Abort::Fault);
            }
            if i >= self.bodies.len() {
                return Err(Abort::Refused);
            }
            match self.source.drawn(i, &self.bodies[i].seeds) {
                Some(digest) => Ok(Drawn { sid: self.source.sid, i, digest }),
                None => Err(Abort::Nobody),
            }
        })
    }
    /// Whether a digest is that of party i in this deal.
    fn owns(&self, x: &Drawn, i: usize) -> bool {
        x.sid == self.source.sid && x.i == i
    }
    /// Whether the list holds the digests of this deal, one for each party in order.
    fn whole(&self, drawn: &[Drawn]) -> bool {
        let mut fine = drawn.len() == self.bodies.len();
        for i in 0..drawn.len() {
            fine &= self.owns(&drawn[i], i);
        }
        fine
    }
    /// The parcel of party i, or an empty string if the signature fails.
    fn parcel(&self, i: usize) -> Vec<u8> {
        let mut boxed = store::write(&self.record, i, &self.bodies[i]);
        let (mut out, shared) = ext::encaps(&self.links[i], &draw::<32>(&self.key.0, 4, 1 << i).0);
        let hide = pad(&self.d.did, i, &out, &shared.0, boxed.0.len());
        xor(&mut boxed.0, &hide.0);
        ct::open_slice(&boxed.0);
        out.extend_from_slice(&self.record.bytes);
        out.extend_from_slice(&boxed.0);
        let rnd = draw::<32>(&self.key.0, 5, 1 << i);
        match ext::sign(&self.signing.0, CONTEXT, &signed(&self.d.did, i, &self.links[i], &out), &rnd.0) {
            Some(sig) => crate::pack::join(&out, &sig),
            None => Vec::new(),
        }
    }
    /// Step 5 of Deal: the record and the parcels, from the digests of all parties. The deal has counted as started
    /// since the mark on did, and its description serves no other. A failed guard is a fault.
    pub fn finish(mut self, drawn: Vec<Drawn>) -> Result<Dealt, Abort> {
        ct::wiped!(DEEP, {
            if !guarded(&self) {
                return Err(Abort::Fault);
            }
            if !self.whole(&drawn) {
                return Err(Abort::Refused);
            }
            let (mut parcels, mut good) = (Vec::new(), true);
            for i in 0..drawn.len() {
                self.bodies[i].drawn.0.copy_from_slice(&drawn[i].digest.0[..]);
                parcels.push(self.parcel(i));
                good &= !parcels[i].is_empty();
            }
            if !good {
                return Err(Abort::Nobody);
            }
            Ok(Dealt { kid: self.record.name(), record: self.record.bytes.clone(), parcels })
        })
    }
}

/// A description for a deal.
fn for_deal(description: &[u8]) -> Result<Description, Abort> {
    let d = Description::read(description)?;
    if d.dealt { Ok(d) } else { Err(Abort::Refused) }
}
/// A party that waits for its parcel. Its link key lives in memory alone, counts as the store while it lives, and is
/// erased when the receiver ends or is dropped.
pub struct Receiver {
    d: Description,
    i: usize,
    dz: Wiped<Digest>,
    ek: Vec<u8>,
}
impl Receiver {
    /// Starts on the description that the own application approved and on 64 fresh secret bytes, which the caller erases at
    /// once, and gives the ask for the dealer. The host starts none once it holds a string of this description. A seed
    /// with no place in the description is a fault.
    pub fn start(
        seed: &[u8; 64],
        description: &[u8],
        fresh: &[u8; 64],
    ) -> Result<(Receiver, Vec<u8>), Abort> {
        ct::wiped!(DEEP, {
            let d = for_deal(description)?;
            let i = d.party_of(seed)?;
            if same(fresh, &[0; 64]) || same(fresh, seed) {
                return Err(Abort::Refused);
            }
            let both: Wiped<[u8; 96]> =
                h(b"link").part(&d.did).word(i as u16).part(seed).part(fresh).secret();
            let dz: Wiped<Digest> = cut(&both.0[..], 0);
            let (ek, rnd) = (ext::kem_public(&dz.0), cut::<32>(&both.0[..], 64));
            ct::open_slice(&ek);
            match ext::sign(&identity_seed(seed).0, CONTEXT, &asked(&d.did, i, &ek), &rnd.0) {
                Some(sig) => {
                    let ask = crate::pack::join(&ek, &sig);
                    Ok((Receiver { d, i, dz, ek }, ask))
                }
                None => Err(Abort::Nobody),
            }
        })
    }
    /// Whether the named dealer signed this parcel for this link.
    fn signed_by_dealer(&self, parcel: &[u8]) -> bool {
        let end = KEM + Record::len(&self.d.class) + store::size(&self.d.class);
        parcel.len() == end + SIGNATURE
            && ext::verify(
                self.d.dealer(),
                CONTEXT,
                &signed(&self.d.did, self.i, &self.ek, &parcel[..end]),
                &parcel[end..],
            )
    }
    /// The string of a parcel that the dealer signed.
    fn open(&self, parcel: &[u8], host_key: &Key) -> Result<Taken, Abort> {
        let (d, i) = (&self.d, self.i);
        let (at, len) = (KEM + Record::len(&d.class), store::size(&d.class));
        let record = Record::read(d, &parcel[KEM..at])?;
        let shared = ext::decaps(&self.dz.0, &parcel[..KEM]);
        let mut opened = pad(&d.did, i, &parcel[..KEM], &shared.0, len);
        xor(&mut opened.0, &parcel[at..at + len]);
        if !store::draws(&record.source(), i, &store::read(&record, i, &opened.0)?) {
            return Err(Abort::Nobody);
        }
        let mut string = Wiped::new(Vec::with_capacity(record.bytes.len() + len + store::SEAL));
        string.0.extend_from_slice(&record.bytes);
        string.0.extend_from_slice(&opened.0);
        store::seal(host_key, DEALT, &mut string.0);
        Ok(Taken { kid: record.name(), i: i as Party, string })
    }
    /// Takes the deal: tests the parcel, and gives the string to file, under the keyed tag of the host key. Bytes that
    /// the dealer did not sign for this link change nothing, and nor does a host key of zeros.
    pub fn take(self, parcel: &[u8], host_key: &Key) -> Result<Taken, NotTaken> {
        ct::wiped!(DEEP, {
            if same(host_key, &[0; 32]) {
                return Err(NotTaken::Stays(Box::new(self), Abort::Refused));
            }
            if !self.signed_by_dealer(parcel) {
                return Err(NotTaken::Stays(Box::new(self), Abort::Nobody));
            }
            match self.open(parcel, host_key) {
                Ok(x) => Ok(x),
                Err(e) => Err(NotTaken::Ended(e)),
            }
        })
    }
}
/// Why a receiver gives no string.
pub enum NotTaken {
    /// The receiver waits on.
    Stays(Box<Receiver>, Abort),
    /// A parcel of the dealer failed a test, and the link key is erased.
    Ended(Abort),
}
impl NotTaken {
    /// The reason.
    pub fn why(&self) -> Abort {
        match self {
            NotTaken::Stays(_, e) => *e,
            NotTaken::Ended(e) => *e,
        }
    }
}
impl Taken {
    /// The name of the key.
    pub fn kid(&self) -> &Digest {
        &self.kid
    }
    /// The number of the party.
    pub fn party(&self) -> Party {
        self.i
    }
    /// The string, which replaces nothing.
    pub fn string(&self) -> &[u8] {
        &self.string.0
    }
}
/// The record of a deal, if it passes the tests of a reader and has the name kid.
fn named(d: &Description, kid: &Digest, bytes: &[u8]) -> Result<Record, Abort> {
    let record = Record::read(d, bytes)?;
    if record.name() == *kid { Ok(record) } else { Err(Abort::Refused) }
}
/// Load of a dealt key, from the string that the host filed under kid and i. The host starts it, and no request does.
pub fn load(
    description: &[u8],
    kid: &Digest,
    i: Party,
    string: &[u8],
    host_key: &Key,
) -> Result<Signer, Abort> {
    ct::wiped!(DEEP, {
        let d = for_deal(description)?;
        let at = Record::len(&d.class);
        if string.len() != at + store::size(&d.class) + store::SEAL {
            return Err(Abort::Malformed);
        }
        let end = store::unseal(host_key, DEALT, string)?;
        ct::open_slice(&string[..at]);
        let record = named(&d, kid, &string[..at])?;
        store::load(&record, kid, usize::from(i), &string[at..end])
    })
}
/// The group of a dealt key, for a coordinator or a relying party. kid comes from the dealer over a channel that the
/// caller trusts, and never from the record's bytes.
pub fn group(description: &[u8], kid: &Digest, record: &[u8]) -> Result<Box<Group>, Abort> {
    named(&for_deal(description)?, kid, record)?.group(kid)
}

#[cfg(feature = "trial-rows")]
pub mod probe;

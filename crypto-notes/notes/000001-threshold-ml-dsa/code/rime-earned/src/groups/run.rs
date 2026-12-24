//! Key generation with no dealer: the five rounds of Glaze's version 3 for a key on small groups, with no key check.
//! A run ends in a string that loads only beside the certificate of all parties.
use super::copies::Seeds;
use super::copies::Source;
use super::deal::image;
use super::describe::Description;
use super::describe::identity_seed;
use super::describe::kem_seed;
use super::draw::hk;
use super::points;
use super::points::SHORT;
use super::points::Values;
use super::public;
use super::public::CONTEXT;
use super::public::OF_RUN;
use super::public::Reader;
pub use super::public::Relay;
pub use super::public::group;
use super::public::keyed;
pub use super::public::load;
use super::public::named;
use super::public::number;
use super::public::secret;
use super::sets;
use super::store;
use super::store::Body;
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Party;
use crate::ext;
use crate::ext::KEM;
use crate::prime;
use crate::prime::PRIME;
use crate::wipe::DEEP;
use crate::wipe::STEP;
use crate::wipe::Wiped;
use crate::wipe::same;
use mldsa::Poly;
use mldsa::SignedPoly;
use mldsa::Xof;
use mldsa::ring;

/// The most runs of a party on a description.
const RUNS: u32 = 1 << 20;

/// A ciphertext and its shared key.
struct Link {
    ct: Vec<u8>,
    ss: Wiped<Key>,
}

/// A party's run. It lives in memory, and each step uses it up. It holds the seed of the key of ML-KEM until round 2
/// and that of the identity key to its end, so the host drops it when it stalls and when it erases the lasting seed.
pub struct KeyGen {
    d: Description,
    i: usize,
    round: u8,
    kem: Wiped<Digest>,
    run: Wiped<Digest>,
    /// The seed of the identity key, and the hedge of the signature.
    identity: Wiped<Key>,
    hedge: Wiped<Key>,
    /// The holders of each seed that this party holds, and its dealer.
    held: Vec<u32>,
    dealers: Vec<usize>,
    seeds: Seeds,
    sent: Vec<Link>,
    roots: Wiped<Vec<Digest>>,
    own: Digest,
    listed: Vec<u8>,
    sid: Digest,
    salt: Digest,
    rho: [u8; 32],
    /// Sum for each other party, until round 4.
    sums: Wiped<Vec<SignedPoly>>,
    /// The points that the run knows, added up: from round 4 on, the share.
    share: Values,
    drawn: Wiped<Digest>,
    opening: Wiped<Vec<u8>>,
    guard: Wiped<Key>,
    /// Changes the second draw of the part (1) or of Drawn (2), as a fault would.
    #[cfg(feature = "trial-rows")]
    bend: u8,
}

/// What follows a reply.
pub enum Next {
    /// The run and its next message.
    Round(Box<KeyGen>, Vec<u8>),
    /// The end of the run.
    Certified(Box<Certified>),
}

/// The string to store and the signature, which leaves only after the string is on disk.
pub struct Certified {
    kid: Digest,
    i: Party,
    string: Wiped<Vec<u8>>,
    message: Vec<u8>,
}
impl Certified {
    /// The name kid of the key. The host files the string under kid and the party, and replaces none.
    pub fn kid(&self) -> &Digest {
        &self.kid
    }
    /// The party.
    pub fn party(&self) -> Party {
        self.i
    }
    /// The secret string to write, under the keyed tag of the host key, which is not zero.
    pub fn string(&self, host_key: &Key) -> Result<Kept, Abort> {
        ct::wiped!(STEP, {
            if same(host_key, &[0; 32]) {
                return Err(Abort::Refused);
            }
            let mut out = Wiped::new(Vec::with_capacity(self.string.0.len() + store::SEAL));
            out.0.extend_from_slice(&self.string.0);
            store::seal(host_key, OF_RUN, &mut out.0);
            Ok(Kept(out))
        })
    }
    /// The signature. The caller has written the string and read it back.
    pub fn release(self) -> Vec<u8> {
        self.message
    }
}
/// A secret string, which is wiped when it is dropped.
pub struct Kept(Wiped<Vec<u8>>);
impl Kept {
    /// The bytes.
    pub fn bytes(&self) -> &[u8] {
        &self.0.0
    }
}

/// The dealer of each set.
fn dealers(n: usize, held: &[u32]) -> Vec<usize> {
    let mut out = Vec::with_capacity(held.len());
    for x in 0..held.len() {
        out.push(public::dealer(n, held[x]));
    }
    out
}
/// The places of the seeds that party j deals.
fn dealt_by(dealers: &[usize], j: usize) -> Vec<usize> {
    let mut out = Vec::new();
    for x in 0..dealers.len() {
        if dealers[x] == j {
            out.push(x);
        }
    }
    out
}
/// Those of these places whose set holds party j.
fn held_by(held: &[u32], places: &[usize], j: usize) -> Vec<usize> {
    let mut out = Vec::new();
    for a in 0..places.len() {
        if (held[places[a]] >> j) & 1 == 1 {
            out.push(places[a]);
        }
    }
    out
}
/// Sets to to its exclusive or with from.
fn cover(to: &mut [u8], from: &[u8]) {
    for b in 0..to.len() {
        to[b] ^= from[b];
    }
}
/// The first len bytes of a secret stream.
fn stream(x: Xof, len: usize) -> Wiped<Vec<u8>> {
    let mut out = Wiped::new(vec![0; len]);
    x.finish().squeeze(&mut out.0);
    out
}
/// Absorbs polynomials, 4 bytes a value.
fn absorb_sums(x: &mut Xof, sums: &[SignedPoly]) {
    let mut bytes = Wiped::new(vec![0u8; 1024 * sums.len()]);
    for c in 0..256 * sums.len() {
        bytes.0[4 * c..4 * c + 4].copy_from_slice(&(sums[c / 256][c % 256] as u32).to_le_bytes());
    }
    x.absorb(&bytes.0);
}
/// Zero if two vectors are equal.
fn differ(a: &[SignedPoly], b: &[SignedPoly]) -> i32 {
    let mut any = 0;
    for c in 0..256 * a.len() {
        any |= a[c / 256][c % 256] ^ b[c / 256][c % 256];
    }
    any
}
fn add_all(to: &mut [Poly], x: &[Poly], up: bool) {
    for r in 0..to.len() {
        if up {
            ring::add_assign(&mut to[r], &x[r]);
        } else {
            ring::sub_assign(&mut to[r], &x[r]);
        }
    }
}
fn total(list: &[Vec<u8>]) -> usize {
    let mut sum = 0;
    for a in 0..list.len() {
        sum += list[a].len();
    }
    sum
}

impl KeyGen {
    fn n(&self) -> usize {
        self.d.class.n()
    }
    fn draw<const N: usize>(&self, kind: u8, x: usize) -> Wiped<[u8; N]> {
        secret(hk(b"draw").with(&self.run.0[..]).with(&[kind]).with(&(x as u32).to_le_bytes()))
    }
    /// The other party at place a.
    fn other(&self, a: usize) -> usize {
        a + usize::from(a >= self.i)
    }
    /// The set of this party and the other one at place a.
    fn pair(&self, a: usize) -> u32 {
        (1 << self.i) | (1 << self.other(a))
    }

    /// Round 1, on a description that the application approves for runs. count is the number of this run among the
    /// runs of the party on the description, which the host has raised on disk, and fresh is secret and new. A seed
    /// with no place in the description is a fault.
    pub fn start(
        seed: &[u8; 64],
        description: &[u8],
        count: u32,
        fresh: &[u8; 64],
    ) -> Result<(Box<KeyGen>, Vec<u8>), Abort> {
        ct::wiped!(DEEP, {
            let d = public::for_runs(description)?;
            let i = d.party_of(seed)?;
            if count == 0 || count > RUNS || same(fresh, &[0; 64]) || same(fresh, seed) {
                return Err(Abort::Refused);
            }
            let mut k = KeyGen::blank(d, seed, i, count, fresh);
            let message = k.first();
            Ok((k, message))
        })
    }
    fn blank(d: Description, seed: &[u8; 64], i: usize, count: u32, fresh: &[u8; 64]) -> Box<KeyGen> {
        let (n, both) = (d.class.n(), d.class.polys());
        let held = sets::holders(n, d.class.h(), i);
        let run = hk(b"run").with(seed).with(&d.did).with(&number(i)).with(&count.to_le_bytes()).with(fresh);
        Box::new(KeyGen {
            i,
            round: 1,
            kem: kem_seed(seed),
            run: secret(run),
            identity: identity_seed(seed),
            hedge: Wiped::new([0; 32]),
            dealers: dealers(n, &held),
            seeds: Seeds::blank(&d.class),
            held,
            sent: Vec::with_capacity(n - 1),
            roots: Wiped::new(vec![[0; 64]; n - 1]),
            own: [0; 64],
            listed: Vec::new(),
            sid: [0; 64],
            salt: [0; 64],
            rho: [0; 32],
            sums: Wiped::new(vec![[0; 256]; (n - 1) * both]),
            share: Wiped::new(Vec::new()),
            drawn: Wiped::new([0; 64]),
            opening: Wiped::new(Vec::new()),
            guard: Wiped::new([0; 32]),
            #[cfg(feature = "trial-rows")]
            bend: 0,
            d,
        })
    }
    /// Steps 1 to 3.
    fn first(&mut self) -> Vec<u8> {
        let (n, dealt) = (self.n(), dealt_by(&self.dealers, self.i));
        self.hedge = self.draw(4, 0);
        self.seeds.own = self.draw(6, 0);
        self.own = ct::open(public::coin(&self.d, self.i, &self.draw::<64>(0, 0).0[..]));
        for a in 0..dealt.len() {
            let seed: Wiped<Key> = self.draw(1, dealt[a]);
            self.seeds.shared.0[dealt[a]].copy_from_slice(&seed.0[..]);
        }
        let mut out = Vec::with_capacity(64 + (n - 1) * (KEM + 32) + 32 * self.d.class.h() * dealt.len());
        out.extend_from_slice(&self.own);
        for a in 0..n - 1 {
            let link = self.seal(self.other(a), &dealt, &mut out);
            self.sent.push(link);
        }
        self.guard = self.waiting();
        out
    }
    /// Appends the ciphertext, the box and the tag for party j.
    fn seal(&self, j: usize, dealt: &[usize], out: &mut Vec<u8>) -> Link {
        let (ct, ss) = ext::encaps(self.d.kem(j), &self.draw::<32>(2, j).0);
        let places = held_by(&self.held, dealt, j);
        let mut sealed =
            stream(keyed(b"pad", &self.d.did, self.i, j, &self.own, &ct, &ss.0), 32 * places.len());
        for a in 0..places.len() {
            cover(&mut sealed.0[32 * a..32 * a + 32], &self.seeds.shared.0[places[a]]);
        }
        let tag: Wiped<Key> =
            secret(keyed(b"tag", &self.d.did, self.i, j, &self.own, &ct, &ss.0).with(&sealed.0));
        out.extend_from_slice(&ct);
        out.extend_from_slice(&sealed.0);
        out.extend_from_slice(&tag.0[..]);
        Link { ct, ss }
    }

    /// Takes the coordinator's reply to the last message, and gives what follows. A failed test ends the run. The
    /// guard is tested first, and a guard that fails is a fault.
    pub fn reply(mut self: Box<Self>, b: &[u8]) -> Result<Next, Abort> {
        ct::wiped!(DEEP, {
            if !self.guarded() {
                return Err(Abort::Fault);
            }
            if self.round == 4 {
                return Ok(Next::Certified(Box::new(self.certify(b)?)));
            }
            let message = self.step(b)?;
            self.round += 1;
            Ok(Next::Round(self, message))
        })
    }
    fn step(&mut self, b: &[u8]) -> Result<Vec<u8>, Abort> {
        match self.round {
            1 => self.compare(b),
            2 => self.commit(b),
            _ => self.open(b),
        }
    }
    /// Keeps the list of N digests at the head of a reply, if the own one stands at its place.
    fn list(&mut self, b: &[u8]) -> Result<(), Abort> {
        self.listed = b[..64 * self.n()].to_vec();
        if self.listed[64 * self.i..64 * self.i + 64] == self.own { Ok(()) } else { Err(Abort::Nobody) }
    }

    /// Opens the box of party j into the seeds, and says whether its tag holds.
    fn unseal(&mut self, r: &mut Reader, b: &[u8], j: usize, got: &mut Vec<Link>) -> bool {
        let from = dealt_by(&self.dealers, j);
        let (ct, sealed, sent) = (r.take(b, KEM).to_vec(), r.take(b, 32 * from.len()), r.take(b, 32));
        let (ss, cm) = (ext::decaps(&self.kem.0, &ct), &self.listed[64 * j..64 * j + 64]);
        let tag: Wiped<Key> = secret(keyed(b"tag", &self.d.did, j, self.i, cm, &ct, &ss.0).with(sealed));
        let mut seeds = stream(keyed(b"pad", &self.d.did, j, self.i, cm, &ct, &ss.0), sealed.len());
        cover(&mut seeds.0, sealed);
        for a in 0..from.len() {
            self.seeds.shared.0[from[a]].copy_from_slice(&seeds.0[32 * a..32 * a + 32]);
        }
        got.push(Link { ct, ss });
        same(&tag.0[..], sent)
    }
    fn same_of(&self, from: usize, to: usize, a: usize, link: &Link) -> Wiped<Key> {
        secret(keyed(b"same", &self.sid, from, to, &[], &link.ct, &link.ss.0).with(&self.roots.0[a]))
    }
    /// Round 2: (G2), the coin and the values same.
    fn compare(&mut self, b: &[u8]) -> Result<Vec<u8>, Abort> {
        let (i, n) = (self.i, self.n());
        let others = self.held.len() - dealt_by(&self.dealers, i).len();
        if b.len() != 64 * n + (KEM + 32) * (n - 1) + 32 * others {
            return Err(Abort::Malformed);
        }
        self.list(b)?;
        let (mut r, mut got, mut fine) = (Reader { at: 64 * n }, Vec::with_capacity(n - 1), true);
        for a in 0..n - 1 {
            fine &= self.unseal(&mut r, b, self.other(a), &mut got);
        }
        if !fine {
            return Err(Abort::Nobody);
        }
        self.kem = Wiped::new([0; 64]);
        self.sid = public::view(&self.d, &self.listed);
        // A root reads no salt.
        let source = Source::new(&self.d.class, &self.sid, &[0; 64]);
        let mut out = Vec::with_capacity(64 + 32 * (n - 1));
        out.extend_from_slice(&self.draw::<64>(0, 0).0[..]);
        for a in 0..n - 1 {
            let root = source.root(i, &self.seeds, self.pair(a));
            self.roots.0[a].copy_from_slice(&root.0[..]);
            out.extend_from_slice(&self.same_of(i, self.other(a), a, &got[a]).0[..]);
        }
        self.guard = self.waiting();
        Ok(out)
    }

    /// The hash of a label, the salt, sender, receiver and the root of the pair at place a.
    fn paired(&self, label: &[u8], from: usize, to: usize, a: usize) -> Xof {
        hk(label).with(&self.salt).with(&number(from)).with(&number(to)).with(&self.roots.0[a])
    }
    /// P: the point or the cover from one end of the pair at place a to the other.
    fn derived(&self, from: usize, to: usize, a: usize) -> Values {
        let x = if public::derives(&self.d, from, to) {
            self.paired(b"point", from, to, a)
        } else {
            self.paired(b"cover", from, to, a)
        };
        points::below(x, (1 << 20) - 1, PRIME, self.d.class.l())
    }
    /// The tag on Sum, on the point or cover that both ends derive, and on the point that is sent.
    fn agree(&self, from: usize, to: usize, a: usize, sent: &[u8]) -> Wiped<Key> {
        let (mut x, both) = (self.paired(b"agree", from, to, a), self.d.class.polys());
        absorb_sums(&mut x, &self.sums.0[a * both..(a + 1) * both]);
        secret(x.with(&points::packed(&self.derived(from, to, a).0).0).with(sent))
    }
    /// (G4).
    fn all_same(&self, sames: &[u8]) -> bool {
        let mut fine = true;
        for a in 0..self.n() - 1 {
            let due = self.same_of(self.other(a), self.i, a, &self.sent[a]);
            fine &= same(&due.0[..], &sames[32 * a..32 * a + 32]);
        }
        fine
    }
    /// Round 3: (G3), (G4), the toss, (G5), the points and the commitment.
    fn commit(&mut self, b: &[u8]) -> Result<Vec<u8>, Abort> {
        let (i, n) = (self.i, self.n());
        if b.len() != 64 * n + 32 * (n - 1) {
            return Err(Abort::Malformed);
        }
        let coins = &b[..64 * n];
        if !public::coins_open(&self.d, &self.listed, coins) || !self.all_same(&b[64 * n..]) {
            return Err(Abort::Nobody);
        }
        self.sent = Vec::new();
        (self.rho, self.salt) = public::toss(&self.d, &self.sid, coins);
        let part = self.draws()?;
        let sent = self.points(&part.0);
        self.opening = self.contribution(&part.0)?;
        self.run = Wiped::new([0; 64]);
        self.own = ct::open(public::commitment(&self.sid, i, &self.opening.0));
        self.guard = self.waiting();
        let mut out = Vec::with_capacity(64 + 32 * (n - 1) + total(&sent));
        out.extend_from_slice(&self.own);
        for a in 0..n - 1 {
            out.extend_from_slice(&sent[a]);
            out.extend_from_slice(&self.agree(i, self.other(a), a, &sent[a]).0[..]);
        }
        Ok(out)
    }
    /// Writes Sum for each other party, and says whether all draws are good.
    fn draw_sums(&mut self, source: &Source) -> bool {
        let (both, mut good) = (self.d.class.polys(), true);
        for a in 0..self.n() - 1 {
            match source.sum(self.i, &self.seeds, self.other(a)) {
                Some(x) => self.sums.0[a * both..(a + 1) * both].copy_from_slice(&x.0),
                None => good = false,
            }
        }
        good
    }
    /// The part and Drawn, if no draw fails.
    fn draw_own(&self, source: &Source) -> Result<(Wiped<Vec<SignedPoly>>, Wiped<Digest>), Abort> {
        let part = source.part(self.i, &self.seeds, &self.draw::<64>(5, 0).0);
        match (part, source.drawn(self.i, &self.seeds)) {
            (Some(part), Some(drawn)) => Ok((part, drawn)),
            _ => Err(Abort::Fault),
        }
    }
    /// (G5): no draw of Part, Sum or Drawn fails, and a second draw of Part and of Drawn is equal. Else it is a fault.
    fn draws(&mut self) -> Result<Wiped<Vec<SignedPoly>>, Abort> {
        let source = Source::new(&self.d.class, &self.sid, &self.salt);
        let (part, drawn) = self.draw_own(&source)?;
        if !self.draw_sums(&source) {
            return Err(Abort::Fault);
        }
        let again = self.draw_own(&source)?;
        #[cfg(feature = "trial-rows")]
        let again = probe::bent(again, self.bend);
        if !ct::open(differ(&part.0, &again.0.0) == 0) || !same(&drawn.0[..], &again.1.0[..]) {
            return Err(Abort::Fault);
        }
        self.drawn = drawn;
        Ok(part)
    }
    /// The places and values that fix f_i: the first part at 0, and the point of each party that derives it.
    fn fixed_points(&self, part: &[SignedPoly]) -> (Vec<u32>, Vec<Values>) {
        let l = self.d.class.l();
        let mut first = Wiped::new(vec![[0u32; 256]; l]);
        for c in 0..256 * l {
            first.0[c / 256][c % 256] = prime::reduce_signed(i64::from(part[c / 256][c % 256]));
        }
        let (mut places, mut values) = (vec![0], Vec::with_capacity(self.d.class.t()));
        values.push(first);
        for a in 0..self.n() - 1 {
            if public::derives(&self.d, self.i, self.other(a)) {
                places.push(self.other(a) as u32 + 1);
                values.push(self.derived(self.i, self.other(a), a));
            }
        }
        (places, values)
    }
    /// The covered point for the party at place a, which is public from here on, or nothing if that party derives it.
    fn covered(&self, places: &[u32], values: &[Values], a: usize) -> Vec<u8> {
        let j = self.other(a);
        if public::derives(&self.d, self.i, j) {
            return Vec::new();
        }
        let mut point = points::through(places, values, j as u32 + 1);
        points::add_times(&mut point.0, 1, &self.derived(self.i, j, a).0);
        let out = points::packed(&point.0).0.to_vec();
        ct::open_slice(&out);
        out
    }
    /// Step 7: the covered points. The run keeps its own point and those that it derives.
    fn points(&mut self, part: &[SignedPoly]) -> Vec<Vec<u8>> {
        let (places, values) = self.fixed_points(part);
        let (mut share, mut out) = (points::through(&places, &values, self.i as u32 + 1), Vec::new());
        for a in 0..self.n() - 1 {
            out.push(self.covered(&places, &values, a));
            if public::derives(&self.d, self.other(a), self.i) {
                points::add_times(&mut share.0, 1, &self.derived(self.other(a), self.i, a).0);
            }
        }
        self.share = share;
        out
    }
    /// Steps 8 and 9: the image of the part under masks of pairs that cancel in the sum, and 32 fresh bytes.
    fn contribution(&self, part: &[SignedPoly]) -> Result<Wiped<Vec<u8>>, Abort> {
        let mut v = image(&self.d.class, &self.rho, part)?;
        let k = v.0.len();
        for a in 0..self.n() - 1 {
            let mask = hk(b"mask").with(&self.salt).with(&named(self.pair(a))).with(&self.roots.0[a]);
            add_all(&mut v.0, &points::below(mask, (1 << 23) - 1, ring::Q, k).0, a >= self.i);
        }
        let mut out = Wiped::new(vec![0u8; public::opening_len(&self.d)]);
        public::pack(&v.0, &mut out.0, 0);
        let at = out.0.len() - 32;
        out.0[at..].copy_from_slice(&self.draw::<32>(3, 0).0[..]);
        Ok(out)
    }
    /// Absorbs the number, the seeds of the run and of both keys, the hedge, the own digest, sid, the salt, rho, the
    /// list and the opening.
    fn more(&self, x: &mut Xof) {
        x.absorb(&number(self.i));
        x.absorb(&self.run.0[..]);
        x.absorb(&self.kem.0[..]);
        x.absorb(&self.identity.0[..]);
        x.absorb(&self.hedge.0[..]);
        x.absorb(&self.own);
        x.absorb(&self.sid);
        x.absorb(&self.salt);
        x.absorb(&self.rho);
        x.absorb(&self.listed);
        x.absorb(&self.opening.0);
    }
    /// A digest of what waits in memory for the next step and for the store.
    fn waiting(&self) -> Wiped<Key> {
        let mut x = hk(b"guard");
        for a in 0..self.roots.0.len() {
            x.absorb(&self.roots.0[a]);
        }
        x.absorb(&self.seeds.own.0[..]);
        for a in 0..self.seeds.shared.0.len() {
            x.absorb(&self.seeds.shared.0[a]);
        }
        for p in 0..256 * self.share.0.len() {
            x.absorb(&self.share.0[p / 256][p % 256].to_le_bytes());
        }
        self.more(&mut x);
        secret(x.with(&self.drawn.0[..]))
    }
    /// Whether memory gives the digest that the last round took.
    fn guarded(&self) -> bool {
        same(&self.waiting().0[..], &self.guard.0[..])
    }

    /// Tests the value agree and the point of the party at place a, and adds the point to the share.
    fn take_point(&mut self, r: &mut Reader, b: &[u8], a: usize) -> bool {
        let j = self.other(a);
        let (sent, tag) = (r.take(b, public::sent_len(&self.d, j, self.i)), r.take(b, 32));
        let (values, below) = points::unpacked(sent);
        let fine = same(&self.agree(j, self.i, a, sent).0[..], tag) && below;
        if fine && !sent.is_empty() {
            let covered = self.derived(j, self.i, a);
            points::add_times(&mut self.share.0, 1, &values);
            points::add_times(&mut self.share.0, PRIME - 1, &covered.0);
        }
        fine
    }
    /// Round 4: (G6), the share and the opening.
    fn open(&mut self, b: &[u8]) -> Result<Vec<u8>, Abort> {
        let (n, l) = (self.n(), self.d.class.l());
        if b.len() != 64 * n + 32 * (n - 1) + SHORT * l * (n - self.d.class.t()) {
            return Err(Abort::Malformed);
        }
        self.list(b)?;
        let (mut r, mut fine) = (Reader { at: 64 * n }, true);
        for a in 0..n - 1 {
            fine &= self.take_point(&mut r, b, a);
        }
        if !fine {
            return Err(Abort::Nobody);
        }
        self.sums = Wiped::new(Vec::new());
        self.guard = self.waiting();
        Ok(self.opening.0.to_vec())
    }

    /// The pair keys by party, with zeros at the own place.
    fn pair_keys(&self, kid: &Digest) -> Wiped<Vec<Key>> {
        let mut out = Wiped::new(vec![[0u8; 32]; self.n()]);
        for a in 0..self.n() - 1 {
            let key: Wiped<Key> =
                secret(hk(b"pair").with(kid).with(&named(self.pair(a))).with(&self.roots.0[a]));
            out.0[self.other(a)].copy_from_slice(&key.0[..]);
        }
        out
    }
    /// Round 5: (G7), the record, the string to store and a signature.
    fn certify(self: Box<Self>, b: &[u8]) -> Result<Certified, Abort> {
        let record = public::record(&self.d, &self.sid, &self.rho, &self.salt, &self.listed, b)?;
        let (kid, inner) = (public::kid(&record), public::inner(&self.d, &record)?);
        let (pairs, k) = (self.pair_keys(&kid), *self);
        let body = Body { pairs, seeds: k.seeds, share: k.share, drawn: k.drawn };
        let string = public::string(&kid, k.i, &record, &store::write(&inner, k.i, &body).0);
        match ext::sign(&k.identity.0, CONTEXT, &public::certifies(&kid, k.i), &k.hedge.0) {
            Some(message) => Ok(Certified { kid, i: k.i as Party, string, message }),
            None => Err(Abort::Nobody),
        }
    }
}

#[cfg(feature = "trial-rows")]
pub mod probe;

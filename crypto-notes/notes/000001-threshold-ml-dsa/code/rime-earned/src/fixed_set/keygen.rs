//! Key generation: Rime's four rounds through an untrusted coordinator and its certification, at N = T. Each party deals
//! and holds one piece, which it draws again until the sampled key check passes.
use super::check;
use super::check::Sampled;
use super::check::Tally;
use super::describe::Description;
use super::describe::identity_sign;
use super::describe::identity_verify;
use super::piece;
use super::record::Made;
use super::record::box_len;
use super::record::certified;
use super::record::key_name;
use super::recover;
use super::transcript::Listed;
use super::transcript::Transcript;
use super::transcript::concat;
use super::transcript::first;
use super::transcript::nobody;
use super::transcript::split;
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Party;
use crate::ext;
use crate::ext::KEM;
use crate::ext::SIGNATURE;
use crate::frame::Framed;
use crate::frame::h;
use crate::frame::hk;
use crate::frame::hr;
use crate::group::matrix;
use crate::pack::join;
use crate::params::Row;
use crate::spectrum::Tables;
use crate::wipe::Wiped;
use crate::wipe::cut;
use crate::wipe::same;
use crate::wipe::xor;
use gauss::Shape;
use mldsa::Set;
use mldsa::SignedPoly;

/// One party's run of key generation. It lives in memory, and each step uses it up.
pub struct KeyGen {
    run: Transcript,
    seed: Wiped<Key>,
    i: Party,
    /// The specification's run, from which all draws come, and its role, from which the deals come.
    root: Wiped<Digest>,
    role: Wiped<Digest>,
    /// The seed of the key of ML-KEM.
    dz: Wiped<Digest>,
    /// The pair keys with the lower parties and with the higher parties, 32 bytes each.
    lower: Wiped<Vec<u8>>,
    upper: Wiped<Vec<u8>>,
    /// The number of the draw that passed the key check.
    kept: u8,
    /// This party's last entry and signature, which the reply must list unchanged.
    mine: Wiped<Vec<u8>>,
    /// The own message of round 1, and the message that waits for its mark.
    first: Wiped<Vec<u8>>,
    out: Wiped<Vec<u8>>,
    /// The digest of what waits in memory for the next step.
    guard: Wiped<Key>,
}

/// What follows a reply.
pub enum Next {
    /// The message of the next round.
    Round(Box<Pending>),
    /// The sample of the key check, which must run before the message of round 3.
    Check(Box<Search>),
    /// The certification, which ends the run.
    Certified(Box<Certified>),
}

/// A run whose draw of the piece passed the test of norms and waits for its sample.
pub struct Search {
    run: KeyGen,
    /// The number of the draw, the draw and the label of its samples.
    r: u8,
    x: Wiped<Vec<SignedPoly>>,
    label: Digest,
    sampled: Sampled,
    tables: Tables,
}

/// A message that is secret until its mark is on disk (S8). The host ends the run if the mark stands, and else writes it
/// for good, in one act, and then calls release.
pub struct Pending {
    mark: Digest,
    run: KeyGen,
}
impl Pending {
    /// The mark.
    pub fn mark(&self) -> &Digest {
        &self.mark
    }
    /// The run and the message, once the mark is written.
    pub fn release(self) -> (KeyGen, Vec<u8>) {
        let message = self.run.out.0.to_vec();
        (self.run, message)
    }
}
/// The certification, which is held in the same way.
pub struct Certified {
    mark: Digest,
    message: Wiped<Vec<u8>>,
}
impl Certified {
    /// The mark.
    pub fn mark(&self) -> &Digest {
        &self.mark
    }
    /// The message, once the mark is written.
    pub fn release(self) -> Vec<u8> {
        self.message.0.to_vec()
    }
}

/// The secret of a pair of parties i < j, from the shared key of ML-KEM.
fn pair_secret(key: &Key, view: &Digest, i: Party, j: Party, ct: &[u8]) -> Wiped<Digest> {
    hk(b"pair").part(key).part(view).word(i).word(j).part(ct).secret()
}
/// The tag of a pair on its deal, which is empty.
fn tag(ps: &Digest) -> Digest {
    hk(b"tag").part(ps).part(&[]).public()
}
fn pair_key(set: Set, ps: &Digest) -> Wiped<Key> {
    let given: Wiped<Digest> = hk(b"give").part(ps).secret();
    hr(set, b"dkg/pairkey").part(&given.0[..]).secret()
}

/// What a party makes for a higher party in round 3: the tag, the ciphertext and the pair key.
struct Parcel {
    mac: Digest,
    ct: Wiped<Vec<u8>>,
    key: Wiped<Key>,
}
/// Bytes that are secret, or held until a mark is written.
type Held = Wiped<Vec<u8>>;
/// A draw that passed the test of norms, or none, and whether the search ends.
struct Try {
    found: Option<Wiped<Vec<SignedPoly>>>,
    ended: bool,
}

impl KeyGen {
    fn row(&self) -> &Row {
        &self.run.d.row
    }
    fn draw(&self, name: &[u8]) -> Framed {
        hk(b"draw").part(&self.root.0[..]).part(self.run.view()).part(name)
    }
    fn deal(&self, name: &[u8], x: &[u8]) -> Framed {
        hr(self.row().set, b"dkg/draw").part(&self.role.0[..]).part(name).part(x)
    }
    fn coin(&self) -> Wiped<Key> {
        self.deal(b"coin", &[0, 0]).secret()
    }
    fn own_root(&self) -> Wiped<Key> {
        self.deal(b"root", &[0, 0]).secret()
    }
    /// The set that names this party's piece.
    fn set(&self) -> Vec<u8> {
        piece::others(self.row().t, self.i)
    }
    fn piece_seed(&self) -> Wiped<Key> {
        self.deal(b"seed", &self.set()).secret()
    }
    /// Appends the digests of the deals to the parties from first on and below end.
    fn put_deal_digests(&self, first: Party, end: Party, out: &mut Vec<u8>) {
        for j in first..end {
            out.extend_from_slice(&self.run.deal_digest(self.i, j));
        }
    }
    /// The entry of round 1.
    fn first_entry(&self) -> Wiped<Vec<u8>> {
        let nonce: Key = self.draw(b"nonce").public();
        let mut out = Wiped::new(Vec::with_capacity(96 + 64 * usize::from(self.run.d.t())));
        out.0.extend_from_slice(&nonce);
        out.0.extend_from_slice(&self.run.coin_digest(self.i, &self.coin().0[..]));
        self.put_deal_digests(self.i + 1, self.run.d.t() + 1, &mut out.0);
        out
    }

    /// The mark of the current round. The certification is round 5.
    fn mark(&self) -> Digest {
        ct::open(h(b"mark").part(&self.first.0).part(&[self.run.round as u8]).public())
    }
    /// A digest of the secrets of the run, its number and round, its first and last entry, the views and the row.
    fn waiting(&self) -> Wiped<Key> {
        let x = h(b"guard").part(&self.seed.0[..]).word(self.i).word(self.run.round).part(&self.root.0[..]);
        let x = x.part(&self.role.0[..]).part(&self.dz.0[..]).part(&self.lower.0).part(&self.upper.0);
        let x = x.part(&[self.kept]).part(&self.first.0).part(&self.run.fixed()).part(&self.row().record());
        x.part(&self.mine.0).secret()
    }
    /// The guard must come out as the last step took it. Else it is a fault.
    fn guarded(&self) -> Result<(), Abort> {
        if same(&self.waiting().0[..], &self.guard.0[..]) { Ok(()) } else { Err(Abort::Fault) }
    }
    fn hold(mut self, message: Vec<u8>) -> Pending {
        self.out = Wiped::new(message);
        self.guard = self.waiting();
        Pending { mark: self.mark(), run: self }
    }

    /// Starts a run on a group description, with 32 fresh bytes that are not zero and differ from the seed, and gives
    /// the message of round 1. A seed with no place in the description is a fault.
    pub fn start(seed: &Key, description: &[u8], fresh: &Key) -> Result<Pending, Abort> {
        ct::wiped!(crate::wipe::STEP, {
            let d = Description::read(description)?;
            let i = d.party_of(seed)?;
            if same(fresh, &[0; 32]) || same(fresh, seed) {
                return Err(Abort::Refused);
            }
            let mut s = Self {
                root: hk(b"run").part(seed).part(&d.pid).part(fresh).secret(),
                run: Transcript::new(d),
                seed: cut(seed, 0),
                i,
                role: Wiped::new([0; 64]),
                dz: Wiped::new([0; 64]),
                lower: Wiped::new(Vec::new()),
                upper: Wiped::new(Vec::new()),
                kept: 0,
                mine: Wiped::new(Vec::new()),
                first: Wiped::new(Vec::new()),
                out: Wiped::new(Vec::new()),
                guard: Wiped::new([0; 32]),
            };
            s.role = s.draw(b"role").secret();
            s.mine = s.first_entry();
            s.first = Wiped::new(s.mine.0.to_vec());
            let message = s.mine.0.to_vec();
            Ok(s.hold(message))
        })
    }

    /// Round 2: a key of ML-KEM and the coin, signed on the first view.
    fn second(&mut self) -> Result<Vec<u8>, Abort> {
        self.dz = self.draw(b"kem").secret();
        let entry = Wiped::new(join(&Wiped::new(ext::kem_public(&self.dz.0)).0, &self.coin().0[..]));
        let rnd: Wiped<Key> = self.draw(b"sig").secret();
        let sig = identity_sign(&self.seed.0, b"round", &self.run.signed(self.i, &entry.0), &rnd.0)?;
        self.mine = Wiped::new(join(&entry.0, &Wiped::new(sig).0));
        Ok(self.mine.0.to_vec())
    }

    /// Draw r, if it passes the test of norms. A failed draw ends the search.
    fn try_draw(&self, shape: &Shape, key: &Key, r: u8) -> Try {
        match piece::draw(self.row(), shape, key, &self.run.sid, &self.set(), r) {
            Some(x) => {
                if ct::open(check::norms(self.row(), &x.0)) {
                    Try { found: Some(x), ended: true }
                } else {
                    Try { found: None, ended: false }
                }
            }
            None => Try { found: None, ended: true },
        }
    }
    /// The first draw from number from on that passes the test of norms, with its number.
    fn next_draw(&self, key: &Key, from: u8) -> (u8, Option<Wiped<Vec<SignedPoly>>>) {
        let (shape, mut at, mut last) = (piece::shape(self.row()), from, Try { found: None, ended: false });
        for r in from..piece::TRIES {
            if !last.ended {
                last = self.try_draw(&shape, key, r);
                at = r;
            }
        }
        (at, last.found)
    }
    /// The search for a piece from draw number from on (V5). A failed draw, or the end of all draws, is a fault.
    fn search(self, from: u8) -> Result<Next, Abort> {
        let key = piece::piece_key(self.row(), &self.piece_seed().0[..], &self.run.sid, &self.set());
        let (r, found) = self.next_draw(&key.0, from);
        match found {
            Some(x) => {
                let label = piece::check_label(self.row(), &self.run.sid, &self.set(), r);
                let sampled = Sampled::new(self.row(), &x.0, &key.0, &label);
                Ok(Next::Check(Box::new(Search { run: self, r, x, label, sampled, tables: Tables::new() })))
            }
            None => Err(Abort::Fault),
        }
    }

    /// The parcel for party j above this one.
    fn send(&self, j: Party) -> Parcel {
        let ek = &self.run.entry(2, j)[..KEM];
        let coins: Wiped<Key> = self.draw(b"m").word(j).part(ek).secret();
        let (ct, key) = ext::encaps(ek, &coins.0);
        let ps = pair_secret(&key.0, &self.run.views[2], self.i, j, &ct);
        Parcel { mac: tag(&ps.0), ct: Wiped::new(ct), key: pair_key(self.row().set, &ps.0) }
    }
    /// The tags, the private messages and the pair keys for the parties from first on and below end.
    fn send_all(&self, first: Party, end: Party) -> (Held, Held, Held) {
        let mut tags = Wiped::new(Vec::with_capacity(64 * usize::from(end)));
        let mut private = Wiped::new(Vec::with_capacity(KEM * usize::from(end)));
        let mut keys = Wiped::new(Vec::with_capacity(32 * usize::from(end)));
        for j in first..end {
            let p = self.send(j);
            tags.0.extend_from_slice(&p.mac);
            private.0.extend_from_slice(&p.ct.0);
            keys.0.extend_from_slice(&p.key.0[..]);
        }
        (tags, private, keys)
    }
    /// Appends the identifiers of the pair keys with the parties from first on and below end.
    fn put_pair_ids(&self, first: Party, end: Party, out: &mut Vec<u8>) {
        for j in first..end {
            let key: Wiped<Key> = cut(&self.upper.0, 32 * usize::from(j - self.i - 1));
            out.extend_from_slice(&recover::key_id(self.row().set, &key.0, &self.run.sid, self.i, j));
        }
    }
    /// The identifiers of the own key and of the pair keys with higher parties.
    fn identifiers(&self) -> Wiped<Vec<u8>> {
        let own = recover::own_key(self.row().set, &self.own_root().0[..]);
        let mut out = Wiped::new(Vec::with_capacity(64 + 64 * usize::from(self.run.d.t())));
        out.0.extend_from_slice(&recover::key_id(self.row().set, &own.0, &self.run.sid, self.i, self.i));
        self.put_pair_ids(self.i + 1, self.run.d.t() + 1, &mut out.0);
        out
    }
    /// The seed that opens the image.
    fn opening(&self) -> Wiped<Vec<u8>> {
        self.deal(b"opening", &self.run.views[2]).stream(48)
    }
    /// 64 zero bytes and the image of the key part, under a pad.
    fn hidden_image(&self, x: &[SignedPoly]) -> Result<Wiped<Vec<u8>>, Abort> {
        let a = matrix(self.row().set, &self.run.rho)?;
        let mut out = self.run.image_pad(self.i, &self.opening().0);
        xor(&mut out.0[64..], &piece::image(&a, x).0);
        Ok(out)
    }
    /// Round 3, on the draw that passed: tags, identifiers and the hidden image, then the private messages, which lie
    /// outside the views.
    fn third(mut self, r: u8, x: &[SignedPoly]) -> Result<Next, Abort> {
        let (tags, private, keys) = self.send_all(self.i + 1, self.run.d.t() + 1);
        self.upper = keys;
        self.kept = r;
        let named = Wiped::new(join(&tags.0, &self.identifiers().0));
        self.mine = Wiped::new(join(&named.0, &self.hidden_image(x)?.0));
        let message = join(&self.mine.0, &private.0);
        Ok(Next::Round(Box::new(self.hold(message))))
    }
    /// Round 4: the seed that opens the image.
    fn fourth(&mut self) -> Vec<u8> {
        self.mine = Wiped::new(self.opening().0.to_vec());
        self.mine.0.to_vec()
    }

    /// The secret of the pair with party j below this one, from its private message.
    fn receive(&self, j: Party, ct: &[u8]) -> Wiped<Digest> {
        pair_secret(&ext::decaps(&self.dz.0, ct).0, &self.run.views[2], j, self.i, ct)
    }
    /// The least party whose tag fails (V6), or 0, with the pair keys of all lower parties. (V2) has tested the digests
    /// of the deals, which are empty.
    fn receive_all(&self, listed: &[Listed], private: &[Vec<u8>]) -> (Party, Wiped<Vec<u8>>) {
        let (mut failed, mut keys) = (0, Wiped::new(Vec::with_capacity(32 * private.len())));
        for a in 0..private.len() {
            let (ps, at) = (self.receive(a as Party + 1, &private[a]), 64 * (private.len() - a - 1));
            failed = first(failed, a as Party + 1, same(&listed[a].entry[at..at + 64], &tag(&ps.0)));
            keys.0.extend_from_slice(&pair_key(self.row().set, &ps.0).0[..]);
        }
        (failed, keys)
    }
    /// The parts of a reply: the entry of each party with its signature, then the private messages.
    fn read_reply(&self, b: &[u8]) -> Result<Vec<Vec<u8>>, Abort> {
        let mut lens = self.run.listed_lens(self.run.d.t() + 1);
        let senders = if self.run.round == 3 { usize::from(self.i) - 1 } else { 0 };
        lens.resize(lens.len() + senders, KEM);
        split(b, &lens)
    }
    /// Reads the reply, runs the tests and closes the round (V2 to V4, V6, V7). Only (V4) names a party.
    fn take(&mut self, b: &[u8]) -> Result<(), Abort> {
        let parts = self.read_reply(b)?;
        if !same(&parts[usize::from(self.i) - 1], &self.mine.0) {
            return Err(Abort::Nobody);
        }
        let t = self.row().t;
        let listed = self.run.all_listed(&parts[..t]);
        if self.run.round == 3 {
            let (failed, keys) = self.receive_all(&listed, &parts[t..]);
            nobody(failed)?;
            self.lower = keys;
        }
        self.run.close(listed)
    }

    /// The secret in the box: the root, the pair keys, the seed of the piece and the number of its draw.
    fn secret(&self) -> Wiped<Vec<u8>> {
        let mut out = Wiped::new(Vec::with_capacity(box_len(self.row().t)));
        out.0.extend_from_slice(&self.own_root().0[..]);
        out.0.extend_from_slice(&self.lower.0);
        out.0.extend_from_slice(&self.upper.0);
        out.0.extend_from_slice(&self.piece_seed().0[..]);
        out.0.push(self.kept);
        out
    }
    /// The box, which must open and load, and the signature on it. Of the load, only the test on the identifiers of
    /// lower parties can fail with no fault.
    fn certify(&self) -> Result<Vec<u8>, Abort> {
        let made = Made::new(&self.run.d, self.run.view(), &self.run.public)?;
        let gid = made.g.gid;
        let boxed = Wiped::new(recover::close_box(&self.seed.0, &gid, self.i, &self.secret().0));
        recover::load(made, self.i, &recover::open_box(&self.seed.0, &gid, self.i, &boxed.0)?.0)?;
        let rnd: Wiped<Key> = self.draw(b"sig").secret();
        let sig = identity_sign(&self.seed.0, b"certify", &certified(&gid, self.i, &boxed.0), &rnd.0)?;
        Ok(join(&boxed.0, &Wiped::new(sig).0))
    }

    /// Takes the coordinator's reply, and gives what follows. The guard is tested first, and a failure is a fault.
    pub fn reply(mut self, b: &[u8]) -> Result<Next, Abort> {
        ct::wiped!(crate::wipe::DEEP, {
            self.guarded()?;
            self.take(b)?;
            if self.run.round > 4 {
                let message = Wiped::new(self.certify()?);
                return Ok(Next::Certified(Box::new(Certified { mark: self.mark(), message })));
            }
            if self.run.round == 3 {
                self.guard = self.waiting();
                return self.search(0);
            }
            let message = if self.run.round == 2 { self.second()? } else { self.fourth() };
            Ok(Next::Round(Box::new(self.hold(message))))
        })
    }
}

/// Whether a tally bears the label and covers samples from at on.
fn follows(x: &Tally, label: &Digest, at: u64) -> bool {
    x.label == *label && x.from == at && x.to >= at
}
/// Whether the tallies bear the label and, in their order, cover the samples below end once each.
fn tile(tallies: &[Tally], label: &Digest, end: u64) -> bool {
    let (mut at, mut fine) = (0, true);
    for a in 0..tallies.len() {
        fine &= follows(&tallies[a], label, at);
        at = tallies[a].to;
    }
    fine && at == end
}

impl Search {
    /// The number of samples that the parts must cover.
    pub fn samples(&self) -> u64 {
        self.run.row().nc
    }
    /// The hits of the samples from number from on and below to, cut to the row's number. Parts may run side by side.
    pub fn part(&self, from: u64, to: u64) -> Tally {
        ct::wiped!(crate::wipe::STEP, {
            let to = to.min(self.samples());
            self.sampled.part(&self.tables, from.min(to), to)
        })
    }
    /// Takes the tallies of all parts in order, and gives the message of round 3 or the next draw to check. It ends
    /// the run unless the tallies cover each sample of this draw once. A failed guard is a fault.
    pub fn finish(self, tallies: Vec<Tally>) -> Result<Next, Abort> {
        ct::wiped!(crate::wipe::DEEP, {
            self.run.guarded()?;
            if !tile(&tallies, &self.label, self.samples()) {
                return Err(Abort::Refused);
            }
            if ct::open(check::passes(self.run.row(), &tallies)) {
                self.run.third(self.r, &self.x.0)
            } else {
                self.run.search(self.r + 1)
            }
        })
    }
}

/// The coordinator of key generation. It holds no secret, and parties test all that it relays.
pub struct Relay {
    run: Transcript,
}

impl Relay {
    /// A coordinator for a group description.
    pub fn new(description: &[u8]) -> Result<Self, Abort> {
        Ok(Self { run: Transcript::new(Description::read(description)?) })
    }
    /// The parts of the message of party j: its entry with its signature, then its private messages.
    fn read(&self, j: Party, b: &[u8]) -> Result<Vec<Vec<u8>>, Abort> {
        let mut lens = Vec::new();
        lens.push(self.run.listed_len(j));
        let receivers = if self.run.round == 3 { usize::from(self.run.d.t() - j) } else { 0 };
        lens.resize(1 + receivers, KEM);
        split(b, &lens)
    }
    /// The least party whose message does not decode, or 0, with the parts of the messages that do.
    fn read_all(&self, messages: &[Vec<u8>]) -> (Party, Vec<Vec<Vec<u8>>>) {
        let (mut failed, mut out) = (0, Vec::new());
        for a in 0..messages.len() {
            match self.read(a as Party + 1, &messages[a]) {
                Ok(parts) => out.push(parts),
                Err(_) => failed = first(failed, a as Party + 1, false),
            }
        }
        (failed, out)
    }
    /// Whether a message of party j has its length and passes the tests of the open round that name nobody, or of the
    /// certification after round 4. A host drops a message that does not, which can be a late one, and waits on.
    /// Rounds 1 and 3 test no signature, so anyone can form a message that passes there.
    pub fn takes(&self, j: Party, message: &[u8]) -> bool {
        if j < 1 || j > self.run.d.t() {
            return false;
        }
        if self.run.round > 4 {
            return message.len() == box_len(self.run.d.row.t) + SIGNATURE
                && self.certifies(&self.gid(), j, message);
        }
        match self.read(j, message) {
            Ok(parts) => self.run.fits(j, &parts[0]),
            Err(_) => false,
        }
    }
    /// The replies to the messages of a round, one for each party in order. A refusal changes nothing, and it names a
    /// party only for a signed key or coin that fails its test (V4).
    pub fn round(&mut self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        if messages.len() != self.run.d.row.t || self.run.round > 4 {
            return Err(Abort::Refused);
        }
        let (failed, parts) = self.read_all(messages);
        nobody(failed)?;
        let public = heads(&parts);
        let out = replies(&concat(&public), &parts, usize::from(self.run.round == 3));
        let listed = self.run.all_listed(&public);
        self.run.close(listed)?;
        Ok(out)
    }
    /// The name of the key, after round 4.
    fn gid(&self) -> Digest {
        key_name(&self.run.d.pid, self.run.view(), &self.run.public)
    }
    /// Whether c is a box with party j's signature on it.
    fn certifies(&self, gid: &Digest, j: Party, c: &[u8]) -> bool {
        let (d, len) = (&self.run.d, box_len(self.run.d.row.t));
        c.len() == len + SIGNATURE
            && identity_verify(d.key(j), b"certify", &certified(gid, j, &c[..len]), &c[len..])
    }
    /// The least party whose certification fails, or 0.
    fn uncertified(&self, gid: &Digest, certifications: &[Vec<u8>]) -> Party {
        let mut failed = 0;
        for a in 0..certifications.len() {
            failed = first(failed, a as Party + 1, self.certifies(gid, a as Party + 1, &certifications[a]));
        }
        failed
    }
    /// The recovery data, from the certifications of all parties. After a refusal it takes another list.
    pub fn finish(&self, certifications: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        let d = &self.run.d;
        if certifications.len() != d.row.t || self.run.round != 5 {
            return Err(Abort::Refused);
        }
        nobody(self.uncertified(&self.gid(), certifications))?;
        let mut data = join(&(d.bytes.len() as u32).to_le_bytes(), &d.bytes);
        data.extend_from_slice(self.run.view());
        data.extend_from_slice(&self.run.public);
        data.extend_from_slice(&concat(certifications));
        Ok(data)
    }
}
/// The first part of each message.
fn heads(parts: &[Vec<Vec<u8>>]) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    for a in 0..parts.len() {
        out.push(parts[a][0].clone());
    }
    out
}
/// All entries, then the private messages of the first a parties to party a + 1.
fn reply_to(all: &[u8], parts: &[Vec<Vec<u8>>], a: usize) -> Vec<u8> {
    let mut out = all.to_vec();
    for m in 0..a {
        out.extend_from_slice(&parts[m][a - m]);
    }
    out
}
/// The reply to each party, with private messages if private is 1 and with none if it is 0.
fn replies(all: &[u8], parts: &[Vec<Vec<u8>>], private: usize) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    for a in 0..parts.len() {
        out.push(reply_to(all, parts, a * private));
    }
    out
}

#[cfg(feature = "trial-rows")]
pub mod units;

//! Key generation: four rounds through an untrusted coordinator, then a certification. Each party boxes its secrets
//! under its seed, and the coordinator joins the boxes into the recovery data.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::Party;
use crate::arith::image;
use crate::describe::Description;
use crate::describe::identity_sign;
use crate::describe::identity_verify;
use crate::ext;
use crate::fips::Matrix;
use crate::fips::Poly;
use crate::fips::expand_a;
use crate::frame::Framed;
use crate::frame::h;
use crate::frame::hk;
use crate::gate::add_gates;
use crate::gate::dealers_below;
use crate::gate::list_gates;
use crate::group::Group;
use crate::group::certified;
use crate::pack::join;
use crate::pack::put;
use crate::params::Form;
use crate::params::KEM;
use crate::params::Row;
use crate::params::SIGNATURE;
use crate::piece::piece;
use crate::piece::piece_shape;
use crate::sets;
use crate::share;
use crate::transcript::Listed;
use crate::transcript::Transcript;
use crate::transcript::concat;
use crate::transcript::first;
use crate::transcript::private_len;
use crate::transcript::require;
use crate::transcript::split;
use crate::wipe::Wiped;
use crate::wipe::cut;
use crate::wipe::same;
use crate::wipe::xor;
use gauss::Shape;

type Secret = Wiped<Vec<u8>>;

/// One party's run of key generation. It lives in memory, and each step uses it up.
pub struct KeyGen {
    run: Transcript,
    seed: Wiped<Key>,
    pub(crate) i: Party,
    /// The specification's run, from which all draws come, and its role, from which the deals come.
    root: Wiped<Digest>,
    role: Wiped<Digest>,
    /// The seed of the key of ML-KEM.
    dz: Wiped<Digest>,
    /// The pair keys with the lower parties and with the higher parties, 32 bytes each.
    lower: Wiped<Vec<u8>>,
    upper: Wiped<Vec<u8>>,
    /// The secrets of the same pairs, 64 bytes each, from which the gates of round 4 come.
    lower_links: Wiped<Vec<u8>>,
    upper_links: Wiped<Vec<u8>>,
    /// The deals of the lower parties.
    deals: Vec<Wiped<Vec<u8>>>,
    /// This party's last entry and signature, which the reply must list unchanged.
    mine: Vec<u8>,
}

/// What a party sends after a reply.
pub enum Next {
    /// The message of the next round.
    Round(Box<KeyGen>, Vec<u8>),
    /// The certification, which ends the run.
    Certified(Vec<u8>),
}

/// The secret of a pair of parties i < j, from the shared key of ML-KEM.
fn pair_secret(key: &Key, view: &Digest, i: Party, j: Party, ct: &[u8]) -> Wiped<Digest> {
    hk(b"pair").part(key).part(view).word(i).word(j).part(ct).secret()
}
/// x under the pad of a pair, which both hides and opens.
fn padded(ps: &Digest, x: &[u8]) -> Wiped<Vec<u8>> {
    let mut out = hk(b"pad").part(ps).stream(x.len());
    xor(&mut out.0, x);
    out
}
fn tag(ps: &Digest, x: &[u8]) -> Digest {
    hk(b"tag").part(ps).part(x).public()
}
fn pair_key(row: &Row, ps: &Digest) -> Wiped<Key> {
    let given: Wiped<Digest> = hk(b"give").part(ps).secret();
    h(row, b"dkg/pairkey").part(&given.0[..]).secret()
}

/// What a party makes for a higher party in round 3: the tag, the private message, the pair key and the pair's
/// secret.
struct Parcel {
    mac: Digest,
    private: Vec<u8>,
    key: Wiped<Key>,
    ps: Wiped<Digest>,
}
/// What a party reads from a private message: whether its tag holds, the deal, the pair key and the pair's secret.
struct Received {
    holds: bool,
    seeds: Wiped<Vec<u8>>,
    key: Wiped<Key>,
    ps: Wiped<Digest>,
}

impl KeyGen {
    fn row(&self) -> &Row {
        &self.run.d.row
    }
    fn draw(&self, name: &[u8]) -> Framed {
        hk(b"draw").part(&self.root.0[..]).part(self.run.view()).part(name)
    }
    fn deal(&self, name: &[u8], x: &[u8]) -> Framed {
        h(self.row(), b"dkg/draw").part(&self.role.0[..]).part(name).part(x)
    }
    fn coin(&self) -> Wiped<Key> {
        self.deal(b"coin", &[0, 0]).secret()
    }
    fn own_root(&self) -> Wiped<Key> {
        self.deal(b"root", &[0, 0]).secret()
    }
    /// The pieces that this party deals.
    fn dealt(&self) -> Vec<Parties> {
        sets::dealt(self.row().t, self.row().n, self.i)
    }
    /// The seed of a piece that this party deals.
    fn dealt_seed(&self, c: Parties) -> Wiped<Key> {
        self.deal(b"seed", &c.to_le_bytes()).secret()
    }
    fn dealt_seeds(&self, list: &[Parties]) -> Wiped<Vec<u8>> {
        let mut out = Wiped::new(Vec::with_capacity(32 * list.len()));
        for m in 0..list.len() {
            out.0.extend_from_slice(&self.dealt_seed(list[m]).0[..]);
        }
        out
    }
    /// The seeds that this party deals to j.
    fn deal_to(&self, j: Party) -> Wiped<Vec<u8>> {
        self.dealt_seeds(&sets::sent(self.row().t, self.row().n, self.i, j))
    }
    fn deal_digest(&self, j: Party) -> Digest {
        self.run.deal_digest(self.i, j, &self.deal_to(j).0)
    }
    /// Appends the digests of the deals to the parties from first on and below end.
    fn put_deal_digests(&self, first: Party, end: Party, out: &mut Vec<u8>) {
        for j in first..end {
            out.extend_from_slice(&self.deal_digest(j));
        }
    }
    /// The entry of round 1.
    fn first_entry(&self) -> Vec<u8> {
        let nonce: Key = self.draw(b"nonce").public();
        let mut out = join(&nonce, &self.run.coin_digest(self.i, &self.coin().0[..]));
        self.put_deal_digests(self.i + 1, self.row().n + 1, &mut out);
        out
    }

    /// Starts a run on a group description, with 32 fresh bytes, and gives the message of round 1: a run number and
    /// digests of the coin and of the deals.
    pub fn start(seed: &Key, description: &[u8], fresh: &Key) -> Result<(Self, Vec<u8>), Abort> {
        ct::wiped!(crate::wipe::STEP, {
            let d = Description::read(description)?;
            let i = d.party_of(seed)?;
            let mut s = Self {
                root: hk(b"run").part(seed).part(&d.pid).part(fresh).secret(),
                run: Transcript::new(d),
                seed: cut(seed, 0),
                i,
                role: Wiped::new([0; 64]),
                dz: Wiped::new([0; 64]),
                lower: Wiped::new(Vec::new()),
                upper: Wiped::new(Vec::new()),
                lower_links: Wiped::new(Vec::new()),
                upper_links: Wiped::new(Vec::new()),
                deals: Vec::new(),
                mine: Vec::new(),
            };
            s.role = s.draw(b"role").secret();
            s.mine = s.first_entry();
            let message = s.mine.clone();
            Ok((s, message))
        })
    }

    /// Round 2: a key of ML-KEM and the coin, signed on the first view.
    fn second(&mut self) -> Result<Vec<u8>, Abort> {
        self.dz = self.draw(b"kem").secret();
        let entry = join(&ext::kem_public(&self.dz.0), &self.coin().0[..]);
        let rnd: Wiped<Key> = self.draw(b"sig").secret();
        let sig = identity_sign(&self.seed.0, b"round", &self.run.signed(self.i, &entry), &rnd.0)?;
        self.mine = join(&entry, &sig);
        Ok(self.mine.clone())
    }

    /// The parcel for party j above this one.
    fn send(&self, j: Party) -> Parcel {
        let ek = &self.run.entry(2, j)[..KEM];
        let coins: Wiped<Key> = self.draw(b"m").word(j).part(ek).secret();
        let (ct, key) = ext::encaps(ek, &coins.0);
        let ps = pair_secret(&key.0, &self.run.views[2], self.i, j, &ct);
        let x = padded(&ps.0, &self.deal_to(j).0);
        Parcel { mac: tag(&ps.0, &x.0), private: join(&ct, &x.0), key: pair_key(self.row(), &ps.0), ps }
    }
    /// The tags, the private messages, the pair keys and the pairs' secrets for the parties from first on and below end.
    fn send_all(&self, first: Party, end: Party) -> (Vec<u8>, Vec<u8>, Secret, Secret) {
        let (mut tags, mut private) = (Vec::new(), Vec::new());
        let mut keys = Wiped::new(Vec::with_capacity(32 * usize::from(end)));
        let mut links = Wiped::new(Vec::with_capacity(64 * usize::from(end)));
        for j in first..end {
            let p = self.send(j);
            tags.extend_from_slice(&p.mac);
            private.extend_from_slice(&p.private);
            keys.0.extend_from_slice(&p.key.0[..]);
            links.0.extend_from_slice(&p.ps.0[..]);
        }
        (tags, private, keys, links)
    }
    fn seed_id(&self, c: Parties) -> Digest {
        share::seed_id(self.row(), &self.dealt_seed(c).0[..], &self.run.sid, c)
    }
    /// The identifiers of the dealt seeds, where keys come from seeds.
    fn seed_ids(&self, dealt: &[Parties]) -> Vec<u8> {
        let mut out = Vec::new();
        for m in 0..dealt.len() {
            out.extend_from_slice(&self.seed_id(dealt[m]));
        }
        out
    }
    /// The identifier of the own key.
    fn own_id(&self) -> Digest {
        let (own, _) = share::root_keys(self.row(), &self.own_root().0[..]);
        share::key_id(self.row(), &own.0, &self.run.sid, self.i, self.i)
    }
    /// The identifier of the own key, then the session key, in the open form.
    fn open_ids(&self) -> Vec<u8> {
        let (_, session) = share::root_keys(self.row(), &self.own_root().0[..]);
        join(&self.own_id(), &ext::identity(&session.0))
    }
    /// The identifier of the pair key with party j above this one.
    fn pair_id(&self, j: Party) -> Digest {
        let key: Wiped<Key> = cut(&self.upper.0, 32 * usize::from(j - self.i - 1));
        share::key_id(self.row(), &key.0, &self.run.sid, self.i, j)
    }
    fn put_pair_ids(&self, first: Party, end: Party, out: &mut Vec<u8>) {
        for j in first..end {
            out.extend_from_slice(&self.pair_id(j));
        }
    }
    /// The identifiers of the own key and of the pair keys with higher parties.
    fn pair_ids(&self) -> Vec<u8> {
        let mut out = self.own_id().to_vec();
        self.put_pair_ids(self.i + 1, self.row().n + 1, &mut out);
        out
    }
    /// The identifiers that round 3 lists.
    fn identifiers(&self) -> Vec<u8> {
        if self.row().suite.seeded() {
            self.seed_ids(&self.dealt())
        } else if self.row().form() == Form::Open {
            self.open_ids()
        } else {
            self.pair_ids()
        }
    }
    /// The seed that opens the images, which is empty if this party deals no piece.
    fn opening(&self) -> Wiped<Vec<u8>> {
        let deals = self.dealt().len().min(1);
        self.deal(b"opening", &self.run.views[2]).stream(48 * deals)
    }
    /// The image of a dealt piece, if its draw is good.
    fn image_of(&self, a: &Matrix, shape: &Shape, c: Parties) -> Option<Wiped<Vec<Poly>>> {
        let e = piece(self.row(), shape, &self.dealt_seed(c).0[..], &self.run.sid, c)?;
        Some(image(a, &e.0))
    }
    /// Appends the images of the dealt pieces, and says whether each draw was good.
    fn put_images(&self, a: &Matrix, shape: &Shape, dealt: &[Parties], out: &mut Vec<u8>) -> bool {
        let mut good = true;
        for m in 0..dealt.len() {
            match self.image_of(a, shape, dealt[m]) {
                Some(w) => put(out, &w.0, 23),
                None => good = false,
            }
        }
        good
    }
    /// 64 zero bytes and the images of the dealt pieces, under a pad (V5).
    fn hidden_images(&self) -> Result<Vec<u8>, Abort> {
        let (row, dealt) = (self.row(), self.dealt());
        let head = 64 * dealt.len().min(1);
        let len = head + row.image_len() * dealt.len();
        let mut out = Wiped::new(Vec::with_capacity(len));
        out.0.resize(head, 0);
        if !self.put_images(&expand_a(&row.level, &self.run.rho), &piece_shape(row), &dealt, &mut out.0) {
            return Err(Abort::Nobody);
        }
        xor(&mut out.0, &self.run.image_pad(self.i, &self.opening().0, len).0);
        Ok(out.0.to_vec())
    }
    /// Round 3: tags, identifiers and hidden images, then the private messages, which lie outside the views.
    fn third(&mut self) -> Result<Vec<u8>, Abort> {
        let (tags, private, keys, links) = self.send_all(self.i + 1, self.row().n + 1);
        self.upper = keys;
        self.upper_links = links;
        let images = self.hidden_images()?;
        let ids = self.identifiers();
        // The list falls short if the seed of the session key gives no key.
        if ids.len() != self.row().ids_len(self.i) {
            return Err(Abort::Nobody);
        }
        self.mine = join(&join(&tags, &ids), &images);
        Ok(join(&self.mine, &private))
    }
    /// The opening under the gates of all higher parties, then the gates for the dealers below this party.
    fn gated_entry(&self) -> Vec<u8> {
        let (mut opening, view) = (self.opening(), &self.run.views[3]);
        add_gates(&self.upper_links.0, view, &mut opening.0);
        join(&opening.0, &list_gates(&self.lower_links.0, dealers_below(self.row(), self.i), view))
    }
    /// Round 4: the seed that opens the images, which is gated where sessions are bound.
    fn fourth(&mut self) -> Vec<u8> {
        self.mine = if self.row().bound { self.gated_entry() } else { self.opening().0.to_vec() };
        self.mine.clone()
    }

    /// Opens the private message of party j below this one, and tests its tag (V6).
    fn receive(&self, j: Party, entry: &[u8], private: &[u8]) -> Received {
        let (ct, x, at) = (&private[..KEM], &private[KEM..], 64 * usize::from(self.i - j - 1));
        let ps = pair_secret(&ext::decaps(&self.dz.0, ct).0, &self.run.views[2], j, self.i, ct);
        let holds = same(&entry[at..at + 64], &tag(&ps.0, x));
        Received { holds, seeds: padded(&ps.0, x), key: pair_key(self.row(), &ps.0), ps }
    }
    /// The least party whose tag fails, or 0, with the deals, pair keys and pairs' secrets of all lower parties.
    fn receive_all(&self, listed: &[Listed], private: &[Vec<u8>]) -> (Party, Vec<Secret>, Secret, Secret) {
        let (mut failed, mut deals) = (0, Vec::new());
        let mut keys = Wiped::new(Vec::with_capacity(32 * private.len()));
        let mut links = Wiped::new(Vec::with_capacity(64 * private.len()));
        for a in 0..private.len() {
            let x = self.receive(a as Party + 1, &listed[a].entry, &private[a]);
            failed = first(failed, a as Party + 1, x.holds);
            keys.0.extend_from_slice(&x.key.0[..]);
            links.0.extend_from_slice(&x.ps.0[..]);
            deals.push(x.seeds);
        }
        (failed, deals, keys, links)
    }
    /// Whether the deal of party j has the digest of round 1 (V6).
    fn opens_deal(&self, j: Party, seeds: &[u8]) -> bool {
        self.run.opens_deal(j, self.i, seeds)
    }
    /// The least party whose deal fails, or 0.
    fn false_deal(&self, deals: &[Wiped<Vec<u8>>]) -> Party {
        let mut failed = 0;
        for a in 0..deals.len() {
            failed = first(failed, a as Party + 1, self.opens_deal(a as Party + 1, &deals[a].0));
        }
        failed
    }
    /// Tests the private messages of round 3, and keeps their deals and pair keys.
    fn take_deals(&mut self, listed: &[Listed], private: &[Vec<u8>]) -> Result<(), Abort> {
        let (failed, deals, keys, links) = self.receive_all(listed, private);
        require(failed)?;
        require(self.false_deal(&deals))?;
        self.deals = deals;
        self.lower = keys;
        self.lower_links = links;
        Ok(())
    }
    fn received_len(&self, j: Party) -> usize {
        private_len(self.row(), j, self.i)
    }
    /// Appends the lengths of the private messages from the parties below end.
    fn put_received_lens(&self, end: Party, lens: &mut Vec<usize>) {
        for j in 1..end {
            lens.push(self.received_len(j));
        }
    }
    /// One more than the number of parties whose private messages the reply holds.
    fn senders(&self) -> Party {
        if self.run.round == 3 { self.i } else { 1 }
    }
    /// The parts of a reply: the entry of each party with its signature, then the private messages.
    fn read_reply(&self, b: &[u8]) -> Result<Vec<Vec<u8>>, Abort> {
        let mut lens = self.run.listed_lens(self.row().n + 1);
        self.put_received_lens(self.senders(), &mut lens);
        split(b, &lens, Abort::Coordinator)
    }
    /// Reads the reply, runs the tests and closes the round (V2 to V4, V6, V7).
    fn take(&mut self, b: &[u8]) -> Result<(), Abort> {
        let parts = self.read_reply(b)?;
        if !same(&parts[usize::from(self.i) - 1], &self.mine) {
            return Err(Abort::Coordinator);
        }
        let n = usize::from(self.row().n);
        let listed = self.run.all_listed(&parts[..n]);
        if self.run.round == 3 {
            self.take_deals(&listed, &parts[n..])?;
        }
        self.run.close(listed)
    }

    /// The seed of a held piece, which this party or a lower one dealt.
    fn held_seed(&self, c: Parties) -> Wiped<Key> {
        let j = sets::dealer(c);
        if j == self.i {
            return self.dealt_seed(c);
        }
        let at = sets::index(&sets::sent(self.row().t, self.row().n, j, self.i), c);
        cut(&self.deals[usize::from(j) - 1].0, 32 * at)
    }
    fn put_held_seeds(&self, held: &[Parties], out: &mut Vec<u8>) {
        for m in 0..held.len() {
            out.extend_from_slice(&self.held_seed(held[m]).0[..]);
        }
    }
    /// Appends the root and the pair keys, as far as the form has them.
    fn put_keys(&self, out: &mut Vec<u8>) {
        let keys = self.row().keys();
        if keys > 0 {
            out.extend_from_slice(&self.own_root().0[..]);
        }
        if keys > 1 {
            out.extend_from_slice(&self.lower.0);
            out.extend_from_slice(&self.upper.0);
        }
    }
    /// The secret in the box: the keys, then the held seeds.
    fn secret(&self) -> Wiped<Vec<u8>> {
        let row = self.row();
        let mut out = Wiped::new(Vec::with_capacity(row.secret_len()));
        self.put_keys(&mut out.0);
        self.put_held_seeds(&sets::held(row.t, row.n, self.i), &mut out.0);
        out
    }
    /// The box, which must open and load, and the signature on it.
    fn certify(&self) -> Result<Vec<u8>, Abort> {
        let g = Group::new(&self.run.d, self.run.view(), &self.run.public)?;
        let boxed = share::close_box(&self.seed.0, &g.gid, self.i, &self.secret().0);
        share::load(&g, self.i, &share::open_box(&self.seed.0, &g.gid, self.i, &boxed)?.0)?;
        let rnd: Wiped<Key> = self.draw(b"sig").secret();
        let sig = identity_sign(&self.seed.0, b"certify", &certified(&g.gid, self.i, &boxed), &rnd.0)?;
        Ok(join(&boxed, &sig))
    }
    /// The message of the round that has opened, from 2 to 4.
    fn message(&mut self) -> Result<Vec<u8>, Abort> {
        match self.run.round {
            2 => self.second(),
            3 => self.third(),
            _ => Ok(self.fourth()),
        }
    }

    /// Takes the coordinator's reply, and gives the next message. An abort names another party only for a false entry
    /// under its signature (V4).
    pub fn reply(mut self, b: &[u8]) -> Result<Next, Abort> {
        ct::wiped!(crate::wipe::DEEP, {
            self.take(b)?;
            if self.run.round > 4 {
                return Ok(Next::Certified(self.certify()?));
            }
            let message = self.message()?;
            Ok(Next::Round(Box::new(self), message))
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
    fn sent_len(&self, j: Party, l: Party) -> usize {
        private_len(&self.run.d.row, j, l)
    }
    /// Appends the lengths of the private messages of party j to the parties above it and below end.
    fn put_sent_lens(&self, j: Party, end: Party, lens: &mut Vec<usize>) {
        for l in j + 1..end {
            lens.push(self.sent_len(j, l));
        }
    }
    /// One more than the last party to which party j sends a private message.
    fn receivers(&self, j: Party) -> Party {
        if self.run.round == 3 { self.run.d.row.n + 1 } else { j + 1 }
    }
    /// The parts of the message of party j: its entry with its signature, then its private messages.
    fn read(&self, j: Party, b: &[u8]) -> Result<Vec<Vec<u8>>, Abort> {
        let mut lens = Vec::new();
        lens.push(self.run.listed_len(j));
        self.put_sent_lens(j, self.receivers(j), &mut lens);
        split(b, &lens, Abort::Nobody)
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
    /// The replies to the messages of a round, one for each party in order. An abort names a party only for a false
    /// entry under its signature (V4).
    pub fn round(&mut self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        if messages.len() != usize::from(self.run.d.row.n) || self.run.round > 4 {
            return Err(Abort::Refused);
        }
        let (failed, parts) = self.read_all(messages);
        require(failed)?;
        let public = heads(&parts);
        let out = replies(&concat(&public), &parts, usize::from(self.run.round == 3));
        let listed = self.run.all_listed(&public);
        self.run.close(listed)?;
        Ok(out)
    }
    /// Whether c is a box with party j's signature on it.
    fn certifies(&self, gid: &Digest, j: Party, c: &[u8]) -> bool {
        let (d, len) = (&self.run.d, self.run.d.row.secret_len() + 64);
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
    /// The recovery data, from the certifications of all parties.
    pub fn finish(self, certifications: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        let d = &self.run.d;
        if certifications.len() != usize::from(d.row.n) || self.run.round != 5 {
            return Err(Abort::Refused);
        }
        let gid = crate::group::key_name(&d.pid, self.run.view(), &self.run.public);
        require(self.uncertified(&gid, certifications))?;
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

#[cfg(test)]
mod tests;

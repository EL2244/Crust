//! Key generation: the eight rounds of rime-wider through an untrusted coordinator, without its public fraction of the
//! key, with a mark before each entry, a sampled check on all rests where the row has one, and a store that is written
//! before the certification leaves.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Party;
use crate::ext;
use crate::ext::KEM;
use crate::frame::h;
use crate::group::Group;
use crate::group::matrix;
use crate::pack::digest_at;
use crate::pack::join;
use crate::pieces::check::Sampled;
use crate::pieces::check::Tally;
use crate::pieces::describe::CONTEXT;
use crate::pieces::describe::Description;
use crate::pieces::family;
use crate::pieces::family::place_in;
use crate::pieces::labels;
use crate::pieces::load::close_box;
use crate::pieces::ramp;
use crate::pieces::record;
use crate::pieces::sets;
use crate::pieces::shares;
use crate::pieces::shares::Shares;
use crate::pieces::transcript::Entry;
use crate::pieces::transcript::Transcript;
use crate::pieces::transcript::concat;
use crate::pieces::transcript::image_len;
use crate::wipe::DEEP;
use crate::wipe::STEP;
use crate::wipe::Wiped;
use crate::wipe::cut;
use crate::wipe::same;
use crate::wipe::xor;
use mldsa::Matrix;
use mldsa::Poly;
use mldsa::SignedPoly;
use mldsa::ring;

/// One party's run of key generation. It lives in memory, and each step uses it up, but for a reply that fails (V2),
/// which gives it back. It holds the lasting seed, so the host drops it if it has not ended at a set time.
pub struct KeyGen {
    run: Transcript,
    seed: Wiped<[u8; 64]>,
    i: Party,
    /// The specification's run, from which all draws come.
    root: Wiped<Digest>,
    /// The shared keys of the own encapsulations, and then the pair keys, each at place j - 1.
    pairs: Wiped<Vec<u8>>,
    /// The places of the held pieces, and their seeds.
    held: Vec<usize>,
    seeds: Wiped<Vec<u8>>,
    /// The masked image with its fresh bytes, which is secret until round 7.
    opening: Wiped<Vec<u8>>,
    /// The body of the last entry, which the reply must list unchanged. It is secret until the entry leaves.
    mine: Wiped<Vec<u8>>,
    /// The first 64 bytes of the body of round 1.
    pledge: Digest,
    /// The digest of what waits in memory for the next step.
    guard: Wiped<Key>,
}

/// An entry of the rounds 1 to 7, which may leave only after its mark has reached the disk (S8).
pub struct Pending {
    run: KeyGen,
    message: Wiped<Vec<u8>>,
}
impl Pending {
    /// A digest of the run and the round. In one act, the caller drops this value if the digest stands on its disk,
    /// and else writes it there for good.
    pub fn mark(&self) -> Digest {
        self.run.mark()
    }
    /// The run and its entry, on the caller's word that the mark was new and is on the disk.
    pub fn release(self) -> (KeyGen, Vec<u8>) {
        let message = self.message.0.to_vec();
        (self.run, message)
    }
}

/// What follows a reply.
pub enum Next {
    /// The entry of the next round.
    Round(Box<Pending>),
    /// The sample of the key check, which must run before the entry of round 8.
    Check(Box<Search>),
    /// The certification, on a row with no key check.
    Certified(Box<Certified>),
    /// The reply fails (V2). The run comes back as it was, with a reason that names nobody, and waits for another reply.
    /// The host drops it at the time that it set before the run, since it holds the lasting seed and other secrets.
    Back(Box<KeyGen>, Abort),
}

/// A run that waits for the sample of its key check.
pub struct Search {
    run: KeyGen,
    g: Box<Group>,
    sampled: Sampled,
    drawn: Wiped<Digest>,
}

/// The certification, with what must reach the disk before it leaves.
pub struct Certified {
    gid: Digest,
    mark: Digest,
    store: Wiped<Vec<u8>>,
    message: Wiped<Vec<u8>>,
}
impl Certified {
    /// The key's digest gid, which names the store together with the party's number.
    pub fn gid(&self) -> &Digest {
        &self.gid
    }
    /// The mark of round 8, which the caller tests and writes as in each round, before all else (S8).
    pub fn mark(&self) -> &Digest {
        &self.mark
    }
    /// The store, which is secret and is written beside the description, after the mark.
    pub fn store(&self) -> &[u8] {
        &self.store.0
    }
    /// The entry of round 8, on the caller's word that the mark was new, and that mark and store are on the disk.
    pub fn release(self) -> Vec<u8> {
        self.message.0.to_vec()
    }
}

/// The integer of five bytes from place at on.
#[inline(always)]
fn half(b: &[u8], at: usize) -> u64 {
    let low = u64::from(b[at]) | (u64::from(b[at + 1]) << 8) | (u64::from(b[at + 2]) << 16);
    low | (u64::from(b[at + 3]) << 24) | (u64::from(b[at + 4]) << 32)
}
/// Adds values of ten bytes mod q, or subtracts them.
fn add_mask(b: &[u8], up: bool, z: &mut [Poly]) {
    for p in 0..256 * z.len() {
        let high = u64::from(ring::reduce(half(b, 10 * p + 5)));
        let m = ring::reduce(half(b, 10 * p).wrapping_add(high.wrapping_mul((1 << 40) % 8_380_417)));
        let x = z[p / 256][p % 256];
        z[p / 256][p % 256] = if up { ring::add(x, m) } else { ring::sub(x, m) };
    }
}
/// The image mod q of a vector with coefficients below q in size.
fn image(a: &Matrix, x: &[SignedPoly]) -> Wiped<Vec<Poly>> {
    let (mut s, mut t) = (Wiped::new(vec![[0u32; 256]; x.len()]), Wiped::new(vec![[0u32; 256]; a.k]));
    for l in 0..x.len() {
        s.0[l] = ring::lifted(&x[l]);
    }
    a.times(&s.0[..a.l], &mut t.0);
    for l in 0..a.k {
        ring::add_assign(&mut t.0[l], &s.0[a.l + l]);
    }
    t
}
fn put_image(t: &[Poly], out: &mut [u8]) {
    for l in 0..t.len() {
        mldsa::encode::pack(&t[l], 23, out, 736 * l);
    }
}
impl KeyGen {
    fn draw(&self, name: &[u8], x: u64) -> Wiped<Key> {
        cut(&ramp::draw(&self.root.0, name, x, 32).0, 0)
    }
    fn pair(&self, j: Party) -> Wiped<Key> {
        cut(&self.pairs.0, 32 * (usize::from(j) - 1))
    }
    fn deals(&self, a: usize) -> bool {
        family::least(self.run.holders[self.held[a]]) == self.i
    }
    /// The entry of the open round. Its timing may show the body, and its bytes are wiped unless they are released.
    fn entry(&mut self, body: Vec<u8>) -> Result<Wiped<Vec<u8>>, Abort> {
        ct::open_slice(&body);
        self.mine = Wiped::new(body);
        let (run, id) = (&self.run, ramp::sub_seed(&self.seed.0, b"identity"));
        let signed = labels::entry(&run.d.did, run.over(), run.round, self.i, &self.mine.0);
        match ext::sign(&id.0, CONTEXT, &signed, &self.draw(b"sig", u64::from(run.round)).0) {
            Some(sig) => {
                let sig = Wiped::new(sig);
                Ok(Wiped::new(join(&self.mine.0, &sig.0)))
            }
            None => Err(Abort::Nobody),
        }
    }
    fn draw_seeds(&mut self) {
        for a in 0..self.held.len() {
            if self.deals(a) {
                let x = self.draw(b"seed", self.held[a] as u64);
                self.seeds.0[32 * a..32 * a + 32].copy_from_slice(&x.0[..]);
            }
        }
    }
    /// Encapsulates to each other party, keeps the shared keys and gives the ciphertexts.
    fn encapsulate(&mut self) -> Vec<u8> {
        let mut cts = Vec::new();
        for j in 1..self.run.d.n() + 1 {
            if j != self.i {
                let (ct, key) = ext::encaps(self.run.d.kem(j), &self.draw(b"kem-coins", u64::from(j)).0);
                let at = 32 * (usize::from(j) - 1);
                self.pairs.0[at..at + 32].copy_from_slice(&key.0[..]);
                cts.extend_from_slice(&ct);
            }
        }
        cts
    }

    /// Starts a run on a group description, with 32 fresh bytes that are not zero, and holds the entry of round 1. The
    /// host counts the runs on a description and bounds them. A seed with no place in the description is a fault.
    pub fn start(seed: &[u8; 64], description: &[u8], fresh: &Key) -> Result<Pending, Abort> {
        ct::wiped!(STEP, {
            let d = Description::read(description)?;
            let i = d.party_of(seed)?;
            if same(fresh, &[0; 32]) {
                return Err(Abort::Refused);
            }
            let run = Transcript::new(d);
            let held = sets::holding(&run.holders, sets::one(i));
            let mut s = Self {
                seed: cut(seed, 0),
                i,
                root: ramp::run(seed, &run.d.did, fresh),
                pairs: Wiped::new(vec![0; 32 * run.d.row.n]),
                seeds: Wiped::new(vec![0; 32 * held.len()]),
                held,
                opening: Wiped::new(Vec::new()),
                mine: Wiped::new(Vec::new()),
                pledge: [0; 64],
                guard: Wiped::new([0; 32]),
                run,
            };
            s.draw_seeds();
            let cts = s.encapsulate();
            ct::open_slice(&cts);
            let pledge = ramp::coin_commitment(&s.run.d.did, i, &cts, &s.draw(b"coin", 0).0[..]);
            let message = s.entry(join(&pledge, &cts))?;
            s.pledge = digest_at(&s.mine.0, 0);
            s.guard = s.waiting();
            Ok(Pending { run: s, message })
        })
    }

    /// The mark of the round whose entry is in hand (S8). The pledge reads the party's number.
    fn mark(&self) -> Digest {
        h(b"mark").part(&self.pledge).part(&[self.run.round]).public()
    }
    /// The holder sets and the places of the held pieces, in eight bytes each.
    fn lists(&self) -> Vec<u8> {
        let mut out = Vec::new();
        for a in 0..self.run.holders.len() {
            out.extend_from_slice(&self.run.holders[a].to_le_bytes());
        }
        for a in 0..self.held.len() {
            out.extend_from_slice(&(self.held[a] as u64).to_le_bytes());
        }
        out
    }
    /// A digest of the lasting seed, the number, the round, the pledge, did, the views, the salt, rho, the row, both lists,
    /// the keys of pairs and the seeds.
    fn waiting(&self) -> Wiped<Key> {
        let x = h(b"guard").part(&self.seed.0[..]).word(self.i).part(&[self.run.round]).part(&self.pledge);
        let x = x.part(&self.run.d.did).part(&self.run.view).part(&self.run.first).part(&self.run.fourth);
        let x = x.part(&self.run.salt).part(&self.run.rho).part(&self.run.d.row.record());
        x.part(&self.lists()).part(&self.pairs.0).part(&self.seeds.0).secret()
    }
    /// The guard must come out as the last step took it. Else it is a fault.
    fn guarded(&self) -> Result<(), Abort> {
        if same(&self.waiting().0[..], &self.guard.0[..]) { Ok(()) } else { Err(Abort::Fault) }
    }

    /// The key of the pair with j, from the own shared key and the ciphertext of j.
    fn pair_key(&self, dz: &Digest, j: Party, body: &[u8]) -> Wiped<Key> {
        let at = 64 + KEM * (usize::from(self.i) - 1 - usize::from(j < self.i));
        let (theirs, ours, run) = (ext::decaps(dz, &body[at..at + KEM]), self.pair(j), &self.run);
        if self.i < j {
            labels::pair(&run.d.did, &run.first, self.i, j, &ours.0, &theirs.0)
        } else {
            labels::pair(&run.d.did, &run.first, j, self.i, &theirs.0, &ours.0)
        }
    }
    fn take_pairs(&mut self, entries: &[Entry]) {
        let dz = ramp::sub_seed64(&self.seed.0, b"kem");
        for j in 1..self.run.d.n() + 1 {
            if j != self.i {
                let (key, at) =
                    (self.pair_key(&dz.0, j, &entries[usize::from(j) - 1].body), usize::from(j) - 1);
                self.pairs.0[32 * at..32 * at + 32].copy_from_slice(&key.0[..]);
            }
        }
    }
    /// Appends the sealed seeds for party l.
    fn seal_for(&self, l: Party, out: &mut Vec<u8>) {
        let (places, key) = (family::dealt(&self.run.holders, self.i, l), self.pair(l));
        for a in 0..places.len() {
            let (mut x, at) = (ramp::seal(&key.0, places[a]), 32 * place_in(&self.held, places[a]));
            xor(&mut x.0[..], &self.seeds.0[at..at + 32]);
            out.extend_from_slice(&x.0[..]);
        }
    }
    /// Round 2: the pair keys, and the dealt seeds under them.
    fn second(&mut self, entries: &[Entry]) -> Vec<u8> {
        self.take_pairs(entries);
        let mut out = Vec::with_capacity(32 * self.run.sent(self.i));
        for l in 1..self.run.d.n() + 1 {
            self.seal_for(l, &mut out);
        }
        out
    }
    /// Takes the seeds that j deals to this party.
    fn unseal_from(&mut self, j: Party, body: &[u8]) {
        let (places, key) = (family::dealt(&self.run.holders, j, self.i), self.pair(j));
        let from = self.run.sent_below(j, self.i);
        for a in 0..places.len() {
            let (mut x, at) = (ramp::seal(&key.0, places[a]), 32 * place_in(&self.held, places[a]));
            xor(&mut x.0[..], &body[32 * (from + a)..32 * (from + a + 1)]);
            self.seeds.0[at..at + 32].copy_from_slice(&x.0[..]);
        }
    }
    fn digests(&self) -> Vec<u8> {
        let (run, mut out) = (&self.run, Vec::with_capacity(64 * self.held.len()));
        for a in 0..self.held.len() {
            let seed = &self.seeds.0[32 * a..32 * a + 32];
            out.extend_from_slice(&labels::seed_digest(&run.d.did, &run.first, self.held[a], seed));
        }
        out
    }
    /// Round 3: the digest of each held seed.
    fn third(&mut self, entries: &[Entry]) -> Vec<u8> {
        for j in 1..self.i {
            self.unseal_from(j, &entries[usize::from(j) - 1].body);
        }
        self.digests()
    }
    /// Whether l lists the own digest for each piece that both hold.
    fn agrees(&self, l: Party, own: &[u8], theirs: &[u8]) -> bool {
        let (held, mut fine) = (sets::holding(&self.run.holders, sets::one(l)), true);
        for a in 0..self.held.len() {
            if sets::has(self.run.holders[self.held[a]], l) {
                let at = 64 * place_in(&held, self.held[a]);
                fine &= same(&own[64 * a..64 * a + 64], &theirs[at..at + 64]);
            }
        }
        fine
    }
    fn all_agree(&self, entries: &[Entry]) -> bool {
        let mut fine = true;
        for a in 0..entries.len() {
            fine &= self.agrees(a as Party + 1, &entries[usize::from(self.i) - 1].body, &entries[a].body);
        }
        fine
    }
    /// Round 4: the coin, if all holders list the same digests (V3).
    fn fourth(&self, entries: &[Entry]) -> Result<Vec<u8>, Abort> {
        if self.all_agree(entries) { Ok(self.draw(b"coin", 0).0.to_vec()) } else { Err(Abort::Nobody) }
    }
    /// Adds the whole parts of the dealt pieces, and says whether all draws are good.
    fn add_dealt(&self, sum: &mut [SignedPoly]) -> bool {
        let row = &self.run.d.row;
        let (shape, mut good) = (shares::piece_shape(row), true);
        let mut x = Wiped::new(vec![[0i32; 256]; sum.len()]);
        for a in 0..self.held.len() {
            if self.deals(a) {
                let seed = &self.seeds.0[32 * a..32 * a + 32];
                good &= shares::piece(row, &shape, seed, &self.run.salt, self.held[a], &mut x.0);
                shares::add_whole(sum, &x.0);
            }
        }
        good
    }
    fn add_masks(&self, t: &mut [Poly]) {
        for j in 1..self.run.d.n() + 1 {
            if j != self.i {
                let mask = ramp::keygen_mask(&self.pair(j).0, &self.run.salt, 2560 * t.len());
                add_mask(&mask.0, self.i < j, t);
            }
        }
    }
    /// Round 5: the commitment to the masked image. A failed draw is a fault.
    fn fifth(&mut self) -> Result<Vec<u8>, Abort> {
        let (len, mut sigma) =
            (image_len(&self.run.d.row), Wiped::new(vec![[0i32; 256]; self.run.d.row.both()]));
        if !self.add_dealt(&mut sigma.0) {
            return Err(Abort::Fault);
        }
        let a = matrix(self.run.d.row.set, &self.run.rho)?;
        let mut t = image(&a, &sigma.0);
        self.add_masks(&mut t.0);
        let mut opening = Wiped::new(vec![0; len + 32]);
        put_image(&t.0, &mut opening.0);
        opening.0[len..].copy_from_slice(&self.draw(b"commit-fresh", 0).0[..]);
        self.opening = opening;
        Ok(ramp::contribution(&self.run.d.did, &self.run.fourth, self.i, &self.opening.0).to_vec())
    }
    /// The body of the open round, from 2 to 7.
    fn body(&mut self, entries: &[Entry]) -> Result<Vec<u8>, Abort> {
        match self.run.round {
            2 => Ok(self.second(entries)),
            3 => Ok(self.third(entries)),
            4 => self.fourth(entries),
            5 => self.fifth(),
            6 => Ok(Vec::new()),
            _ => Ok(self.opening.0.to_vec()),
        }
    }
    /// The store and the entry of round 8.
    fn certify(mut self, g: &Group, drawn: &Digest) -> Result<Certified, Abort> {
        let boxed = close_box(&self.seed.0, self.i, g, &self.run.first, &self.seeds.0);
        let secret = Wiped::new(join(&boxed.0, drawn));
        let store = Wiped::new(join(&join(&self.run.record, &self.run.first), &secret.0));
        let mark = self.mark();
        let message = self.entry(Vec::new())?;
        Ok(Certified { gid: g.gid, mark, store, message })
    }
    /// Round 8: the group and all draws, then the certification or, on a row with a check, all rests of this party.
    fn eighth(self) -> Result<Next, Abort> {
        let g = record::read(&self.run.d, &self.run.record)?;
        let (shares, drawn) = Shares::new(&g, &self.run.salt, self.i, &self.seed.0, &self.seeds.0)?;
        if g.row.nc == 0 {
            return Ok(Next::Certified(Box::new(self.certify(&g, &drawn.0)?)));
        }
        let sampled = Sampled::new(&g.row, &g.gid, self.i, &shares);
        Ok(Next::Check(Box::new(Search { run: self, g, sampled, drawn })))
    }

    /// (V2): the entries of a reply, if its length, the own body and all signatures hold. These tests read public values
    /// alone. A failure names nobody, since the reply or an entry in it can belong to another round or run.
    fn heard(&self, b: &[u8]) -> Result<Vec<Entry>, Abort> {
        let entries = self.run.entries(b)?;
        let own = same(&entries[usize::from(self.i) - 1].body, &self.mine.0);
        if own && self.run.signed(&entries) { Ok(entries) } else { Err(Abort::Nobody) }
    }
    /// (V4) and (V5) on the own body. A failure is a fault, since each earlier reply held the own body.
    fn sound(&self) -> Result<(), Abort> {
        if self.run.passes(self.i, &self.mine.0) { Ok(()) } else { Err(Abort::Fault) }
    }
    /// Bytes of the reply that the run waits for. A host drops other bytes before reply, whose guard reads all lists.
    /// This call tests no guard, so the host calls reply once before it gives a run up, and a fault shows.
    pub fn reply_len(&self) -> usize {
        self.run.total_len()
    }
    /// Takes the coordinator's reply, and gives what follows. An error ends the run. The guard and the kept own coin
    /// or opening are tested before the reply is read, and a new coin or opening before it leaves.
    pub fn reply(mut self, b: &[u8]) -> Result<Next, Abort> {
        ct::wiped!(DEEP, {
            self.guarded()?;
            self.sound()?;
            let entries = match self.heard(b) {
                Ok(x) => x,
                Err(why) => return Ok(Next::Back(Box::new(self), why)),
            };
            self.run.close(b, &entries)?;
            if self.run.round == 8 {
                self.guard = self.waiting();
                return self.eighth();
            }
            let body = self.body(&entries)?;
            let message = self.entry(body)?;
            self.sound()?;
            self.guard = self.waiting();
            Ok(Next::Round(Box::new(Pending { run: self, message })))
        })
    }
}

impl Search {
    /// The number of samples that the parts must cover.
    pub fn samples(&self) -> u64 {
        self.g.row.nc
    }
    /// The hits of the samples from number from on and below to, cut to the row's number. Parts may run side by side.
    pub fn part(&self, from: u64, to: u64) -> Tally {
        ct::wiped!(STEP, {
            let to = to.min(self.samples());
            self.sampled.part(&self.g.tables, from.min(to), to)
        })
    }
    /// Takes the tallies of all parts in order, and gives the certification if the check passes (V7). It ends the run
    /// unless the tallies cover each sample of this check once. A failed guard is a fault.
    pub fn finish(self, tallies: Vec<Tally>) -> Result<Certified, Abort> {
        ct::wiped!(DEEP, {
            self.run.guarded()?;
            if !self.sampled.tiled(&tallies) {
                return Err(Abort::Refused);
            }
            if !ct::open(self.sampled.passes(&tallies)) {
                return Err(Abort::Check);
            }
            self.run.certify(&self.g, &self.drawn.0)
        })
    }
}

/// The coordinator of key generation. It holds no secret, and parties test all that it relays.
pub struct Relay {
    run: Transcript,
}
/// What a finished run makes public.
pub struct Published {
    /// The record.
    pub record: Vec<u8>,
    /// The view of round 1.
    pub first: Digest,
    /// The N signatures of round 8, which each party needs for Load.
    pub signatures: Vec<u8>,
}

impl Relay {
    /// A coordinator for a group description.
    pub fn new(description: &[u8]) -> Result<Self, Abort> {
        Ok(Self { run: Transcript::new(Description::read(description)?) })
    }
    /// Whether an entry has the length and the signature of party j in the open round. A host drops an entry that does
    /// not, which can be a late one, and waits on. In round 1 an entry of another run on the description passes.
    pub fn takes(&self, j: Party, entry: &[u8]) -> bool {
        j >= 1 && j <= self.run.d.n() && self.run.fits(j, entry)
    }
    fn takes_all(&self, messages: &[Vec<u8>]) -> bool {
        let mut fine = true;
        for a in 0..messages.len() {
            fine = fine && self.takes(a as Party + 1, &messages[a]);
        }
        fine
    }
    /// The entries of the open round, one after the other. A false length or signature names nobody.
    fn joined(&self, messages: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        if messages.len() != self.run.d.row.n {
            return Err(Abort::Refused);
        }
        if self.takes_all(messages) { Ok(concat(messages)) } else { Err(Abort::Nobody) }
    }
    /// The reply to the entries of one of the rounds 1 to 7, which is the same for all parties. A refusal changes
    /// nothing, and it names a party only for a signed coin or opening that fails its test.
    pub fn round(&mut self, messages: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        if self.run.round > 7 {
            return Err(Abort::Refused);
        }
        let all = self.joined(messages)?;
        let entries = self.run.entries(&all)?;
        self.run.close(&all, &entries)?;
        Ok(all)
    }
    /// The public data of the key, from the entries of round 8. After a refusal it takes another list.
    pub fn finish(&self, messages: &[Vec<u8>]) -> Result<Published, Abort> {
        if self.run.round != 8 {
            return Err(Abort::Refused);
        }
        let signatures = self.joined(messages)?;
        Ok(Published { record: self.run.record.to_vec(), first: self.run.first, signatures })
    }
}

#[cfg(feature = "trial-rows")]
pub(crate) mod probe;

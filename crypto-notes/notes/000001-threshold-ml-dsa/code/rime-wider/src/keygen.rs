//! Key generation with no dealer, in the steps of the proof (proofs/rime-wider.md, section 4.2). Every entry of a run is
//! signed under its sender's identity key over the view so far, and the coordinator relays every entry to every party,
//! so that all that a party sees lies in the views that the parties echo.
//!
//! 1. Pair keys and coins: each party encapsulates to every other party and commits to a coin.
//! 2. Seeds: the least holder of each holder set deals its seed to the other holders, each under their pair key.
//! 3. Digests: each party lists the digest of each seed that it holds; the holders of a piece compare them.
//! 4. Coins: each party opens its coin; the coins fix the salt and the seed of the matrix.
//! 5. Commitments: each party sends two masked contributions under a pad, the fraction and the image of the sum of the
//!    pieces that it deals, under pair masks that cancel in the sums, and commits to the seed of the pad.
//! 6. Echo: each party signs its view of steps 1 to 5; it goes on only if every echo verifies on its own view.
//! 7. Openings: each party sends the seed of its pad; the sums give the fraction phi and the key's image.
//! 8. Checks: each party loads its share and runs the key check on every signer set that holds it, then signs the
//!    key's identifier. The key stands once all N identifiers verify.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::Party;
use crate::ext;
use crate::ext::KEM;
use crate::family;
use crate::group;
use crate::group::Group;
use crate::group::power;
use crate::group::record;
use crate::hash;
use crate::labels;
use crate::pack;
use crate::padded;
use crate::params::K;
use crate::params::L;
use crate::params::Row;
use crate::party::Signer;
use crate::piece;
use crate::piece::Long;
use crate::piece::zero_long;
use crate::sets;
use crate::share::SIZE;
use crate::wipe::Wiped;
use crate::wipe::cut;
use crate::wipe::same;
use crate::wipe::xor;
use mldsa::Poly;
use mldsa::ring;

pub(crate) mod bound;

/// Bytes of an identity key of ML-DSA-87 and of a signature under it.
pub(crate) const IDENTITY: usize = 2592;
pub(crate) const SIGNATURE: usize = 4627;
/// Bytes of one party's entry in a description: its identity key, then its encapsulation key.
const ENROLMENT: usize = IDENTITY + KEM;
/// Bytes of the name of a row and the digest of its numbers, with which a description begins.
const NAME: usize = 5 + 64;
/// Bytes of a masked image, at 23 bits a coefficient.
const IMAGE: usize = 736 * K;
/// Bytes of a seed's digest in step 3, long enough that no dealer can find two seeds with one digest.
const SEED_DIGEST: usize = 64;

/// The identity key and the encapsulation key of a party's 64-byte seed, which the group's description lists.
pub fn enrol(seed: &[u8; 64]) -> Vec<u8> {
    ct::wiped!(crate::STACK, {
        let mut out = Vec::with_capacity(ENROLMENT);
        out.extend_from_slice(&Wiped::new(ext::identity(&hash::sub_seed(seed, b"identity").0)).0);
        out.extend_from_slice(&Wiped::new(ext::kem_public(&hash::sub_seed64(seed, b"kem").0)).0);
        out
    })
}

/// A group description: the name of the row and the digest of its numbers, then each party's enrolment in order. The
/// parties must agree on it over a channel that they trust. It is refused unless its keys are valid and distinct.
pub fn describe(row: &Row, enrolments: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
    if enrolments.len() != row.parties() {
        return Err(Abort::Refused);
    }
    let misfit = misfit(enrolments);
    if misfit != 0 {
        return Err(Abort::Party(misfit));
    }
    let mut out = row.name().to_vec();
    out.extend_from_slice(&row.digest());
    for j in 0..enrolments.len() {
        out.extend_from_slice(&enrolments[j]);
    }
    Setup::keys(&out)?;
    Ok(out)
}

/// The first party whose enrolment has another length, or 0.
fn misfit(enrolments: &[Vec<u8>]) -> Party {
    let mut first = 0;
    for j in 0..enrolments.len() {
        if first == 0 && enrolments[j].len() != ENROLMENT {
            first = j as Party + 1;
        }
    }
    first
}

/// Whether the enrolment at place j of a description repeats the identity key or the encapsulation key of one before
/// it: a place that repeats another's key could take its signatures or its seeds.
fn repeats(description: &[u8], j: usize) -> bool {
    let (at, mut found) = (NAME + ENROLMENT * j, false);
    for k in 0..j {
        let other = NAME + ENROLMENT * k;
        found |= description[at..at + IDENTITY] == description[other..other + IDENTITY];
        found |=
            description[at + IDENTITY..at + ENROLMENT] == description[other + IDENTITY..other + ENROLMENT];
    }
    found
}

/// The test of the enrolment at place j. Either of two places with one key may have copied the other, so a repeat
/// names nobody.
fn enrolled(description: &[u8], j: usize) -> Result<(), Abort> {
    let at = NAME + ENROLMENT * j;
    if !ext::kem_valid(&description[at + IDENTITY..at + ENROLMENT]) {
        return Err(Abort::Party(j as Party + 1));
    }
    if repeats(description, j) { Err(Abort::Nobody) } else { Ok(()) }
}

/// The tests of all n enrolments, up to the first that fails.
fn all_enrolled(description: &[u8], n: usize) -> Result<(), Abort> {
    let mut out = Ok(());
    for j in 0..n {
        if out.is_ok() {
            out = enrolled(description, j);
        }
    }
    out
}

/// The place among j's held pieces of each piece of the family, or u32::MAX.
fn places_of(holders: &[Parties], j: Party) -> Vec<u32> {
    let (mut place, mut count) = (vec![u32::MAX; holders.len()], 0u32);
    for m in 0..holders.len() {
        if sets::has(holders[m], j) {
            place[m] = count;
            count += 1;
        }
    }
    place
}

/// These places for each of n parties.
fn all_places(holders: &[Parties], n: u16) -> Vec<Vec<u32>> {
    let mut places = Vec::new();
    for j in 1..n + 1 {
        places.push(places_of(holders, j));
    }
    places
}

/// What a description fixes.
struct Setup {
    row: Row,
    did: Digest,
    description: Vec<u8>,
    holders: Vec<Parties>,
    /// For each party, the place among its held pieces of each piece of the family, or u32::MAX.
    places: Vec<Vec<u32>>,
    /// For each party, the count of the seeds that it sends in round 2, and of the pieces that it holds.
    counts: Vec<(usize, usize)>,
}

impl Setup {
    fn read(description: &[u8]) -> Result<Setup, Abort> {
        Ok(Setup::keys(description)?.listed())
    }
    /// The row, the keys and the digest alone. The three lists stay empty, since a test of signatures reads none.
    fn keys(description: &[u8]) -> Result<Setup, Abort> {
        if description.len() < NAME {
            return Err(Abort::Malformed);
        }
        let row = match Row::named(&description[..5]) {
            Some(row) => row,
            None => return Err(Abort::Malformed),
        };
        // Parties whose builds hold another row under the same name refuse here, before any value of theirs shows.
        if description[5..NAME] != row.digest()[..] {
            return Err(Abort::Refused);
        }
        if description.len() != NAME + ENROLMENT * row.parties() {
            return Err(Abort::Malformed);
        }
        all_enrolled(description, row.parties())?;
        let did = labels::description(description);
        let (holders, places, counts) = (Vec::new(), Vec::new(), Vec::new());
        Ok(Setup { row, did, description: description.to_vec(), holders, places, counts })
    }
    /// The same with its lists.
    fn listed(mut self) -> Setup {
        self.holders = family::holders(&self.row);
        self.places = all_places(&self.holders, self.row.n);
        self.counts = self.counted();
        self
    }
    /// The counts, formed once, so that no reply costs a pass over the holder sets before its length is tested.
    fn counted(&self) -> Vec<(usize, usize)> {
        let mut out = Vec::new();
        for j in 1..self.row.n + 1 {
            out.push((self.dealt_by(j), self.held(j)));
        }
        out
    }
    fn identity(&self, j: Party) -> &[u8] {
        let at = NAME + ENROLMENT * usize::from(j - 1);
        &self.description[at..at + IDENTITY]
    }
    fn kem(&self, j: Party) -> &[u8] {
        let at = NAME + ENROLMENT * usize::from(j - 1) + IDENTITY;
        &self.description[at..at + KEM]
    }
    /// The places in the family of the pieces that i deals to l: their least holder is i, and l holds them.
    fn deal(&self, i: Party, l: Party) -> Vec<usize> {
        let mut out = Vec::new();
        for m in 0..self.holders.len() {
            let u = self.holders[m];
            if least(u) == i && sets::has(u, l) && l != i {
                out.push(m);
            }
        }
        out
    }
    /// The number of seeds that j deals to the parties below end.
    fn dealt_below(&self, j: Party, end: Party) -> usize {
        let mut count = 0;
        for l in 1..end {
            count += self.deal(j, l).len();
        }
        count
    }
    /// The number of all seeds that j deals, in one pass: one for each other holder of each of its pieces.
    fn dealt_by(&self, j: Party) -> usize {
        let mut count = 0;
        for m in 0..self.holders.len() {
            if least(self.holders[m]) == j {
                count += sets::size(self.holders[m]) - 1;
            }
        }
        count
    }
    /// The number of pieces that j holds.
    fn held(&self, j: Party) -> usize {
        let mut count = 0;
        for m in 0..self.holders.len() {
            count += usize::from(sets::has(self.holders[m], j));
        }
        count
    }
    /// Bytes of the body of party j's entry of round r, 1 to 8.
    fn body_len(&self, r: u8, j: Party) -> usize {
        let n = self.row.parties();
        match r {
            1 => 64 + KEM * (n - 1),
            2 => 32 * self.counts[usize::from(j) - 1].0,
            3 => SEED_DIGEST * self.counts[usize::from(j) - 1].1,
            4 => 32,
            5 => 64 + self.row.fraction_len() + IMAGE,
            7 => 32,
            _ => 0,
        }
    }
}

/// The 64 bytes of a body that hold a digest.
fn digest_of(b: &[u8]) -> Digest {
    let mut out = [0u8; 64];
    out.copy_from_slice(&b[..64]);
    out
}

/// The digest with which each body begins.
fn digests_of(bodies: &[Vec<u8>]) -> Vec<Digest> {
    let mut out = Vec::with_capacity(bodies.len());
    for j in 0..bodies.len() {
        out.push(digest_of(&bodies[j]));
    }
    out
}

/// What follows the digest in each body.
fn tails_of(bodies: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let mut out = Vec::with_capacity(bodies.len());
    for j in 0..bodies.len() {
        out.push(bodies[j][64..].to_vec());
    }
    out
}

/// The bodies one after the other.
fn joined(bodies: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::new();
    for j in 0..bodies.len() {
        out.extend_from_slice(&bodies[j]);
    }
    out
}

/// Two parts in a vector that never grows, so that it frees no copy of them.
fn both(a: &[u8], b: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    out.extend_from_slice(a);
    out.extend_from_slice(b);
    out
}

/// The least party of a set.
fn least(s: Parties) -> Party {
    s.trailing_zeros() as Party + 1
}

/// The context under which parties sign their entries.
const CONTEXT: [u8; 17] = *b"rime-wider/keygen";

/// The fraction on the grid of a sum of pieces, and the sum divided by 2^grid, mod q.
fn parted(grid: u32, dealt: &Long) -> (Wiped<Vec<Poly>>, Wiped<Vec<Poly>>) {
    let inverse = power(1 << grid, mldsa::Q - 2);
    let (mut fraction, mut lifted) =
        (Wiped::new(vec![[0u32; 256]; L + K]), Wiped::new(vec![[0u32; 256]; L + K]));
    for l in 0..L + K {
        for j in 0..256 {
            fraction.0[l][j] = (dealt[l][j] & ((1 << grid) - 1)) as u32;
            lifted.0[l][j] = ring::mul(ring::reduce_signed(dealt[l][j]), inverse);
        }
    }
    (fraction, lifted)
}

/// Adds to the fraction, or takes from it, a mask whose values are two bytes each, mod 2^grid.
fn mask_fraction(masks: &[u8], up: bool, grid: u32, fraction: &mut [Poly]) {
    for p in 0..SIZE {
        let m = u32::from(masks[2 * p]) | (u32::from(masks[2 * p + 1]) << 8);
        let f = fraction[p / 256][p % 256];
        let moved = if up { f.wrapping_add(m) } else { f.wrapping_sub(m) };
        fraction[p / 256][p % 256] = moved & ((1 << grid) - 1);
    }
}

/// Adds the fraction with which an opening begins to phi, mod 2^grid. With integer pieces there is none.
fn add_fraction(grid: u32, opening: &[u8], phi: &mut [Poly]) {
    if grid != 0 {
        padded::add(&pack::take(opening, grid, L + K), grid, phi);
    }
}

/// The digest of each opening, one after the other.
fn openings(bodies: &[Vec<u8>]) -> Vec<u8> {
    let mut digests = Vec::new();
    for j in 0..bodies.len() {
        digests.extend_from_slice(&labels::opening(&bodies[j]));
    }
    digests
}

/// A party's run of key generation. Each step takes the run by value, so no run is resumed.
pub struct KeyGen {
    s: Setup,
    i: Party,
    run: Wiped<Digest>,
    kem: Wiped<[u8; 64]>,
    id: Wiped<Key>,
    round: u8,
    /// The view so far: the hash of all entries of the rounds before.
    view: Digest,
    /// The view after round 1, which names the run.
    first: Digest,
    /// The shared keys of this party's own encapsulations, to each other party in order.
    sent: Vec<Wiped<Key>>,
    /// The key of each pair i, j at place j - 1 (none at place i - 1).
    pairs: Vec<Wiped<Key>>,
    /// The seeds of the pieces that this party holds, in the order of the family.
    held: Vec<usize>,
    seeds: Wiped<Vec<u8>>,
    coin: Wiped<Key>,
    /// The coin commitments of round 1. Round 5's commitments, to the seeds of pads, are in contributions.
    coins: Vec<Digest>,
    /// Each party's encapsulations of round 1, which its coin commitment names.
    cts_of: Vec<Vec<u8>>,
    contributions: Vec<Digest>,
    /// Each party's contribution of round 5, under its pad.
    padded: Vec<Vec<u8>>,
    commit_view: Digest,
    salt: Digest,
    rho: [u8; 32],
    /// The seed of the pad on the masked contributions, secret until it is sent in round 7.
    sd: Wiped<Key>,
    /// The body of this party's last entry, which must come back unchanged. It can hold the coin or the seed of the
    /// pad, which stay secret if the entry does not leave.
    body: Wiped<Vec<u8>>,
    kid: Digest,
    record: Vec<u8>,
    /// On the heap, so that a run with no party yet carries no room that moves would fill with old stack bytes.
    signer: Option<Box<Signer>>,
}

/// What a run gives after a reply: its next entry, or the finished party with the record of the key.
pub enum Next {
    /// The run goes on, and the bytes are this party's next entry.
    Send(Box<KeyGen>, Vec<u8>),
    /// The key stands: the party, the record that all certified, and the certificate: the view after round 1, which
    /// names the run, then the N parties' signatures on the key's identifier, which check_record reads.
    Done(Box<Signer>, Vec<u8>, Vec<u8>),
}

impl KeyGen {
    fn draw(&self, name: &[u8], x: u64, len: usize) -> Wiped<Vec<u8>> {
        hash::draw(&self.run.0, name, x, len)
    }

    /// What the entries of round r are signed under: the view so far, or in round 8 the key's identifier.
    fn over(&self, r: u8) -> Digest {
        if r == 8 { self.kid } else { self.view }
    }

    /// The entry of round r: the body, then a signature over it under the view so far (or the key's identifier).
    fn entry(&mut self, r: u8, body: Vec<u8>) -> Result<Vec<u8>, Abort> {
        self.body = Wiped::new(body);
        let msg = labels::entry(&self.s.did, &self.over(r), r, self.i, &self.body.0);
        let rnd = labels::draw_on(&self.run.0, b"sig", &msg);
        let sig = match ext::sign(&self.id.0, &CONTEXT, &msg, &rnd.0) {
            Some(sig) => Wiped::new(sig),
            None => return Err(Abort::Nobody),
        };
        Ok(both(&self.body.0, &sig.0))
    }

    /// An encapsulation to each other party. The run keeps the shared keys.
    fn encapsulate(&mut self) -> Wiped<Vec<u8>> {
        let mut cts = Wiped::new(Vec::with_capacity(KEM * self.s.row.parties()));
        for j in 1..self.s.row.n + 1 {
            if j != self.i {
                let coins = cut::<32>(&self.draw(b"kem-coins", u64::from(j), 32).0, 0);
                let (ct, shared) = ext::encaps(self.s.kem(j), &coins.0);
                cts.0.extend_from_slice(&Wiped::new(ct).0);
                self.sent.push(shared);
            }
        }
        cts
    }

    /// The seeds of the pieces that this party deals.
    fn draw_seeds(&mut self) {
        for m in 0..self.held.len() {
            let place = self.held[m];
            if least(self.s.holders[place]) == self.i {
                let seed = self.draw(b"seed", place as u64, 32);
                self.seeds.0[32 * m..32 * m + 32].copy_from_slice(&seed.0);
            }
        }
    }

    /// Starts a run of party i on a description that it trusts and 32 fresh bytes, and gives the first entry: the
    /// commitment to a coin and an encapsulation to each other party.
    pub fn start(
        seed: &[u8; 64],
        i: Party,
        description: &[u8],
        fresh: &Key,
    ) -> Result<(KeyGen, Vec<u8>), Abort> {
        ct::wiped!(crate::DEEP, { KeyGen::begin(Setup::read(description)?, seed, i, fresh) })
    }

    /// The same on what a description fixes.
    fn begin(s: Setup, seed: &[u8; 64], i: Party, fresh: &Key) -> Result<(KeyGen, Vec<u8>), Abort> {
        // The whole own enrolment stands at place i: a description with another encapsulation key beside the own
        // identity key would send this party's seeds to whoever holds that key.
        if i == 0 || i > s.row.n {
            return Err(Abort::Refused);
        }
        let at = NAME + ENROLMENT * usize::from(i - 1);
        if s.description[at..at + ENROLMENT] != Wiped::new(enrol(seed)).0[..] {
            return Err(Abort::Refused);
        }
        let run = hash::run(seed, &s.did, fresh);
        let held = sets::holding(&s.holders, sets::one(i));
        let mut k = KeyGen {
            kem: hash::sub_seed64(seed, b"kem"),
            id: hash::sub_seed(seed, b"identity"),
            round: 1,
            view: s.did,
            first: [0; 64],
            sent: Vec::new(),
            pairs: Vec::new(),
            seeds: Wiped::new(vec![0; 32 * held.len()]),
            held,
            coin: Wiped::new([0; 32]),
            coins: Vec::new(),
            cts_of: Vec::new(),
            contributions: Vec::new(),
            padded: Vec::new(),
            commit_view: [0; 64],
            salt: [0; 64],
            rho: [0; 32],
            sd: Wiped::new([0; 32]),
            body: Wiped::new(Vec::new()),
            kid: [0; 64],
            record: Vec::new(),
            signer: None,
            run,
            s,
            i,
        };
        k.coin = cut(&k.draw(b"coin", 0, 32).0, 0);
        let cts = k.encapsulate();
        // The commitment to the coin names the party and its run: the encapsulations that go with it.
        let body = both(&hash::coin_commitment(&k.s.did, i, &cts.0, &k.coin.0[..]), &cts.0);
        k.draw_seeds();
        let out = k.entry(1, body)?;
        Ok((k, out))
    }

    /// The lengths of all bodies of round r after the lists of holders are gone, for tests.
    #[cfg(test)]
    pub(crate) fn lengths_alone(mut self, r: u8) -> Vec<usize> {
        (self.s.holders, self.s.places) = (Vec::new(), Vec::new());
        (1..self.s.row.n + 1).map(|j| self.s.body_len(r, j)).collect()
    }

    /// The key of the pair of this party and j, once round 1's reply is in: for the tests of attacks.
    #[cfg(test)]
    pub(crate) fn pair_key(&self, j: Party) -> Key {
        *self.pairs[usize::from(j) - 1].0
    }

    /// The entry of the round that this run last sent, with another body, signed as this party would: what a corrupt
    /// party sends in the tests of attacks.
    #[cfg(test)]
    pub(crate) fn resign(&mut self, body: Vec<u8>) -> Vec<u8> {
        self.entry(self.round, body).unwrap()
    }

    /// The entry of round 5 for a changed contribution: a corrupt party's, in tests.
    #[cfg(test)]
    pub(crate) fn recommit(&mut self, change: impl Fn(&mut [u8])) -> Vec<u8> {
        let mut body = self.body.0.to_vec();
        let pad =
            labels::contribution_pad(&self.s.did, &self.commit_view, self.i, &self.sd.0[..], body.len() - 64);
        xor(&mut body[64..], &pad.0);
        change(&mut body[64..]);
        xor(&mut body[64..], &pad.0);
        self.resign(body)
    }

    /// The seeds that the run holds, for tests that choose the seeds that it deals.
    #[cfg(test)]
    pub(crate) fn seeds_mut(&mut self) -> &mut [u8] {
        &mut self.seeds.0
    }

    /// The tests of a reply, which show public values and one bit on the own body. A failure names nobody, since the
    /// reply or an entry in it can belong to another round or run.
    pub(crate) fn fits(&self, request: &[u8]) -> Result<(), Abort> {
        match self.split(request, self.round) {
            Ok(_) => Ok(()),
            Err(Abort::Malformed) => Err(Abort::Malformed),
            Err(_) => Err(Abort::Nobody),
        }
    }

    /// Takes the coordinator's reply to the last entry, and gives the next entry or the finished party.
    pub(crate) fn reply(mut self, request: &[u8]) -> Result<Next, Abort> {
        ct::wiped!(crate::DEEP, {
            let r = self.round;
            if r > 8 {
                return Err(Abort::Refused);
            }
            let bodies = self.split(request, r)?;
            if r == 8 {
                return self.finished(request);
            }
            self.view = labels::view(&self.view, r, request);
            let body = self.step(r, &bodies)?;
            self.round = r + 1;
            let out = self.entry(r + 1, body)?;
            Ok(Next::Send(Box::new(self), out))
        })
    }

    /// The body of round r + 1, from the bodies of round r.
    fn step(&mut self, r: u8, bodies: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        match r {
            1 => Ok(self.pair_keys(bodies)),
            2 => Ok(self.take_seeds(bodies)),
            3 => self.compare(bodies),
            4 => self.commit(bodies),
            5 => {
                self.contributions = digests_of(bodies);
                self.padded = tails_of(bodies);
                Ok(Vec::new())
            }
            6 => Ok(self.sd.0.to_vec()),
            _ => self.load(bodies),
        }
    }

    /// The last delivery, whose entries have passed: the party, the record and the certificate.
    fn finished(self, request: &[u8]) -> Result<Next, Abort> {
        let mut certificate = self.first.to_vec();
        // The bodies of round 8 are empty, so the entries are the signatures.
        certificate.extend_from_slice(request);
        match self.signer {
            Some(signer) => Ok(Next::Done(signer, self.record, certificate)),
            None => Err(Abort::Refused),
        }
    }

    /// The bodies of all parties in the reply of round r, if it has their lengths.
    fn bodies(&self, request: &[u8], r: u8) -> Option<Vec<Vec<u8>>> {
        let (mut out, mut at, mut fits) = (Vec::new(), 0, true);
        for j in 1..self.s.row.n + 1 {
            if fits {
                let len = self.s.body_len(r, j);
                fits = request.len() >= at + len + SIGNATURE;
                if fits {
                    out.push(request[at..at + len].to_vec());
                    at += len + SIGNATURE;
                }
            }
        }
        if fits && at == request.len() { Some(out) } else { None }
    }

    /// The first party whose signature in the reply of round r fails, or 0.
    fn unsigned(&self, request: &[u8], r: u8, bodies: &[Vec<u8>]) -> Party {
        let (over, mut first, mut at) = (self.over(r), 0, 0);
        for j in 1..self.s.row.n + 1 {
            if first == 0 {
                let body = &bodies[usize::from(j) - 1];
                at += body.len();
                let msg = labels::entry(&self.s.did, &over, r, j, body);
                if !ext::verify(self.s.identity(j), &CONTEXT, &msg, &request[at..at + SIGNATURE]) {
                    first = j;
                }
                at += SIGNATURE;
            }
        }
        first
    }

    /// Splits the reply of round r into the bodies of all parties, checks each signature, and checks that its own
    /// body is unchanged.
    fn split(&self, request: &[u8], r: u8) -> Result<Vec<Vec<u8>>, Abort> {
        let out = match self.bodies(request, r) {
            Some(out) => out,
            None => return Err(Abort::Malformed),
        };
        if !same(&out[usize::from(self.i) - 1], &self.body.0) {
            return Err(Abort::Coordinator);
        }
        let first = self.unsigned(request, r, &out);
        if first == 0 { Ok(out) } else { Err(Abort::Party(first)) }
    }

    /// The key of the pair of this party and j, from j's body of round 1: it hashes both encapsulations, the view that
    /// names the run, and the pair. The place of the party itself holds zeros.
    fn pair_with(&self, j: Party, body: &[u8]) -> Wiped<Key> {
        let i = self.i;
        if j == i {
            return Wiped::new([0; 32]);
        }
        // Party j's encapsulation to i sits at i's place among j's others.
        let place = usize::from(if i < j { i } else { i - 1 }) - 1;
        let received = ext::decaps(&self.kem.0, &body[64 + KEM * place..64 + KEM * (place + 1)]);
        let mine = usize::from(if j < i { j } else { j - 1 }) - 1;
        if i < j {
            labels::pair(&self.s.did, &self.first, i, j, &self.sent[mine].0, &received.0)
        } else {
            labels::pair(&self.s.did, &self.first, j, i, &received.0, &self.sent[mine].0)
        }
    }

    /// Appends the seeds that this party deals to l, each under their pair key.
    fn seal_for(&self, l: Party, body: &mut Vec<u8>) {
        let places = self.s.deal(self.i, l);
        for a in 0..places.len() {
            let m = self.s.places[usize::from(self.i) - 1][places[a]] as usize;
            let mut sealed = hash::seal(&self.pairs[usize::from(l) - 1].0, places[a]);
            xor(&mut sealed.0[..], &self.seeds.0[32 * m..32 * m + 32]);
            body.extend_from_slice(&sealed.0[..]);
        }
    }

    /// Step 1's replies give the pair keys. Step 2: the seeds that this party deals, to each other holder.
    fn pair_keys(&mut self, bodies: &[Vec<u8>]) -> Vec<u8> {
        self.first = self.view;
        self.coins = digests_of(bodies);
        self.cts_of = tails_of(bodies);
        let mut pairs = Vec::new();
        for j in 1..self.s.row.n + 1 {
            pairs.push(self.pair_with(j, &bodies[usize::from(j) - 1]));
        }
        self.pairs = pairs;
        let mut body = Vec::with_capacity(self.s.body_len(2, self.i));
        for l in 1..self.s.row.n + 1 {
            self.seal_for(l, &mut body);
        }
        body
    }

    /// Unseals the seeds that j dealt to this party, from j's body of round 2.
    fn unseal(&mut self, j: Party, body: &[u8]) {
        let (at, places) = (32 * self.s.dealt_below(j, self.i), self.s.deal(j, self.i));
        for a in 0..places.len() {
            let m = self.s.places[usize::from(self.i) - 1][places[a]] as usize;
            let mut seed = hash::seal(&self.pairs[usize::from(j) - 1].0, places[a]);
            xor(&mut seed.0[..], &body[at + 32 * a..at + 32 * a + 32]);
            self.seeds.0[32 * m..32 * m + 32].copy_from_slice(&seed.0[..]);
        }
    }

    /// Step 2's replies: the seeds dealt to this party, unsealed. Step 3: the digest of each seed that it holds.
    fn take_seeds(&mut self, bodies: &[Vec<u8>]) -> Vec<u8> {
        for j in 1..self.i {
            self.unseal(j, &bodies[usize::from(j) - 1]);
        }
        let mut body = Vec::with_capacity(SEED_DIGEST * self.held.len());
        for m in 0..self.held.len() {
            let seed = &self.seeds.0[32 * m..32 * m + 32];
            body.extend_from_slice(&labels::seed_digest(&self.s.did, &self.first, self.held[m], seed));
        }
        body
    }

    /// Whether every other holder of this party's m-th piece lists the digest that this party lists for it.
    fn agreed(&self, bodies: &[Vec<u8>], m: usize) -> bool {
        let place = self.held[m];
        let own = &bodies[usize::from(self.i) - 1][SEED_DIGEST * m..SEED_DIGEST * (m + 1)];
        let (holders, mut same) = (sets::members(self.s.holders[place]), true);
        for a in 0..holders.len() {
            let l = holders[a];
            if l != self.i {
                let at = self.s.places[usize::from(l) - 1][place] as usize;
                same &= bodies[usize::from(l) - 1][SEED_DIGEST * at..SEED_DIGEST * (at + 1)] == *own;
            }
        }
        same
    }

    /// Step 3's replies: every holder of a piece lists the digest that this party lists for it, or the run ends,
    /// naming nobody, since either the dealer sent them different seeds or a holder lied. Step 4: the coin.
    fn compare(&self, bodies: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        let mut same = true;
        for m in 0..self.held.len() {
            same &= self.agreed(bodies, m);
        }
        if !same {
            return Err(Abort::Nobody);
        }
        Ok(self.coin.0.to_vec())
    }

    /// The first party whose coin does not open its commitment, or 0.
    fn false_coin(&self, bodies: &[Vec<u8>]) -> Party {
        let mut first = 0;
        for j in 1..self.s.row.n + 1 {
            if first == 0 {
                let at = usize::from(j) - 1;
                let again = hash::coin_commitment(&self.s.did, j, &self.cts_of[at], &bodies[at]);
                if again[..] != self.coins[at][..] {
                    first = j;
                }
            }
        }
        first
    }

    /// Step 4's replies: each coin opens its commitment; the coins fix the salt and the matrix. Step 5: expand the
    /// pieces under the salt, commit to a seed, and send the masked contributions under the pad of this seed. The seed
    /// reads the view, so that the seed of a run on another view does not give this pad.
    fn commit(&mut self, bodies: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        let first = self.false_coin(bodies);
        if first != 0 {
            return Err(Abort::Party(first));
        }
        (self.salt, self.rho) = labels::salt(&self.s.did, &self.first, &joined(bodies));
        let mut contribution = self.contribution()?;
        self.sd = labels::draw_on(&self.run.0, b"commit-fresh", &self.view);
        self.commit_view = self.view;
        let len = contribution.0.len();
        let pad = labels::contribution_pad(&self.s.did, &self.view, self.i, &self.sd.0[..], len);
        xor(&mut contribution.0, &pad.0);
        Ok(both(&hash::contribution(&self.s.did, &self.view, self.i, &self.sd.0[..]), &contribution.0))
    }

    /// The sum of the pieces that this party deals, and whether all draws are good.
    fn dealt(&self) -> (Wiped<Long>, bool) {
        let shape = piece::piece_shape(&self.s.row);
        let (mut dealt, mut drawn) = (zero_long(), true);
        for m in 0..self.held.len() {
            if least(self.s.holders[self.held[m]]) == self.i {
                let (x, good) =
                    piece::piece(&shape, &self.seeds.0[32 * m..32 * m + 32], &self.salt, self.held[m]);
                drawn &= ct::open(good);
                piece::add_small(&mut dealt.0, &x.0);
            }
        }
        (dealt, drawn)
    }

    /// Adds the masks of this party's pairs to the fraction and the image.
    fn mask(&self, fraction: &mut [Poly], image: &mut [Poly]) {
        for j in 1..self.s.row.n + 1 {
            if j != self.i {
                let masks =
                    hash::keygen_mask(&self.pairs[usize::from(j) - 1].0, &self.salt, 2 * SIZE + 10 * 256 * K);
                mask_fraction(&masks.0, self.i < j, self.s.row.grid, fraction);
                crate::party::add_mask(&masks.0[2 * SIZE..], self.i < j, image);
            }
        }
    }

    /// The masked fraction and the masked image of the sum of the pieces that this party deals, under pair masks
    /// drawn under a label that signing never uses.
    fn contribution(&self) -> Result<Wiped<Vec<u8>>, Abort> {
        let (dealt, drawn) = self.dealt();
        if !drawn {
            return Err(Abort::Nobody);
        }
        let grid = self.s.row.grid;
        let (mut fraction, lifted) = parted(grid, &dealt.0);
        let mut image = piece::image(&labels::matrix(&self.rho).0, &lifted.0);
        self.mask(&mut fraction.0, &mut image.0);
        // Both stay secret until round 7 sends the seed of their pad.
        let at = self.s.row.fraction_len();
        let mut out = Wiped::new(vec![0; at + IMAGE]);
        if grid != 0 {
            pack::put(&fraction.0, grid, &mut out.0, 0);
        }
        pack::put(&image.0, 23, &mut out.0, at);
        Ok(out)
    }

    /// Step 7's replies: each seed matches its commitment; the sums give phi and t. Step 8: the record, the load
    /// with the key check on every signer set that holds this party, and the signature on the key's identifier.
    fn load(&mut self, bodies: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        let opened = self.s.opened(&self.commit_view, &self.contributions, &self.padded, bodies)?;
        self.record = self.s.recorded(&self.s.row, &self.rho, &self.salt, &opened);
        let g = Group::read(&self.record)?;
        self.kid = labels::key_identifier(&self.s.did, &self.first, &self.rho, &g.gid);
        let signer = Signer::assemble(g, self.i, &self.seeds.0)?;
        self.signer = Some(Box::new(signer));
        Ok(Vec::new())
    }
}

/// The steps from the entries of rounds 5 and 7 to the record, which read public values alone. The view is that of
/// round 4.
impl Setup {
    /// Party j's opening: its contribution with the pad of the seed sd taken off, then sd.
    fn unpad(&self, view: &Digest, j: Party, padded: &[u8], sd: &[u8]) -> Vec<u8> {
        let mut out = padded.to_vec();
        let pad = labels::contribution_pad(&self.did, view, j, sd, out.len());
        xor(&mut out, &pad.0);
        out.extend_from_slice(sd);
        out
    }

    /// The openings of all parties, from their bodies of round 7.
    fn unpad_all(&self, view: &Digest, padded: &[Vec<u8>], bodies: &[Vec<u8>]) -> Vec<Vec<u8>> {
        let mut out = Vec::with_capacity(bodies.len());
        for j in 1..self.row.n + 1 {
            let at = usize::from(j) - 1;
            out.push(self.unpad(view, j, &padded[at], &bodies[at]));
        }
        out
    }

    /// Whether the seed that ends party j's opening matches its commitment, and the image has values below q.
    fn opens(&self, view: &Digest, j: Party, commitment: &Digest, opening: &[u8]) -> bool {
        let at = self.row.fraction_len();
        let again = hash::contribution(&self.did, view, j, &opening[at + IMAGE..]);
        again[..] == commitment[..] && pack::below_q(&pack::take(&opening[at..at + IMAGE], 23, K))
    }

    /// The first party whose opening fails, or 0.
    fn false_opening(&self, view: &Digest, commitments: &[Digest], opened: &[Vec<u8>]) -> Party {
        let mut first = 0;
        for j in 1..self.row.n + 1 {
            let at = usize::from(j) - 1;
            if first == 0 && !self.opens(view, j, &commitments[at], &opened[at]) {
                first = j;
            }
        }
        first
    }

    /// The openings, if each passes its test. A party signed both entries that its test reads, so a failure names it.
    fn opened(
        &self,
        view: &Digest,
        commitments: &[Digest],
        padded: &[Vec<u8>],
        bodies: &[Vec<u8>],
    ) -> Result<Vec<Vec<u8>>, Abort> {
        let opened = self.unpad_all(view, padded, bodies);
        let first = self.false_opening(view, commitments, &opened);
        if first == 0 { Ok(opened) } else { Err(Abort::Party(first)) }
    }

    /// The sums of the openings: phi on the grid, and the image of the sum of all pieces.
    fn sums(&self, opened: &[Vec<u8>]) -> (Vec<Poly>, Vec<Poly>) {
        let (grid, at) = (self.row.grid, self.row.fraction_len());
        let (mut phi, mut t) = (vec![[0u32; 256]; L + K], vec![[0u32; 256]; K]);
        for j in 0..opened.len() {
            add_fraction(grid, &opened[j], &mut phi);
            let y = pack::take(&opened[j][at..at + IMAGE], 23, K);
            for l in 0..K {
                ring::add_assign(&mut t[l], &y[l]);
            }
        }
        (phi, t)
    }

    /// The record of the key that the openings give, under the name of this row.
    fn recorded(&self, row: &Row, rho: &[u8; 32], salt: &Digest, opened: &[Vec<u8>]) -> Vec<u8> {
        let (phi, mut t) = self.sums(opened);
        // t = A (sum of pieces) less A phi, with 2^-grid read mod q; phi is public.
        let mut scaled = phi.clone();
        piece::scale_by(&mut scaled, power(1 << self.row.grid, mldsa::Q - 2));
        let phi_image = piece::image(&labels::matrix(rho).0, &scaled);
        ct::open_slice(&phi);
        for l in 0..K {
            ring::sub_assign(&mut t[l], &phi_image.0[l]);
        }
        record(row, rho, &t, &phi, salt, &self.did, &openings(opened))
    }
}

/// Whether each party's signature in a certificate verifies on the key's identifier.
fn certified(s: &Setup, kid: &Digest, certificate: &[u8]) -> bool {
    let mut fine = true;
    for j in 1..s.row.n + 1 {
        if fine {
            let at = 64 + SIGNATURE * usize::from(j - 1);
            let msg = labels::entry(&s.did, kid, 8, j, &[]);
            fine = ext::verify(s.identity(j), &CONTEXT, &msg, &certificate[at..at + SIGNATURE]);
        }
    }
    fine
}

/// The check of a record under the name of this row. All tests that read the bytes alone come before the tables of
/// the group are built.
fn checked(s: &Setup, row: Row, record: &[u8], certificate: &[u8]) -> Result<Group, Abort> {
    group::comes_from(&row, record, &s.did)?;
    if certificate.len() != 64 + SIGNATURE * s.row.parties() {
        return Err(Abort::Refused);
    }
    let (mut first, mut rho) = ([0u8; 64], [0u8; 32]);
    first.copy_from_slice(&certificate[..64]);
    rho.copy_from_slice(&record[NAME..NAME + 32]);
    let kid = labels::key_identifier(&s.did, &first, &rho, &group::id(&row, record));
    // Whoever hands over a certificate chose its bytes, so a failed signature names nobody.
    if certified(s, &kid, certificate) { Group::read_row(record, row) } else { Err(Abort::Refused) }
}

/// The check of a relying party that holds the description: the record names it, and all N parties signed the key's
/// identifier in one run. It gives the group. A dealer's record has no certificate and proves nothing of the kind.
pub fn check_record(description: &[u8], record: &[u8], certificate: &[u8]) -> Result<Group, Abort> {
    let s = Setup::keys(description)?;
    checked(&s, s.row.clone(), record, certificate)
}

/// The entries without their signatures.
fn bodies_of(entries: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let mut out = Vec::with_capacity(entries.len());
    for j in 0..entries.len() {
        out.push(entries[j][..entries[j].len() - SIGNATURE].to_vec());
    }
    out
}

/// The coordinator of key generation, which relays every entry to every party and holds no secret. It keeps the public
/// values of the run, as each party does, to test the signature of each entry.
pub struct Relay {
    s: Setup,
    /// The row whose name the record bears.
    row: Row,
    round: u8,
    view: Digest,
    first: Digest,
    commit_view: Digest,
    salt: Digest,
    rho: [u8; 32],
    contributions: Vec<Digest>,
    padded: Vec<Vec<u8>>,
    kid: Digest,
}

impl Relay {
    /// A relay for a description.
    pub fn new(description: &[u8]) -> Result<Relay, Abort> {
        let s = Setup::read(description)?;
        let row = s.row.clone();
        Ok(Relay::on(s, row))
    }

    fn on(s: Setup, row: Row) -> Relay {
        Relay {
            row,
            round: 1,
            view: s.did,
            first: [0; 64],
            commit_view: [0; 64],
            salt: [0; 64],
            rho: [0; 32],
            contributions: Vec::new(),
            padded: Vec::new(),
            kid: [0; 64],
            s,
        }
    }

    /// Whether an entry has the length and the signature of party j in the open round. A host drops an entry that does
    /// not, which can be a late one, and waits on. In round 1 an entry of another run on the description passes and
    /// ends all runs, so a host gives the relay only entries of round 1 that came on the links of this run.
    pub fn takes(&self, j: Party, entry: &[u8]) -> bool {
        if j == 0 || j > self.s.row.n || self.round > 8 {
            return false;
        }
        let len = self.s.body_len(self.round, j);
        if entry.len() != len + SIGNATURE {
            return false;
        }
        let over = if self.round == 8 { self.kid } else { self.view };
        let msg = labels::entry(&self.s.did, &over, self.round, j, &entry[..len]);
        ext::verify(self.s.identity(j), &CONTEXT, &msg, &entry[len..])
    }

    fn takes_all(&self, entries: &[Vec<u8>]) -> bool {
        let mut fine = true;
        for a in 0..entries.len() {
            if fine {
                fine = self.takes(a as Party + 1, &entries[a]);
            }
        }
        fine
    }

    /// The key's identifier, from the entries of round 7.
    fn identifier(&self, entries: &[Vec<u8>]) -> Result<Digest, Abort> {
        let bodies = bodies_of(entries);
        let opened = self.s.opened(&self.commit_view, &self.contributions, &self.padded, &bodies)?;
        let record = self.s.recorded(&self.row, &self.rho, &self.salt, &opened);
        Ok(labels::key_identifier(&self.s.did, &self.first, &self.rho, &group::id(&self.row, &record)))
    }

    /// Keeps what later rounds read of round r, once the view holds this round.
    fn keep(&mut self, r: u8, entries: &[Vec<u8>]) {
        if r == 1 {
            self.first = self.view;
        } else if r == 4 {
            (self.salt, self.rho) = labels::salt(&self.s.did, &self.first, &joined(&bodies_of(entries)));
            self.commit_view = self.view;
        } else if r == 5 {
            let bodies = bodies_of(entries);
            self.contributions = digests_of(&bodies);
            self.padded = tails_of(&bodies);
        }
    }

    /// Takes the entries of all parties for the open round, and gives the reply to each party: all entries. A refusal
    /// changes nothing. It names a party only for a signed opening that fails its test.
    pub fn round(&mut self, entries: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        let r = self.round;
        if entries.len() != self.s.row.parties() || r > 8 {
            return Err(Abort::Refused);
        }
        if !self.takes_all(entries) {
            return Err(Abort::Nobody);
        }
        if r == 7 {
            self.kid = self.identifier(entries)?;
        }
        let all = joined(entries);
        self.view = labels::view(&self.view, r, &all);
        self.keep(r, entries);
        self.round = r + 1;
        Ok(all)
    }
}

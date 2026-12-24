//! Key generation with no dealer (proofs/pingo-keys.md, section 2): five rounds deal the seeds, toss the matrix
//! and open the image of the key once all contributions are bound. The coordinator relays all messages.
pub(crate) mod bound;

use crate::Abort;
use crate::STACK;
use crate::ext;
use crate::ext::IDENTITY;
use crate::ext::KEM;
use crate::ext::SIGNATURE;
use crate::hash::Digest;
use crate::key;
use crate::key::FRACTION;
use crate::key::Group;
use crate::key::IMAGE;
use crate::key::Store;
use crate::key::bound::Form;
use crate::memory::copy;
use crate::memory::room;
use crate::memory::space;
use crate::memory::zeros;
use crate::params;
use crate::params::K;
use crate::params::L;
use crate::params::Row;
use crate::ramp;
use crate::ramp::GRID;
use crate::ramp::Ramp;
use crate::ramp::rests::Rests;
use crate::wire;
use crate::wire::Reader;
use mldsa::keccak::Stream;
use mldsa::keccak::Xof;
use mldsa::ring;
use mldsa::ring::Poly;
use std::sync::Arc;
use zeroize::Zeroizing;

/// The first byte and the version of a plain description, and of no bound one.
const VERSION: u8 = 1;
/// The first bytes of a plain, a bound and a late description, one row for each set of rules. A change of rules adds a
/// row and edits none. The bound forms run most steps of this file, so a new plain byte takes two more.
const RULES: [[u8; 3]; 1] = [[1, 2, 3]];
/// The first bytes that glaze-helped and the proofs of further forms take under these labels.
const TAKEN: [u8; 9] = [4, 5, 16, 32, 33, 34, 35, 64, 87];
const _: () = assert!(bytes_are_new());

/// Whether the three forms run under the last row of RULES alone, and each byte of both lists is new, or is kept from
/// the row above together with the plain byte.
const fn bytes_are_new() -> bool {
    let ([plain, first, second], all) = (RULES[RULES.len() - 1], RULES.as_flattened());
    let mut new = VERSION == plain && Form::Bound.byte() == first && Form::Late.byte() == second;
    let (mut seen, mut j) = ([false; 256], 0);
    while j < all.len() + TAKEN.len() {
        let byte = if j < all.len() { all[j] } else { TAKEN[j - all.len()] } as usize;
        let kept = j >= 3 && j < all.len() && all[j] == all[j - 3] && all[j - j % 3] == all[j - j % 3 - 3];
        new &= kept || !seen[byte];
        seen[byte] = true;
        j += 1;
    }
    j = 0;
    while j < 256 {
        new &= Form::of(j as u8).is_some() == (j as u8 == first || j as u8 == second);
        j += 1;
    }
    new
}

/// Bytes of a description before the keys: the version, the row and the numbers of its ramp.
const HEAD: usize = 1 + 72 + 88;
/// Bytes of one party's keys.
const KEYS: usize = IDENTITY + KEM;
/// Bytes of a contribution: the masked fraction and the masked image.
const PART: usize = FRACTION + IMAGE;
/// Bytes of a message of round 3: a commitment and the padded contribution.
const ENTRY: usize = 64 + PART;
/// Bytes of a record.
const RECORD: usize = 288 + FRACTION + IMAGE;
/// Bytes that a party sends to all, by round.
const HEADS: [usize; 5] = [64, 64, ENTRY, 64, SIGNATURE];
/// The context of the signatures of a certificate.
const CONTEXT: &[u8] = b"pingo/certify";
/// Pieces that the key check draws at a time.
const BLOCK: usize = 16;

/// Absorbs the parts from one on. No call has more than six.
fn absorb(x: &mut Xof, parts: &[&[u8]], from: usize) {
    if from < parts.len() {
        x.absorb(parts[from]);
        absorb(x, parts, from + 1);
    }
}

fn hash(label: &[u8], parts: &[&[u8]]) -> Xof {
    let mut x = Xof::labelled(label);
    absorb(&mut x, parts, 0);
    x
}

/// What a party signs to certify a key.
fn certifies(kid: &Digest, j: usize) -> Vec<u8> {
    let mut out = kid.to_vec();
    out.extend_from_slice(&number(j));
    out
}

fn secret<const N: usize>(x: Xof) -> Zeroizing<[u8; N]> {
    let mut out = Zeroizing::new([0u8; N]);
    x.finish().squeeze(&mut out[..]);
    out
}

fn number(i: usize) -> [u8; 2] {
    crate::hash::number(i)
}

/// Whether two strings of one length are equal, with no early exit. The answer is opened.
fn same(a: &[u8], b: &[u8]) -> bool {
    let mut d = 0;
    for i in 0..a.len() {
        d |= a[i] ^ b[i];
    }
    ct::open(core::hint::black_box(d) == 0)
}

/// The identity key and the encapsulation key of a party's lasting seed. The seed serves one description, whose digest
/// its owner writes durably beside it before the first run sends. The owner erases the seed, with all runs in flight, only once
/// its own load of the kid that the group names has passed.
pub fn enrol(seed: &[u8; 64]) -> Vec<u8> {
    ct::wiped!(STACK, {
        // A run forms the keys again, and a fault can make them differ from the listed ones, so these copies are wiped.
        let identity = Zeroizing::new(ext::identity(&secret(hash(b"pingo/enrol-identity", &[seed]))));
        let kem = Zeroizing::new(ext::kem_public(&secret(hash(b"pingo/enrol-kem", &[seed]))));
        let mut out = Vec::with_capacity(KEYS);
        out.extend_from_slice(&identity);
        out.extend_from_slice(&kem);
        out
    })
}

/// Whether each entry has the length of a party's keys, since the bytes of a description do not part the entries.
fn whole(keys: &[Vec<u8>]) -> bool {
    let mut ok = true;
    for j in 0..keys.len() {
        ok &= keys[j].len() == KEYS;
    }
    ok
}

/// The description of a group: version, row and the keys of each party. It must reach parties and verifiers over a
/// channel that they trust. With no keys it names a dealt key.
pub fn describe(row: &Row, keys: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
    if !whole(keys) {
        return Err(Abort::Malformed);
    }
    let mut out = space(HEAD + KEYS * keys.len())?;
    out.push(VERSION);
    out.extend_from_slice(&row.bytes());
    out.extend_from_slice(&Ramp::new(row).ok_or(Abort::Refused)?.bytes());
    for j in 0..keys.len() {
        out.extend_from_slice(&keys[j]);
    }
    Ok(out)
}

/// The digest did of a description.
pub fn digest(description: &[u8]) -> Digest {
    hash(b"pingo/key-description", &[description]).digest64()
}

/// What a description fixes.
struct Setup {
    row: Row,
    ramp: Ramp,
    did: Digest,
    keys: Vec<u8>,
    /// The holders of each seed, and its dealer.
    seeds: Vec<(u64, usize)>,
}

impl Setup {
    /// (G0). The seeds are listed by deal.
    fn read(description: &[u8]) -> Result<Setup, Abort> {
        let row = Setup::row(description)?.ok_or(Abort::Malformed)?;
        let ramp = Ramp::new(&row).ok_or(Abort::Refused)?;
        let keys = copy(&description[HEAD..])?;
        let s = Setup { row, ramp, did: digest(description), keys, seeds: Vec::new() };
        for j in 0..row.n {
            if !s.fine(j) {
                return Err(Abort::Refused);
            }
        }
        Ok(s)
    }

    /// The row that a description names.
    fn row(description: &[u8]) -> Result<Option<Row>, Abort> {
        let mut found = None;
        for a in 0..params::ROWS.len() {
            if Setup::names(description, params::ROWS[a])? {
                found = Some(params::ROWS[a]);
            }
        }
        Ok(found)
    }

    fn names(description: &[u8], row: Row) -> Result<bool, Abort> {
        let head = describe(&row, &[])?;
        Ok(description.len() == HEAD + KEYS * row.n && description[..HEAD] == head[..])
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

    fn certifier(&self, kid: &Digest, j: usize, sig: &[u8]) -> bool {
        ext::verify(self.identity(j), CONTEXT, &certifies(kid, j), sig)
    }

    /// (G1), in part: the lasting seed serves this description.
    fn serves(self, served: &Digest) -> Result<Setup, Abort> {
        if self.did == *served { Ok(self) } else { Err(Abort::Refused) }
    }

    /// Lists the holders and the dealer of each seed, for a run.
    fn deal(mut self) -> Result<Setup, Abort> {
        let holders = self.ramp.holders()?;
        self.seeds = space(holders.len())?;
        for m in 0..holders.len() {
            let mut left = holders[m];
            for _ in 0..m % self.ramp.g() {
                left &= left - 1;
            }
            self.seeds.push((holders[m], left.trailing_zeros() as usize));
        }
        Ok(self)
    }

    fn identity(&self, j: usize) -> &[u8] {
        &self.keys[KEYS * j..KEYS * j + IDENTITY]
    }

    fn kem(&self, j: usize) -> &[u8] {
        &self.keys[KEYS * j + IDENTITY..KEYS * (j + 1)]
    }

    /// Bytes of the parcel of i to j.
    fn parcel(&self, i: usize, j: usize) -> usize {
        let mut count = 0;
        for m in 0..self.seeds.len() {
            count += usize::from(self.seeds[m].1 == i && (self.seeds[m].0 >> j) & 1 == 1);
        }
        KEM + 32 * count + 32
    }

    /// Bytes of the message of i in round 1.
    fn first(&self, i: usize) -> usize {
        let mut len = 64;
        for j in 0..self.row.n {
            if j != i {
                len += self.parcel(i, j);
            }
        }
        len
    }

    /// (G8): the signature of each party verifies on kid and the party's number.
    fn certified(&self, kid: &Digest, certificate: &[u8]) -> Result<(), Abort> {
        if certificate.len() != SIGNATURE * self.row.n {
            return Err(Abort::Malformed);
        }
        for j in 0..self.row.n {
            if !self.certifier(kid, j, &certificate[SIGNATURE * j..SIGNATURE * (j + 1)]) {
                return Err(Abort::Test);
            }
        }
        Ok(())
    }
}

/// The group of a record, if it hashes to kid, names the description that the caller trusts and all parties have
/// certified it. The caller takes kid from the group, on the channel of the description.
pub fn verify(description: &[u8], kid: &Digest, record: &[u8], certificate: &[u8]) -> Result<Group, Abort> {
    if key::kid(record) != *kid {
        return Err(Abort::Refused);
    }
    let s = Setup::read(description)?;
    if record.len() != RECORD {
        return Err(Abort::Malformed);
    }
    s.certified(kid, certificate)?;
    Group::read(&s.row, &s.did, record)
}

/// The tag that binds the seeds of party i to a key.
fn tag(kid: &Digest, i: usize, seeds: &[u8]) -> Zeroizing<[u8; 32]> {
    secret(hash(b"pingo/key-store", &[kid, &number(i), seeds]))
}

/// The last step, which any process may run, at any time: the store from the string that a run left on disk (party,
/// record, seeds and tag), once tag and certificate hold. filed is the kid and the party under which the caller filed
/// the string, and a string of another key or party is refused. A failure changes nothing.
pub fn load(
    description: &[u8],
    filed: (&Digest, usize),
    stored: &[u8],
    certificate: &[u8],
) -> Result<Store, Abort> {
    ct::wiped!(STACK, {
        let mut r = Reader::new(stored);
        let (i, record) = (r.number()?, r.take(RECORD)?);
        let seeds = r.take(stored.len().saturating_sub(2 + RECORD + 32))?;
        if i != filed.1 {
            return Err(Abort::Refused);
        }
        let g = verify(description, filed.0, record, certificate)?;
        if !same(&tag(&g.kid, i, seeds)[..], r.take(32)?) {
            return Err(Abort::Test);
        }
        Store::new(Arc::new(g), i, copy(seeds)?)
    })
}

/// The public head of such a string: party, kid and record. It tests neither tag nor certificate.
pub fn named(stored: &[u8]) -> Result<(usize, Digest, Vec<u8>), Abort> {
    let mut r = Reader::new(stored);
    let (i, record) = (r.number()?, r.take(RECORD)?);
    Ok((i, key::kid(record), record.to_vec()))
}

/// Writes the seeds that j deals, from their sealed form and the pad.
fn unpad(dealers: &[usize], j: usize, sealed: &[u8], pad: &mut Stream, seeds: &mut [u8]) {
    let mut at = 0;
    for m in 0..dealers.len() {
        if dealers[m] == j {
            for b in 0..32 {
                seeds[32 * m + b] = sealed[at + b] ^ pad.byte();
            }
            at += 32;
        }
    }
}

/// The stream that gives the commitment of party j and then its pad.
fn sealing(sid: &Digest, j: usize, sd: &[u8]) -> Stream {
    hash(b"pingo/key-commit", &[sid, &number(j), sd]).finish()
}

/// Adds a pad to a string, or takes it off.
fn cover(pad: &mut Stream, x: &mut [u8]) {
    for b in 0..x.len() {
        x[b] ^= pad.byte();
    }
}

/// Adds fractions modulo 1.
fn add_steps(steps: &mut [u32], part: &[u32]) {
    for c in 0..ramp::SIZE {
        steps[c] = (steps[c] + part[c]) & ((1 << GRID) - 1);
    }
}

/// Adds an image.
fn add_rows(t: &mut [Poly], image: &[Poly]) {
    for l in 0..K {
        ring::add_assign(&mut t[l], &image[l]);
    }
}

/// A ciphertext with its shared key.
type Link = (Vec<u8>, kem::Secret);

/// A party's run. Each step takes it by value, so no run is resumed. Its secrets lie on the heap, so a move leaves none
/// behind.
pub struct KeyGen {
    s: Setup,
    i: usize,
    round: u8,
    lasting: Box<Zeroizing<[u8; 64]>>,
    run: Box<Zeroizing<Digest>>,
    /// The holders of each seed that this party holds, with its dealer, and the seeds.
    held: Vec<u64>,
    dealers: Vec<usize>,
    seeds: Zeroizing<Vec<u8>>,
    /// The own encapsulations, to the other parties in order.
    sent: Vec<Link>,
    /// The digest that this party last sent to all, and the list of round 1 or 3 that came back.
    own: Digest,
    listed: Vec<u8>,
    sid: Digest,
    salt: Digest,
    rho: [u8; 32],
    /// The contribution, under its pad from the end of round 3 on, and the string that gives commitment and pad.
    part: Zeroizing<Vec<u8>>,
    sd: Box<Zeroizing<Digest>>,
}

/// What a step gives.
pub enum Next {
    /// The run and its next message.
    Send(Box<KeyGen>, Vec<u8>),
    /// The run ends with the record, a secret string and the last message. The caller writes the string to disk under
    /// the party and kid that named gives, then sends the message, and calls load once the certificate arrives.
    Certify(Vec<u8>, Zeroizing<Vec<u8>>, Vec<u8>),
}

impl KeyGen {
    fn draw<const N: usize>(&self, what: u8, x: usize) -> Zeroizing<[u8; N]> {
        secret(hash(b"pingo/key-draw", &[&self.run[..], &[what], &(x as u32).to_le_bytes()]))
    }

    /// A draw that names a digest. Its kind fixes the length of the input.
    fn draw_on<const N: usize>(&self, what: u8, x: &Digest) -> Zeroizing<[u8; N]> {
        secret(hash(b"pingo/key-draw", &[&self.run[..], &[what], x]))
    }

    fn others(&self) -> Vec<usize> {
        let mut out = Vec::with_capacity(self.s.row.n);
        for j in 0..self.s.row.n {
            if j != self.i {
                out.push(j);
            }
        }
        out
    }

    /// The hash of a label, a name, sender, receiver and more, then an encapsulation.
    fn keyed(
        label: &[u8],
        name: &Digest,
        from: usize,
        to: usize,
        more: &[u8],
        ct: &[u8],
        ss: &[u8; 32],
    ) -> Xof {
        hash(label, &[name, &number(from), &number(to), more, ct, ss])
    }

    fn pair_root(&self, j: usize) -> Zeroizing<Digest> {
        key::root(&self.sid, (1 << self.i) | (1 << j), &self.held, &self.seeds)
    }

    /// Round 1, for party i (from 0) on its lasting seed, the did that its host keeps for this seed, the description
    /// that it trusts and 64 fresh bytes. The message is cm, then a parcel for each other party. The bytes never repeat
    /// under one lasting seed.
    pub fn start(
        seed: &[u8; 64],
        served: &Digest,
        i: usize,
        description: &[u8],
        fresh: &[u8; 64],
    ) -> Result<(KeyGen, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            KeyGen::begin(Setup::read(description)?.serves(served)?.deal()?, seed, i, fresh)
        })
    }

    fn begin(s: Setup, seed: &[u8; 64], i: usize, fresh: &[u8; 64]) -> Result<(KeyGen, Vec<u8>), Abort> {
        if i >= s.row.n || s.keys[KEYS * i..KEYS * (i + 1)] != Zeroizing::new(enrol(seed))[..] {
            return Err(Abort::Refused);
        }
        let (mut held, mut dealers) = (space(s.ramp.held())?, space(s.ramp.held())?);
        for m in 0..s.seeds.len() {
            if (s.seeds[m].0 >> i) & 1 == 1 {
                held.push(s.seeds[m].0);
                dealers.push(s.seeds[m].1);
            }
        }
        let (seeds, mut out) = (room(32 * held.len(), 0)?, space(s.first(i))?);
        let mut k = KeyGen {
            run: Box::new(secret(hash(b"pingo/key-run", &[seed, &s.did, &number(i), fresh]))),
            lasting: Box::new(Zeroizing::new(*seed)),
            seeds,
            sent: Vec::with_capacity(s.row.n),
            part: Zeroizing::new(Vec::with_capacity(PART)),
            sd: Box::new(Zeroizing::new([0; 64])),
            round: 1,
            own: [0; 64],
            listed: Vec::new(),
            sid: [0; 64],
            salt: [0; 64],
            rho: [0; 32],
            held,
            dealers,
            s,
            i,
        };
        let coin = k.draw::<64>(0, 0);
        k.own = ct::open(hash(b"pingo/key-coin", &[&k.s.did, &number(i), &coin[..]]).digest64());
        for m in 0..k.held.len() {
            if k.dealers[m] == i {
                let drawn = k.draw::<32>(1, m);
                k.seeds[32 * m..32 * m + 32].copy_from_slice(&drawn[..]);
            }
        }
        out.extend_from_slice(&k.own);
        let others = k.others();
        for a in 0..others.len() {
            let j = others[a];
            let (ct, ss) = ext::encaps(k.s.kem(j), &k.draw(2, j)).ok_or(Abort::Refused)?;
            let mut pad = Self::keyed(b"pingo/key-pad", &k.s.did, i, j, &k.own, &ct, &ss).finish();
            out.extend_from_slice(&ct);
            let from = out.len();
            for m in 0..k.held.len() {
                if k.dealers[m] == i && (k.held[m] >> j) & 1 == 1 {
                    for b in 0..32 {
                        out.push(k.seeds[32 * m + b] ^ pad.byte());
                    }
                }
            }
            let tag = Self::keyed(b"pingo/key-tag", &k.s.did, i, j, &k.own, &ct, &ss).with(&out[from..]);
            out.extend_from_slice(&tag.digest32());
            k.sent.push((ct, ss));
        }
        Ok((k, out))
    }

    /// Takes the coordinator's reply to the last message.
    pub fn reply(mut self, msg: &[u8]) -> Result<Next, Abort> {
        ct::wiped!(STACK, {
            let out = match self.round {
                1 => self.compare(msg)?,
                2 => self.commit(msg)?,
                3 => self.open(msg)?,
                _ => {
                    let (kid, record, sig) = self.certify(msg)?;
                    let tag = tag(&kid, self.i, &self.seeds);
                    let mut stored = Zeroizing::new(space(2 + RECORD + self.seeds.len() + 32)?);
                    stored.extend_from_slice(&number(self.i));
                    stored.extend_from_slice(&record);
                    stored.extend_from_slice(&self.seeds);
                    stored.extend_from_slice(&tag[..]);
                    return Ok(Next::Certify(record, stored, sig));
                }
            };
            self.round += 1;
            Ok(Next::Send(Box::new(self), out))
        })
    }

    /// Reads the list of digests, in which the own one must stand.
    fn list(&mut self, r: &mut Reader) -> Result<(), Abort> {
        self.listed = r.take(64 * self.s.row.n)?.to_vec();
        if self.listed[64 * self.i..64 * self.i + 64] == self.own { Ok(()) } else { Err(Abort::Refused) }
    }

    /// Opens the parcel of j, and keeps its seeds.
    fn unseal(&mut self, r: &mut Reader, j: usize, kem: &[u8; 64]) -> Result<Link, Abort> {
        let i = self.i;
        let ct = r.take(KEM)?.to_vec();
        let sealed = copy(r.take(self.s.parcel(j, i) - KEM - 32)?)?;
        let (cm, ss) =
            (self.listed[64 * j..64 * j + 64].to_vec(), ext::decaps(kem, &ct).ok_or(Abort::Malformed)?);
        let tag = Self::keyed(b"pingo/key-tag", &self.s.did, j, i, &cm, &ct, &ss).with(&sealed);
        if !same(&secret::<32>(tag)[..], r.take(32)?) {
            return Err(Abort::Test);
        }
        let mut pad = Self::keyed(b"pingo/key-pad", &self.s.did, j, i, &cm, &ct, &ss).finish();
        unpad(&self.dealers, j, &sealed, &mut pad, &mut self.seeds);
        Ok((ct, ss))
    }

    fn unseal_all(&mut self, r: &mut Reader, others: &[usize], kem: &[u8; 64]) -> Result<Vec<Link>, Abort> {
        let mut got = Vec::with_capacity(others.len());
        for a in 0..others.len() {
            got.push(self.unseal(r, others[a], kem)?);
        }
        Ok(got)
    }

    /// The hash behind same, from one party to another, on the root of the pair with j.
    fn same_of(&self, from: usize, to: usize, j: usize, link: &Link) -> Xof {
        Self::keyed(b"pingo/key-same", &self.sid, from, to, &[], &link.0, &link.1)
            .with(&self.pair_root(j)[..])
    }

    /// Round 2, on all cm and a parcel from each other party. The message is the coin, then same for each other party.
    fn compare(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        let (mut r, i, others) = (Reader::new(msg), self.i, self.others());
        self.list(&mut r)?;
        let kem = secret::<64>(hash(b"pingo/enrol-kem", &[&self.lasting[..]]));
        let got = self.unseal_all(&mut r, &others, &kem)?;
        r.done()?;
        self.sid = hash(b"pingo/key-view", &[&self.s.did, &self.listed]).digest64();
        let mut out = self.draw::<64>(0, 0).to_vec();
        for a in 0..others.len() {
            out.extend_from_slice(&self.same_of(i, others[a], others[a], &got[a]).digest32());
        }
        Ok(out)
    }
}

impl KeyGen {
    /// Round 3, on all coins and same from each other party: the toss, the key check, and the contribution under a
    /// pad.
    fn commit(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        self.toss(msg)?;
        let carried = self.check()?;
        Ok(self.bind(&carried))
    }

    /// (G3), (G4) and the toss.
    fn toss(&mut self, msg: &[u8]) -> Result<(), Abort> {
        let (mut r, others) = (Reader::new(msg), self.others());
        let coins = r.take(64 * self.s.row.n)?;
        let sames = r.take(32 * others.len())?;
        r.done()?;
        if !self.opened(coins) || !self.agreed(&others, sames) {
            return Err(Abort::Test);
        }
        let mut toss = hash(b"pingo/key-toss", &[&self.sid, coins]).finish();
        toss.squeeze(&mut self.rho);
        toss.squeeze(&mut self.salt);
        Ok(())
    }

    /// (G3): each coin opens its commitment.
    fn opened(&self, coins: &[u8]) -> bool {
        for j in 0..self.s.row.n {
            if self.coin_of(j, &coins[64 * j..64 * j + 64]) != self.listed[64 * j..64 * j + 64] {
                return false;
            }
        }
        true
    }

    fn coin_of(&self, j: usize, coin: &[u8]) -> Digest {
        hash(b"pingo/key-coin", &[&self.s.did, &number(j), coin]).digest64()
    }

    /// (G4): each other party holds the same root of the pair.
    fn agreed(&self, others: &[usize], sames: &[u8]) -> bool {
        for a in 0..others.len() {
            let x = self.same_of(others[a], self.i, others[a], &self.sent[a]);
            if !same(&secret::<32>(x)[..], &sames[32 * a..32 * a + 32]) {
                return false;
            }
        }
        true
    }

    /// The commitment to sd, and the contribution on the carried sum under the pad of sd. sd names the own root, so
    /// runs on other names or seeds have other pads.
    fn bind(&mut self, carried: &[i64]) -> Vec<u8> {
        self.contribute(carried);
        let root = key::root(&self.sid, 1 << self.i, &self.held, &self.seeds);
        *self.sd = self.draw_on(3, &root);
        let mut s = sealing(&self.sid, self.i, &self.sd[..]);
        s.squeeze(&mut self.own);
        cover(&mut s, &mut self.part);
        self.own = ct::open(self.own);
        ct::open_slice(&self.part);
        let mut out = self.own.to_vec();
        out.extend_from_slice(&self.part);
        out
    }

    /// (G5): draws the held pieces and noises, and checks the rest in each set of T' parties that holds this one. It
    /// gives the sum of the pieces that this party carries into the key.
    fn check(&self) -> Result<Zeroizing<Vec<i64>>, Abort> {
        let (ramp, row) = (&self.s.ramp, &self.s.row);
        let (noises, mut good) = key::noises(ramp, [&self.sid, &self.salt], self.i, &self.held, &self.seeds)?;
        let mut rests = Rests::new(ramp, self.i, &self.held)?;
        let (mut pieces, mut lanes) = (room((L + K) * BLOCK, [0i32; 256])?, ramp.lanes()?);
        let mut carried = Zeroizing::new(vec![0i64; ramp::SIZE]);
        for from in (0..self.held.len()).step_by(BLOCK) {
            let to = self.held.len().min(from + BLOCK);
            let seeds = &self.seeds[32 * from..32 * to];
            good &= ramp.pieces(&self.sid, &self.salt, &self.held[from..to], seeds, &mut lanes, &mut pieces);
            for m in from..to {
                let out = &pieces[(L + K) * (m - from)..(L + K) * (m - from + 1)];
                rests.put(m, out);
                if self.dealers[m] == self.i {
                    for c in 0..ramp::SIZE {
                        carried[c] = carried[c].wrapping_add(out[c / 256][c % 256] as i64);
                    }
                }
            }
        }
        good = good && rests.check(&params::derive(row), &noises)?;
        if good { Ok(carried) } else { Err(Abort::Own) }
    }

    /// The contribution: 2^10 times the carried sum modulo 2^10 and its image modulo q, both under masks of pairs that
    /// cancel in the sums.
    fn contribute(&mut self, carried: &[i64]) {
        let step = key::inverse(1 << GRID);
        let mut fraction = Zeroizing::new(vec![0u32; ramp::SIZE]);
        let mut lifted = Zeroizing::new(vec![[0u32; 256]; L + K]);
        for c in 0..ramp::SIZE {
            fraction[c] = carried[c] as u32;
            lifted[c / 256][c % 256] = ring::mul(ring::reduce_signed(carried[c]), step);
        }
        let mut image = Zeroizing::new(image_of(&self.rho, &lifted));
        let others = self.others();
        for a in 0..others.len() {
            let (j, root) = (others[a], self.pair_root(others[a]));
            let pair = ((1u64 << self.i) | (1 << j)).to_le_bytes();
            let mut mask = hash(b"pingo/key-mask", &[&self.salt, &pair, &root[..]]).finish();
            let mut c = 0;
            while c < 256 * K {
                let low = mask.byte() as u32 | (mask.byte() as u32) << 8;
                let x = low | (mask.byte() as u32 & 0x7f) << 16;
                // A value that is kept does not depend on the number of tries.
                if ct::open(x < ring::Q) {
                    let y = image[c / 256][c % 256];
                    image[c / 256][c % 256] = if j > self.i { ring::add(y, x) } else { ring::sub(y, x) };
                    c += 1;
                }
            }
            let mut mask = hash(b"pingo/key-fraction", &[&self.salt, &pair, &root[..]]).finish();
            for c in 0..ramp::SIZE {
                let x = mask.byte() as u32 | (mask.byte() as u32) << 8;
                fraction[c] =
                    if j > self.i { fraction[c].wrapping_add(x) } else { fraction[c].wrapping_sub(x) };
            }
        }
        for c in 0..ramp::SIZE {
            fraction[c] &= (1 << GRID) - 1;
        }
        wire::pack(&fraction, GRID, &mut self.part);
        for j in 0..K {
            wire::pack(&image[j], 23, &mut self.part);
        }
    }

    /// Round 4, on all messages of round 3. The message is sd.
    fn open(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        self.entries(msg)?;
        Ok(self.sd.to_vec())
    }

    /// (G6): the own commitment and the own padded contribution stand at the own place.
    fn entries(&mut self, msg: &[u8]) -> Result<(), Abort> {
        let mut r = Reader::new(msg);
        self.listed = copy(r.take(ENTRY * self.s.row.n)?)?;
        r.done()?;
        let at = ENTRY * self.i;
        if self.listed[at..at + 64] == self.own && self.listed[at + 64..at + ENTRY] == self.part[..] {
            Ok(())
        } else {
            Err(Abort::Refused)
        }
    }

    /// The digest of the list of round 3.
    fn lst(&self) -> Digest {
        hash(b"pingo/key-list", &[&self.sid, &self.listed]).digest64()
    }

    /// The contribution of j, if sd opens its commitment.
    fn unpadded(&self, j: usize, sd: &[u8]) -> Result<Vec<u8>, Abort> {
        let (mut s, mut com, at) = (sealing(&self.sid, j, sd), [0; 64], ENTRY * j);
        s.squeeze(&mut com);
        if com != self.listed[at..at + 64] {
            return Err(Abort::Test);
        }
        let mut part = self.listed[at + 64..at + ENTRY].to_vec();
        cover(&mut s, &mut part);
        Ok(part)
    }

    /// Round 5, on all sd. It gives the key's identifier, the record, and as its message a signature.
    fn certify(&self, msg: &[u8]) -> Result<(Digest, Vec<u8>, Vec<u8>), Abort> {
        let record = self.summed(msg)?;
        let g = Group::read(&self.s.row, &self.s.did, &record)?;
        let sig = self.signed(&g.kid)?;
        Ok((g.kid, record, sig))
    }

    /// (G7) and the record.
    fn summed(&self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        let mut r = Reader::new(msg);
        let (mut steps, mut t) = (vec![0u32; ramp::SIZE], vec![[0u32; 256]; K]);
        for j in 0..self.s.row.n {
            let op = self.unpadded(j, r.take(64)?)?;
            let part = wire::unpack(&op[..FRACTION], GRID, ramp::SIZE)?;
            add_steps(&mut steps, &part);
            let image = key::image(&op[FRACTION..FRACTION + IMAGE])?;
            add_rows(&mut t, &image);
        }
        r.done()?;
        let (step, mut phi) = (key::inverse(1 << GRID), vec![[0u32; 256]; L + K]);
        for c in 0..ramp::SIZE {
            phi[c / 256][c % 256] = ring::mul(steps[c], step);
        }
        let less = image_of(&self.rho, &phi);
        for l in 0..K {
            ring::sub_assign(&mut t[l], &less[l]);
        }
        let lst = self.lst();
        Ok(key::record([&self.s.did, &self.sid, &lst, &self.salt], &self.rho, &steps, &t))
    }

    /// The signature of a certificate, under a hedge that names kid.
    fn signed(&self, kid: &Digest) -> Result<Vec<u8>, Abort> {
        let identity = secret::<32>(hash(b"pingo/enrol-identity", &[&self.lasting[..]]));
        ext::sign(&identity, CONTEXT, &certifies(kid, self.i), &self.draw_on(4, kid)).ok_or(Abort::Own)
    }
}

/// What a run holds after its toss.
#[cfg(feature = "parts")]
pub struct Tossed<'a> {
    /// The parameters of pieces.
    pub ramp: &'a Ramp,
    /// sid, the salt and rho.
    pub names: (&'a Digest, &'a Digest, &'a [u8; 32]),
    /// The holders and the dealer of each held seed.
    pub held: (&'a [u64], &'a [usize]),
    /// The seeds.
    pub seeds: &'a [u8],
}

/// A run in parts, for crates that add to the steps. It keeps no round: the caller keeps the order, ends the run at a
/// refusal and wipes the stack.
#[cfg(feature = "parts")]
pub struct Parted(KeyGen);

#[cfg(feature = "parts")]
impl Parted {
    /// Round 1, with another digest in place of that of the description, which names none of its forms. The caller
    /// tests that the lasting seed serves this digest.
    pub fn start_under(
        seed: &[u8; 64],
        i: usize,
        description: &[u8],
        did: &Digest,
        fresh: &[u8; 64],
    ) -> Result<(Parted, Vec<u8>), Abort> {
        let mut s = Setup::read(description)?.deal()?;
        if s.did == *did || bound::names(description, did)? {
            return Err(Abort::Refused);
        }
        s.did = *did;
        let (run, out) = KeyGen::begin(s, seed, i, fresh)?;
        Ok((Parted(run), out))
    }

    /// Round 2.
    pub fn part_compare(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        self.0.compare(msg)
    }

    /// Round 3 up to the toss.
    pub fn part_toss(&mut self, msg: &[u8]) -> Result<(), Abort> {
        self.0.toss(msg)
    }

    /// What the run holds.
    pub fn tossed(&self) -> Tossed<'_> {
        let k = &self.0;
        let (names, held) = ((&k.sid, &k.salt, &k.rho), (&k.held[..], &k.dealers[..]));
        Tossed { ramp: &k.s.ramp, names, held, seeds: &k.seeds }
    }

    /// Round 3 after the key check.
    pub fn part_bind(&mut self, carried: &[i64]) -> Vec<u8> {
        self.0.bind(carried)
    }

    /// Round 4.
    pub fn part_open(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        self.0.open(msg)
    }

    /// The contribution of j, once round 4 has run, if sd opens its commitment.
    pub fn part_contribution(&self, j: usize, sd: &[u8]) -> Result<Vec<u8>, Abort> {
        self.0.unpadded(j, sd)
    }
}

/// (G0) and (G8), which give the row.
#[cfg(feature = "parts")]
pub fn certified(description: &[u8], kid: &Digest, certificate: &[u8]) -> Result<Row, Abort> {
    let s = Setup::read(description)?;
    s.certified(kid, certificate)?;
    Ok(s.row)
}

/// A x_1 + x_2 modulo q, for the matrix of rho.
pub fn image_of(rho: &[u8; 32], x: &[Poly]) -> Vec<Poly> {
    let mut out = vec![[0u32; 256]; K];
    mldsa::sample::expand_a(mldsa::Set::MlDsa65, rho).times(&x[..L], &mut out);
    for l in 0..K {
        ring::add_assign(&mut out[l], &x[L + l]);
    }
    out
}

/// The replies to a round: for each party the values sent to all, then those sent to it. A message holds head bytes
/// for all, then a part for each other party in order: its parcel if part is None, and else this many bytes.
fn sorted(s: &Setup, messages: &[Vec<u8>], head: usize, part: Option<usize>) -> Result<Vec<Vec<u8>>, Abort> {
    let n = messages.len();
    let (mut lens, mut out) = (zeros(n * n, 0)?, space(n)?);
    for i in 0..n {
        let mut len = head;
        for j in 0..n {
            if j != i {
                lens[n * i + j] = part.unwrap_or_else(|| s.parcel(i, j));
                len += lens[n * i + j];
            }
        }
        if messages[i].len() != len {
            return Err(Abort::Malformed);
        }
    }
    for j in 0..n {
        let mut len = head * n;
        for i in 0..n {
            len += lens[n * i + j];
        }
        let mut reply = space(len)?;
        for i in 0..n {
            reply.extend_from_slice(&messages[i][..head]);
        }
        out.push(reply);
    }
    for i in 0..n {
        let mut at = head;
        for j in 0..n {
            out[j].extend_from_slice(&messages[i][at..at + lens[n * i + j]]);
            at += lens[n * i + j];
        }
    }
    Ok(out)
}

/// The coordinator of key generation. It holds no secret.
pub struct Relay {
    s: Setup,
    round: usize,
}

impl Relay {
    /// For a description.
    pub fn new(description: &[u8]) -> Result<Relay, Abort> {
        Ok(Relay { s: Setup::read(description)?.deal()?, round: 0 })
    }

    /// Takes the messages of all parties, and gives each the values sent to all, then those sent to it. A refusal
    /// changes nothing.
    pub fn round(&mut self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let n = self.s.row.n;
        if messages.len() != n || self.round >= 5 {
            return Err(Abort::Refused);
        }
        let part = [None, Some(32), Some(0), Some(0), Some(0)][self.round];
        let out = sorted(&self.s, messages, HEADS[self.round], part)?;
        self.round += 1;
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    type Change<'a> = &'a dyn Fn(usize, &mut [KeyGen], &mut Vec<Vec<u8>>, bool);

    /// Runs five parties. change sees the round, the runs, their messages and then the replies, and may alter both.
    /// It gives the first refusal, with its round and party. At the end a false certificate or store fails and changes nothing.
    fn run(fresh: u8, change: Change) -> Option<(usize, usize, Abort)> {
        let row = params::row(5, 5, 3).unwrap();
        let own: Vec<[u8; 64]> = (0..5).map(|i| [i; 64]).collect();
        let description = describe(&row, &own.iter().map(enrol).collect::<Vec<_>>()).unwrap();
        let start =
            |i: usize| KeyGen::start(&own[i], &digest(&description), i, &description, &[fresh; 64]).unwrap();
        let (mut runs, mut sent): (Vec<_>, Vec<_>) = (0..5).map(start).unzip();
        let (mut relay, mut disks) = (Relay::new(&description).unwrap(), Vec::new());
        for round in 1..5 {
            change(round, &mut runs, &mut sent, false);
            let mut replies = relay.round(&sent).unwrap();
            sent.append(&mut replies);
            change(round, &mut runs, &mut sent, true);
            let replies = sent.split_off(5);
            sent.clear();
            for (i, k) in core::mem::take(&mut runs).into_iter().enumerate() {
                match k.reply(&replies[i]) {
                    Ok(Next::Send(k, out)) => (runs.push(*k), sent.push(out)).0,
                    Ok(Next::Certify(_, stored, out)) => (disks.push(stored), sent.push(out)).0,
                    Err(e) => return Some((round, i, e)),
                }
            }
        }
        let certificate = relay.round(&sent).unwrap().swap_remove(0);
        let mut other = certificate.clone();
        other.rotate_left(SIGNATURE);
        // A load of a string that is filed under its own head.
        let load = |description: &[u8], stored: &[u8], certificate: &[u8]| {
            let (i, kid, _) = named(stored).unwrap();
            load(description, (&kid, i), stored, certificate)
        };
        for stored in &mut disks {
            assert_eq!(load(&description, stored, &other).err(), Some(Abort::Test));
            assert!(load(&description, stored, &certificate).is_ok());
            // Another party, a changed seed and a changed tag.
            for at in [0, 2 + RECORD, stored.len() - 33, stored.len() - 1] {
                stored[at] ^= 1;
                assert_eq!(load(&description, stored, &certificate).err(), Some(Abort::Test));
                stored[at] ^= 1;
            }
            assert!(load(&description, &stored[..RECORD + 33], &certificate).is_err());
        }
        // Each signature, and the length of the certificate.
        for j in 0..5 {
            let mut other = certificate.clone();
            other[SIGNATURE * j + 70] ^= 1;
            assert_eq!(load(&description, &disks[0], &other).err(), Some(Abort::Test));
        }
        for len in [5 * SIGNATURE - 1, 5 * SIGNATURE + 1] {
            let mut other = certificate.clone();
            other.resize(len, 0);
            assert_eq!(load(&description, &disks[0], &other).err(), Some(Abort::Malformed));
        }
        assert_eq!(relay.round(&sent).err(), Some(Abort::Refused));
        None
    }

    /// Party 0 seals another seed to party 1, under a true tag. Party 0 is the first to compare roots with party 1.
    #[test]
    fn a_dealer_of_two_seeds_is_stopped_before_the_toss() {
        assert_eq!(run(1, &|_, _, _, _| {}), None);
        let split = |round: usize, runs: &mut [KeyGen], sent: &mut Vec<Vec<u8>>, replies: bool| {
            if round == 1 && !replies {
                let (k, end) = (&runs[0], 64 + runs[0].s.parcel(0, 1));
                sent[0][64 + KEM] ^= 1;
                let tag = KeyGen::keyed(b"pingo/key-tag", &k.s.did, 0, 1, &k.own, &k.sent[0].0, &k.sent[0].1);
                let tag = tag.with(&sent[0][64 + KEM..end - 32]).digest32();
                sent[0][end - 32..end].copy_from_slice(&tag);
            }
        };
        assert_eq!(run(1, &split), Some((2, 0, Abort::Test)));
    }

    /// The coordinator returns to party 0 its own values in place of its peers'.
    #[test]
    fn a_reflected_comparison_is_refused() {
        let reflect = |round: usize, _: &mut [KeyGen], all: &mut Vec<Vec<u8>>, replies: bool| {
            if round == 2 && replies {
                let own = all[0][64..].to_vec();
                all[5][320..].copy_from_slice(&own);
            }
        };
        assert_eq!(run(1, &reflect), Some((2, 0, Abort::Test)));
    }

    /// The message of round 3 for a contribution under sd.
    fn entry(sid: &Digest, j: usize, sd: &[u8], part: &[u8]) -> Vec<u8> {
        let (mut s, mut out) = (sealing(sid, j, sd), [&[0; 64], part].concat());
        s.squeeze(&mut out[..64]);
        cover(&mut s, &mut out[64..]);
        out
    }

    /// What a message of round 3 holds, if sd is the string behind it.
    fn read(sid: &Digest, j: usize, sd: &[u8], message: &[u8]) -> Vec<u8> {
        entry(sid, j, sd, &message[64..]).split_off(64)
    }

    /// Makes a run hold another message of round 3.
    fn rebind(k: &mut KeyGen, sd: &Digest, part: &[u8]) -> Vec<u8> {
        let out = entry(&k.sid, k.i, sd, part);
        **k.sd = *sd;
        k.own.copy_from_slice(&out[..64]);
        k.part.copy_from_slice(&out[64..]);
        out
    }

    /// The coordinator lists commitments to contributions of its own, and then opens them. The own commitment is
    /// missing, so the run ends. With that test left out, all parties sign a key that the coordinator chose.
    #[test]
    fn a_planted_key_is_refused() {
        let plant = |tested: bool| {
            move |round: usize, runs: &mut [KeyGen], all: &mut Vec<Vec<u8>>, replies: bool| {
                if round == 3 && replies {
                    let list: Vec<_> = (0..5).map(|j| entry(&runs[0].sid, j, &[0; 64], &[0; PART])).collect();
                    all[5..].fill(list.concat());
                    runs.iter_mut().filter(|_| !tested).for_each(|k| drop(rebind(k, &[0; 64], &[0; PART])));
                } else if round == 4 && replies {
                    all[5..].fill(vec![0; 5 * 64]);
                }
            }
        };
        assert_eq!(run(1, &plant(true)), Some((3, 0, Abort::Refused)));
        assert_eq!(run(1, &plant(false)), None);
    }

    /// The coordinator names strings of its own behind the padded values of the parties 0 to 3, and party 4 cancels
    /// what they open to. The false commitments stand in the list of round 3, or the true ones stay. Either play is
    /// refused, and with its test made to pass all certify fraction and t of zero.
    #[test]
    fn false_strings_behind_true_values_are_refused() {
        for (listed, tested) in [(true, true), (true, false), (false, true), (false, false)] {
            let (kept, seen) = (core::cell::RefCell::new(Vec::new()), core::cell::Cell::new(false));
            let end = run(1, &|round, runs, all, replies| {
                if round == 3 && replies {
                    let (sid, mut list, mut parts) = (runs[4].sid, all[5].clone(), Vec::new());
                    for j in 0..4 {
                        let opens = |x: &u8| read(&sid, j, &[*x; 64], &all[j]);
                        let x = (0..255).find(|x| key::image(&opens(x)[FRACTION..]).is_ok()).unwrap();
                        let com: Digest = entry(&sid, j, &[x; 64], &[])[..].try_into().unwrap();
                        if listed {
                            list[ENTRY * j..ENTRY * j + 64].copy_from_slice(&com);
                            runs[j].own = if tested { runs[j].own } else { com };
                        }
                        parts.push(opens(&x));
                        kept.borrow_mut().push(([x; 64], com));
                    }
                    list[ENTRY * 4..].copy_from_slice(&rebind(&mut runs[4], &[9; 64], &cancel(&parts)));
                    all[5..].fill(list);
                } else if round == 4 && replies {
                    for (j, (sd, com)) in kept.borrow().iter().enumerate() {
                        all[5..].iter_mut().for_each(|r| r[64 * j..64 * j + 64].copy_from_slice(sd));
                        let pass = |k: &mut KeyGen| k.listed[ENTRY * j..ENTRY * j + 64].copy_from_slice(com);
                        runs.iter_mut().filter(|_| !tested).for_each(pass);
                    }
                    seen.set(runs[0].summed(&all[5]).is_ok_and(|r| r[288..] == [0; PART]));
                }
            });
            let stop = if listed { (3, 0, Abort::Refused) } else { (4, 0, Abort::Test) };
            assert_eq!((end, seen.get()), (tested.then_some(stop), !tested));
        }
    }

    /// The contribution that takes the sums of these to zero.
    fn cancel(parts: &[Vec<u8>]) -> Vec<u8> {
        let (mut steps, mut t, mut out) = (vec![0u32; ramp::SIZE], vec![0u32; 256 * K], Vec::new());
        for part in parts {
            let (low, high) = part.split_at(FRACTION);
            let (low, high) = (wire::unpack(low, GRID, ramp::SIZE), wire::unpack(high, 23, 256 * K));
            steps.iter_mut().zip(low.unwrap()).for_each(|(x, y)| *x = x.wrapping_sub(y) & 1023);
            t.iter_mut().zip(high.unwrap()).for_each(|(x, y)| *x = ring::sub(*x, y % ring::Q));
        }
        wire::pack(&steps, GRID, &mut out);
        wire::pack(&t, 23, &mut out);
        out
    }

    /// A commitment names run and place, so a copy at another place opens to nothing.
    #[test]
    fn a_copied_message_does_not_open() {
        let copy = |round: usize, runs: &mut [KeyGen], sent: &mut Vec<Vec<u8>>, replies: bool| {
            if round == 3 && !replies {
                sent[4] = sent[3].clone();
                (runs[4].own, **runs[4].sd) = (runs[3].own, **runs[3].sd);
                runs[4].part.copy_from_slice(&sent[3][64..]);
            }
        };
        assert_eq!(run(1, &copy), Some((4, 0, Abort::Test)));
        assert!(entry(&[0; 64], 0, &[0; 64], &[]) != entry(&[1; 64], 0, &[0; 64], &[]));
    }

    /// The top bit of the first coefficient of a padded fraction, which adds 512 modulo 1,024 under any pad.
    const TOP: usize = 64 + 1;

    /// The coordinator shifts the padded value of party 2 in all lists. Its commitment stays, so only the test of the
    /// own padded value stops the run. With that test left out, all parties sign the shifted key.
    #[test]
    fn the_own_padded_value_must_stand() {
        let shift = |tested: bool| {
            move |round: usize, runs: &mut [KeyGen], all: &mut Vec<Vec<u8>>, replies: bool| {
                if round == 3 && replies {
                    all[5..].iter_mut().for_each(|list| list[2 * ENTRY + TOP] ^= 2);
                    runs[2].part[TOP - 64] ^= if tested { 0 } else { 2 };
                }
            }
        };
        assert_eq!(run(1, &shift(true)), Some((3, 2, Abort::Refused)));
        assert_eq!(run(1, &shift(false)), None);
    }

    /// The records of five runs, after change has seen the lists of round 3.
    fn records(change: &dyn Fn(usize, &mut Vec<u8>)) -> Vec<Vec<u8>> {
        let seen = core::cell::RefCell::new(Vec::new());
        let _ = run(1, &|round, runs, all, replies| {
            if round == 3 && replies {
                (0..5).for_each(|i| change(i, &mut all[5 + i]));
            } else if round == 4 && replies {
                *seen.borrow_mut() = (0..5).map(|i| runs[i].summed(&all[5 + i]).unwrap()).collect();
                all[5].clear();
            }
        });
        seen.into_inner()
    }

    /// The coordinator shifts, for each party, the padded value of its neighbour. All pass their tests and sum to one
    /// shifted key, and their records differ in lst alone, so no certificate stands.
    #[test]
    fn the_list_names_the_padded_values() {
        let (plain, moved) = (records(&|_, _| {}), records(&|i, list| list[(i + 1) % 5 * ENTRY + TOP] ^= 2));
        for i in 0..5 {
            assert_eq!(plain[i], plain[0]);
            assert_eq!((&moved[i][..128], &moved[i][192..]), (&moved[0][..128], &moved[0][192..]));
            assert!(moved[i][192..] != plain[0][192..]);
            assert!((0..i).all(|j| moved[i][128..192] != moved[j][128..192]));
        }
    }

    /// Party 4 reads the messages of round 3 under guessed strings, and then commits to a contribution that would
    /// cancel what it read. It gives the fraction and t of the record, and all sd.
    fn rush(fresh: u8, old: bool, guess: &dyn Fn(&KeyGen) -> Digest) -> (Vec<u8>, Vec<Digest>) {
        let seen = core::cell::RefCell::new((Vec::new(), Vec::new()));
        let end = run(1, &|round, runs, all, replies| {
            if round == 1 && !replies {
                let head = describe(&runs[0].s.row, &[]).unwrap();
                let description = [&head[..], &runs[0].s.keys].concat();
                (runs[4], all[4]) =
                    KeyGen::start(&[4; 64], &digest(&description), 4, &description, &[fresh; 64]).unwrap();
            } else if round == 3 && !replies {
                let mut parts = Vec::new();
                for j in 0..4 {
                    if old {
                        let (part, sd) =
                            (read(&runs[j].sid, j, &runs[j].sd[..], &all[j]), runs[j].draw(3, 0));
                        all[j] = rebind(&mut runs[j], &sd, &part);
                    }
                    parts.push(read(&runs[j].sid, j, &guess(&runs[j]), &all[j]));
                }
                all[4] = rebind(&mut runs[4], &[9; 64], &cancel(&parts));
            } else if round == 4 && replies {
                let record = runs[0].summed(&all[5]).unwrap();
                *seen.borrow_mut() = (record[288..].to_vec(), all[5].as_chunks().0.to_vec());
            }
        });
        assert_eq!(end, None);
        seen.into_inner()
    }

    /// A cheater that knew the pads would set fraction and t to zero, and all would certify this key.
    #[test]
    fn the_pad_hides_the_contribution() {
        assert!(rush(2, false, &|_| [0; 64]).0 != [0; PART]);
        assert_eq!(rush(2, false, &|k| **k.sd).0, [0; PART]);
    }

    /// All honest parties repeat their bytes, and the cheater does not, so the second run has another name. Strings
    /// that read the run alone repeat, and the first run shows them. Strings that name the own root do not.
    #[test]
    fn sd_names_the_own_root() {
        for old in [false, true] {
            let first = rush(2, old, &|_| [0; 64]).1;
            assert_eq!(rush(3, old, &|k| first[k.i]).0 == [0; PART], old);
        }
    }

    /// A dealer that seals another seed under the same name moves the root of the receiver, and so its sd.
    #[test]
    fn another_seed_gives_another_pad() {
        run(1, &|round, runs, _, replies| {
            if round == 3 && !replies {
                let (k, zero) = (&mut runs[1], [0; ramp::SIZE]);
                let mut again = |flip: u8| {
                    k.seeds[0] ^= flip;
                    k.part.clear();
                    (k.bind(&zero)[..64].to_vec(), **k.sd)
                };
                let (a, b, c) = (again(0), again(1), again(1));
                assert!(a == c && a.0 != b.0 && a.1 != b.1);
            }
        });
    }

    /// One run signs two names under two hedges, and one name under one.
    #[test]
    fn the_hedge_names_kid() {
        run(1, &|round, runs, _, replies| {
            if round == 1 && !replies {
                let (k, identity) = (&runs[0], secret::<32>(hash(b"pingo/enrol-identity", &[&[0; 64]])));
                let sign = |kid, rnd: &[u8; 32]| ext::sign(&identity, CONTEXT, &certifies(kid, 0), rnd);
                let (a, b) = (k.draw_on::<32>(4, &[1; 64]), k.draw_on::<32>(4, &[2; 64]));
                assert!(*a != *b);
                assert_eq!(k.signed(&[1; 64]).ok(), sign(&[1; 64], &a));
                assert_eq!(k.signed(&[2; 64]).ok(), sign(&[2; 64], &b));
                assert!(k.signed(&[2; 64]).ok() != sign(&[2; 64], &a));
            }
        });
    }

    #[test]
    fn each_reply_has_its_length() {
        for at in 1..5 {
            for long in [true, false] {
                let change = |round: usize, _: &mut [KeyGen], all: &mut Vec<Vec<u8>>, replies: bool| {
                    if round == at && replies {
                        let len = all[7].len();
                        all[7].resize(if long { len + 1 } else { len - 1 }, 0);
                    }
                };
                assert_eq!(run(1, &change), Some((at, 2, Abort::Malformed)));
            }
        }
    }

    #[test]
    fn the_relay_tests_count_and_lengths() {
        run(1, &|round, runs, sent, replies| {
            if !replies {
                let head = describe(&runs[0].s.row, &[]).unwrap();
                let mut relay = Relay::new(&[&head[..], &runs[0].s.keys].concat()).unwrap();
                relay.round = round - 1;
                assert_eq!(relay.round(&sent[..4]).err(), Some(Abort::Refused));
                sent[4].push(0);
                assert_eq!(relay.round(sent).err(), Some(Abort::Malformed));
                sent[4].pop();
                assert!(relay.round(sent).is_ok());
            }
        });
    }

    /// Party 4 commits to a contribution whose image begins with q, or with q - 1.
    #[test]
    fn an_opened_image_lies_below_q() {
        for (value, end) in [(ring::Q - 1, None), (ring::Q, Some((4, 0, Abort::Malformed)))] {
            let change = |round: usize, runs: &mut [KeyGen], sent: &mut Vec<Vec<u8>>, replies: bool| {
                if round == 3 && !replies {
                    let (k, sd) = (&runs[4], **runs[4].sd);
                    let mut part = read(&k.sid, 4, &sd, &sent[4]);
                    part[FRACTION..FRACTION + 3].copy_from_slice(&value.to_le_bytes()[..3]);
                    sent[4] = rebind(&mut runs[4], &sd, &part);
                }
            };
            assert_eq!(run(1, &change), end);
        }
    }

    #[test]
    fn a_failed_draw_ends_the_run_and_the_load() {
        let row = params::row(5, 5, 3).unwrap();
        let record = key::record([&[1; 64]; 4], &[2; 32], &[0; ramp::SIZE], &[[0; 256]; K]);
        for spoil in 0..3 {
            let end = run(1, &|_, runs, _, _| runs[3].s.ramp.spoil = spoil);
            assert_eq!(end, (spoil > 0).then_some((2, 3, Abort::Own)));
            let mut g = Group::read(&row, &[1; 64], &record).unwrap();
            g.ramp.spoil = spoil;
            let store = Store::new(Arc::new(g), 0, vec![7; 32 * 6]).unwrap();
            assert_eq!(store.shares(&[0b111]).err(), (spoil > 0).then_some(Abort::Own));
        }
    }

    /// A call of Encaps, Decaps or Sign that gives no value ends the run at its step.
    #[test]
    fn a_call_with_no_value_ends_the_run() {
        let keys: Vec<_> = (0..5).map(|i| enrol(&[i; 64])).collect();
        let description = describe(&params::row(5, 5, 3).unwrap(), &keys).unwrap();
        let start = || KeyGen::start(&[1; 64], &digest(&description), 1, &description, &[1; 64]).err();
        ext::SILENT.set(1);
        assert_eq!(start(), Some(Abort::Refused));
        ext::SILENT.set(0);
        assert_eq!(start(), None);
        for (call, at, end) in [(2, 1, Abort::Malformed), (3, 4, Abort::Own)] {
            let out = run(1, &|round, _, _, _| ext::SILENT.set(if round == at { call } else { 0 }));
            ext::SILENT.set(0);
            assert_eq!(out, Some((at, 0, end)));
        }
    }

    /// The key check at the parties past T: a failed piece, a failed noise and a rest that fails under a smaller B.
    #[test]
    fn the_check_reaches_the_last_parties() {
        let row = params::row(5, 7, 3).unwrap();
        let own: Vec<[u8; 64]> = (0..7).map(|i| [i; 64]).collect();
        let description = describe(&row, &own.iter().map(enrol).collect::<Vec<_>>()).unwrap();
        for (i, fault) in [(5, 0), (5, 1), (5, 2), (5, 3), (6, 0), (6, 1), (6, 2), (6, 3)] {
            let start =
                |i: usize| KeyGen::start(&own[i], &digest(&description), i, &description, &[1; 64]).unwrap();
            let (runs, sent): (Vec<_>, Vec<_>) = (0..7).map(start).unzip();
            let mut relay = Relay::new(&description).unwrap();
            let step = |(k, reply): (KeyGen, Vec<u8>)| match k.reply(&reply) {
                Ok(Next::Send(k, out)) => (*k, out),
                _ => panic!("a message"),
            };
            let (mut runs, sent): (Vec<_>, Vec<_>) =
                runs.into_iter().zip(relay.round(&sent).unwrap()).map(step).unzip();
            let mut k = runs.swap_remove(i);
            if fault == 3 {
                k.s.row.b = 550
            } else {
                k.s.ramp.spoil = fault
            }
            assert_eq!(k.reply(&relay.round(&sent).unwrap()[i]).err(), (fault > 0).then_some(Abort::Own));
        }
    }

    #[test]
    fn a_run_starts_on_the_large_rows() {
        for (t, n) in [(13, 19), (17, 25)] {
            let keys: Vec<_> = (0..n).map(|i| enrol(&[i as u8; 64])).collect();
            let description = describe(&params::row(t, n, t).unwrap(), &keys).unwrap();
            assert_eq!(KeyGen::start(&[1; 64], &digest(&description), 1, &description, &[0; 64]).err(), None);
        }
    }

    /// A rest that fails the check, here under a smaller B, ends the run before any image is bound.
    #[test]
    fn a_failed_check_sends_nothing() {
        assert_eq!(run(1, &|_, runs, _, _| runs[3].s.row.b = 550), Some((2, 3, Abort::Own)));
    }
}

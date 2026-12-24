//! Key generation with no dealer (proofs/glaze-helpers-whole.md, section 1): the five rounds of pingo, on seeds
//! for all groups of g parties. The coordinator relays all messages.
use crate::Abort;
use crate::STACK;
use crate::key;
use crate::key::Group;
use crate::key::Store;
use crate::pieces;
use crate::pieces::Held;
use crate::pieces::Laws;
use crate::rows;
use crate::rows::Plan;
use mldsa::keccak::Stream;
use mldsa::keccak::Xof;
use mldsa::ring;
use mldsa::ring::Poly;
use pingo::ext;
use pingo::ext::IDENTITY;
use pingo::ext::KEM;
use pingo::ext::SIGNATURE;
use pingo::hash::Digest;
use pingo::key as base;
use pingo::key::IMAGE;
pub use pingo::keygen::digest;
pub use pingo::keygen::enrol;
use pingo::keygen::image_of;
use pingo::memory::copy;
use pingo::memory::room;
use pingo::memory::space;
use pingo::memory::zeros;
use pingo::params::K;
use pingo::params::L;
use pingo::ramp;
use pingo::ramp::GRID;
use pingo::shape;
use pingo::wire;
use pingo::wire::Reader;
use std::sync::Arc;
use zeroize::Zeroizing;

/// Bytes of one party's keys.
const KEYS: usize = IDENTITY + KEM;
/// The context of the signatures of a certificate.
const CONTEXT: &[u8] = b"pingo/certify";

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
    pingo::hash::number(i)
}

/// Whether two strings of one length are equal, with no early exit. The answer is opened.
fn same(a: &[u8], b: &[u8]) -> bool {
    let mut d = 0;
    for i in 0..a.len() {
        d |= a[i] ^ b[i];
    }
    ct::open(core::hint::black_box(d) == 0)
}

/// Whether each entry has the length of a party's keys, since the bytes of a description do not part the entries.
fn whole(keys: &[Vec<u8>]) -> bool {
    let mut ok = true;
    for j in 0..keys.len() {
        ok &= keys[j].len() == KEYS;
    }
    ok
}

/// Makes room for more bytes, which the allocator may refuse.
fn reserve(out: &mut Vec<u8>, more: usize) -> Result<(), Abort> {
    if out.try_reserve_exact(more).is_ok() { Ok(()) } else { Err(Abort::Own) }
}

/// Appends bytes in such room.
fn append(out: &mut Vec<u8>, more: &[u8]) -> Result<(), Abort> {
    reserve(out, more.len())?;
    out.extend_from_slice(more);
    Ok(())
}

/// The description of a group: its head and the keys of each party. It must reach parties and verifiers over a
/// channel that they trust.
pub fn describe(plan: &Plan, keys: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
    if !whole(keys) || keys.len() != plan.row().base.n {
        return Err(Abort::Malformed);
    }
    let mut out = plan.bytes();
    reserve(&mut out, KEYS * keys.len())?;
    for j in 0..keys.len() {
        out.extend_from_slice(&keys[j]);
    }
    Ok(out)
}

/// What a description fixes.
struct Setup {
    plan: Plan,
    n: usize,
    did: Digest,
    keys: Vec<u8>,
    /// The holders of each seed, and its dealer.
    seeds: Vec<(u64, usize)>,
    /// At i N + j, the count of seeds that i deals and j holds.
    counts: Vec<usize>,
}

impl Setup {
    /// (G0). The seeds are listed by deal.
    fn read(description: &[u8]) -> Result<Setup, Abort> {
        let (plan, keys) = Setup::fields(description)?;
        let n = plan.row().base.n;
        let s = Setup { plan, n, did: digest(description), keys, seeds: Vec::new(), counts: vec![0; n * n] };
        for j in 0..n {
            if !s.fine(j) {
                return Err(Abort::Refused);
            }
        }
        Ok(s)
    }

    /// The head and the keys of all parties.
    fn fields(description: &[u8]) -> Result<(Plan, Vec<u8>), Abort> {
        let mut r = Reader::new(description);
        let plan = Plan::read(&mut r)?;
        let keys = copy(r.take(KEYS * plan.row().base.n)?)?;
        r.done()?;
        Ok((plan, keys))
    }

    /// Bytes of a contribution: the masked fraction, if pieces have one, and the masked image.
    fn part(&self) -> usize {
        key::fraction_len(self.plan.row()) + IMAGE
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
        let (holders, g) = (self.plan.seeded()?, self.plan.level());
        self.seeds = space(holders.len())?;
        for m in 0..holders.len() {
            let dealer = rows::member(holders[m], m % g);
            for j in 0..self.n {
                self.counts[dealer * self.n + j] += (holders[m] >> j) as usize & 1;
            }
            self.seeds.push((holders[m], dealer));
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
        KEM + 32 * self.counts[i * self.n + j] + 32
    }

    /// Bytes of the message of i in round 1.
    fn first(&self, i: usize) -> usize {
        let mut len = 64;
        for j in 0..self.n {
            if j != i {
                len += self.parcel(i, j);
            }
        }
        len
    }

    /// (G8): the signature of each party verifies on kid and the party's number.
    fn certified(&self, kid: &Digest, certificate: &[u8]) -> Result<(), Abort> {
        if certificate.len() != SIGNATURE * self.n {
            return Err(Abort::Malformed);
        }
        for j in 0..self.n {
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
    if base::kid(record) != *kid {
        return Err(Abort::Refused);
    }
    let s = Setup::read(description)?;
    if record.len() != key::record_len(s.plan.row()) {
        return Err(Abort::Malformed);
    }
    s.certified(kid, certificate)?;
    Group::read(&s.plan, &s.did, record)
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
        let (len, mut r) = (record_of(description)?, Reader::new(stored));
        let (i, record) = (r.number()?, r.take(len)?);
        let seeds = r.take(stored.len().saturating_sub(2 + len + 32))?;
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

/// Bytes of a record on a description.
fn record_of(description: &[u8]) -> Result<usize, Abort> {
    Ok(key::record_len(Plan::read(&mut Reader::new(description))?.row()))
}

/// The public head of such a string: party, kid and record. It reads the head of the description alone, and tests
/// nothing in the record, no tag and no certificate.
pub fn named(description: &[u8], stored: &[u8]) -> Result<(usize, Digest, Vec<u8>), Abort> {
    let (len, mut r) = (record_of(description)?, Reader::new(stored));
    let (i, record) = (r.number()?, r.take(len)?);
    Ok((i, base::kid(record), record.to_vec()))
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
    for c in 0..steps.len() {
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
        let mut out = Vec::with_capacity(self.s.n);
        for j in 0..self.s.n {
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
        pieces::root(&self.sid, (1 << self.i) | (1 << j), &self.held, &self.seeds)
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
        if i >= s.n || s.keys[KEYS * i..KEYS * (i + 1)] != Zeroizing::new(enrol(seed))[..] {
            return Err(Abort::Refused);
        }
        let (mut held, mut dealers) = (space(s.plan.held())?, space(s.plan.held())?);
        for m in 0..s.seeds.len() {
            if (s.seeds[m].0 >> i) & 1 == 1 {
                held.push(s.seeds[m].0);
                dealers.push(s.seeds[m].1);
            }
        }
        if !s.plan.covered(&held)? {
            return Err(Abort::Refused);
        }
        let (seeds, mut out) = (room(32 * held.len(), 0)?, space(s.first(i))?);
        let mut k = KeyGen {
            run: Box::new(secret(hash(b"pingo/key-run", &[seed, &s.did, &number(i), fresh]))),
            lasting: Box::new(Zeroizing::new(*seed)),
            seeds,
            sent: Vec::with_capacity(s.n),
            part: Zeroizing::new(Vec::with_capacity(s.part())),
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
                    let len = 2 + record.len() + self.seeds.len() + 32;
                    let mut stored = Zeroizing::new(space(len)?);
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
        self.listed = r.take(64 * self.s.n)?.to_vec();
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
        let coins = r.take(64 * self.s.n)?;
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
        for j in 0..self.s.n {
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
        let root = pieces::root(&self.sid, 1 << self.i, &self.held, &self.seeds);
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

    /// (G5): draws the held pieces and noises, and checks each rest that this party can have in an active set. It
    /// gives the sum of the pieces that this party carries into the key.
    fn check(&self) -> Result<Zeroizing<Vec<i64>>, Abort> {
        let (plan, row) = (&self.s.plan, self.s.plan.row());
        let held = Held { sid: &self.sid, salt: &self.salt, groups: &self.held, seeds: &self.seeds };
        let drawn = Laws::new(row).draw(plan, held, self.i, &plan.rests(self.i)?)?;
        let (d, mut good) = (row.shaping(), drawn.good);
        for a in 0..drawn.shares.len() {
            good = good && shape::shape(&d, &drawn.shares[a].1, row.scale()).is_ok();
        }
        if good { Ok(drawn.carried) } else { Err(Abort::Own) }
    }

    /// The contribution: on Gaussian pieces the carried sum in steps modulo 2^10, and its image modulo q, both under
    /// masks of pairs that cancel in the sums.
    fn contribute(&mut self, carried: &[i64]) {
        let stock = self.s.plan.row().stock;
        let step = if stock { 1 } else { base::inverse(1 << GRID) };
        let mut fraction = Zeroizing::new(vec![0u32; if stock { 0 } else { ramp::SIZE }]);
        let mut lifted = Zeroizing::new(vec![[0u32; 256]; L + K]);
        for c in 0..ramp::SIZE {
            lifted[c / 256][c % 256] = ring::mul(ring::reduce_signed(carried[c]), step);
        }
        for c in 0..fraction.len() {
            fraction[c] = carried[c] as u32;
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
            for c in 0..fraction.len() {
                let x = mask.byte() as u32 | (mask.byte() as u32) << 8;
                fraction[c] =
                    if j > self.i { fraction[c].wrapping_add(x) } else { fraction[c].wrapping_sub(x) };
            }
        }
        for c in 0..fraction.len() {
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
        let (mut r, entry) = (Reader::new(msg), 64 + self.s.part());
        self.listed = copy(r.take(entry * self.s.n)?)?;
        r.done()?;
        let at = entry * self.i;
        if self.listed[at..at + 64] == self.own && self.listed[at + 64..at + entry] == self.part[..] {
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
        let (mut s, mut com, entry) = (sealing(&self.sid, j, sd), [0; 64], 64 + self.s.part());
        let at = entry * j;
        s.squeeze(&mut com);
        if com != self.listed[at..at + 64] {
            return Err(Abort::Test);
        }
        let mut part = self.listed[at + 64..at + entry].to_vec();
        cover(&mut s, &mut part);
        Ok(part)
    }

    /// Round 5, on all sd. It gives the key's identifier, the record, and as its message a signature.
    fn certify(&self, msg: &[u8]) -> Result<(Digest, Vec<u8>, Vec<u8>), Abort> {
        let record = self.summed(msg)?;
        let kid = base::kid(&record);
        let sig = self.signed(&kid)?;
        Ok((kid, record, sig))
    }

    /// (G7) and the record.
    fn summed(&self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        let (mut r, row) = (Reader::new(msg), self.s.plan.row());
        let (cut, count) = (key::fraction_len(row), key::fraction_count(row));
        let (mut steps, mut t) = (vec![0u32; count], vec![[0u32; 256]; K]);
        for j in 0..self.s.n {
            let op = self.unpadded(j, r.take(64)?)?;
            add_steps(&mut steps, &wire::unpack(&op[..cut], GRID, count)?);
            add_rows(&mut t, &base::image(&op[cut..])?);
        }
        r.done()?;
        let mut packed = Vec::with_capacity(cut);
        wire::pack(&steps, GRID, &mut packed);
        let phi = key::fraction(row, &packed)?;
        let less = image_of(&self.rho, &phi);
        for l in 0..K {
            ring::sub_assign(&mut t[l], &less[l]);
        }
        let lst = self.lst();
        Ok(base::record([&self.s.did, &self.sid, &lst, &self.salt], &self.rho, &steps, &t))
    }

    /// The signature of a certificate, under a hedge that names kid.
    fn signed(&self, kid: &Digest) -> Result<Vec<u8>, Abort> {
        let identity = secret::<32>(hash(b"pingo/enrol-identity", &[&self.lasting[..]]));
        ext::sign(&identity, CONTEXT, &certifies(kid, self.i), &self.draw_on(4, kid)).ok_or(Abort::Own)
    }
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
        let n = self.s.n;
        if messages.len() != n || self.round >= 5 {
            return Err(Abort::Refused);
        }
        let (mut common, mut each) = (Vec::new(), zeros(n, Vec::new())?);
        self.sort_all(messages, &mut common, &mut each)?;
        let out = Relay::replies(&common, &each)?;
        self.round += 1;
        Ok(out)
    }

    /// The values for all, before those for each party.
    fn replies(common: &[u8], each: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let mut out = space(each.len())?;
        for j in 0..each.len() {
            let mut both = space(common.len() + each[j].len())?;
            both.extend_from_slice(common);
            both.extend_from_slice(&each[j]);
            out.push(both);
        }
        Ok(out)
    }

    fn sort_all(
        &self,
        messages: &[Vec<u8>],
        common: &mut Vec<u8>,
        each: &mut [Vec<u8>],
    ) -> Result<(), Abort> {
        for i in 0..messages.len() {
            self.sort(i, &messages[i], common, each)?;
        }
        Ok(())
    }

    /// Parts the message of i into the value for all and those for single parties.
    fn sort(&self, i: usize, msg: &[u8], common: &mut Vec<u8>, each: &mut [Vec<u8>]) -> Result<(), Abort> {
        let mut r = Reader::new(msg);
        append(common, r.take([64, 64, 64 + self.s.part(), 64, SIGNATURE][self.round])?)?;
        self.singles(i, &mut r, each)?;
        r.done()
    }

    fn singles(&self, i: usize, r: &mut Reader, each: &mut [Vec<u8>]) -> Result<(), Abort> {
        for j in 0..each.len() {
            if j != i && self.round < 2 {
                append(&mut each[j], r.take(self.single(i, j))?)?;
            }
        }
        Ok(())
    }

    /// Bytes that i sends to j alone.
    fn single(&self, i: usize, j: usize) -> usize {
        if self.round == 0 { self.s.parcel(i, j) } else { 32 }
    }
}

#[cfg(test)]
mod tests;

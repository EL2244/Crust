//! Version 3: the five rounds for a key on small groups, which ends in a store of glaze-groups. Rounds 1 and 2 are
//! those of version 1 with holder sets of h parties. Round 3 adds parts and Shamir shares modulo the prime p'.
use super::{Link, RUNS, cover, dealt_by, holdings, keyed, toss, uncover};
use crate::store::{CONTEXT, PACKED};
use crate::{Abort, Digest, Job, STACK, Workers};
use crate::{absorb_sums, hash, named, number, part_count, room, same, secret, sets, space, store};
use glaze::fips::Public;
use glaze::ring::Int;
use glaze_groups::class::Class;
use glaze_groups::copies::{Seeds, Source};
use glaze_groups::rests;
use glaze_groups::rests::Table;
use glaze_groups::store::{Body, Record, Refused, Store};
use glaze_joined::keys::List;
use glaze_joined::rows::RESPONSE_PRIME;
use glaze_joined::wire::prime;
use mldsa::keccak::Xof;
use mldsa::ring;
use mldsa::ring::Poly;
use pingo::ext;
use pingo::ext::{IDENTITY, KEM, SIGNATURE};
use pingo::wire;
use pingo::wire::Reader;
use zeroize::{Zeroize, Zeroizing};

/// The version and the level.
const START: [u8; 2] = [store::VERSION + 2, 192];
/// The idle parties that a piece of the check fixes.
const DEPTH: usize = 2;
/// Bytes of one party's keys.
const KEYS: usize = IDENTITY + KEM;
/// Bytes of a polynomial modulo p'.
const SHORT: usize = 640;
/// Bytes of a record before t: did, sid, lst, the salt and rho.
const NAMES: usize = 288;
const PRIME: u32 = RESPONSE_PRIME as u32;

/// A vector of secret residues.
type Values = Zeroizing<Vec<Poly>>;
/// The bytes of a covered point for each other party, or none.
type Points = Vec<Zeroizing<Vec<u8>>>;

fn head(class: &Class) -> Vec<u8> {
    let (rows, sets) = (class.list().rows(), class.list().sets());
    let mut out = [&START[..], &[rows.len() as u8], rows, &(sets.len() as u32).to_le_bytes()].concat();
    out.extend(sets.iter().flat_map(|s| s.to_le_bytes()));
    out.extend_from_slice(&class.digest());
    out
}

/// The description of a group: a list of rows for keys on groups, and the keys of each party from store::enrol. It
/// must reach parties and verifiers over a channel that they trust.
pub fn describe(list: &List, keys: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
    if keys.iter().any(|k| k.len() != KEYS) {
        return Err(Abort::Malformed);
    }
    let out = [head(&Class::of(list).ok_or(Abort::Refused)?), keys.concat()].concat();
    Setup::read(&out).map(|_| out)
}

/// What a description fixes.
struct Setup {
    class: Class,
    did: Digest,
    keys: Vec<u8>,
}

impl Setup {
    /// (G0).
    fn read(description: &[u8]) -> Result<Setup, Abort> {
        let mut r = Reader::new(description);
        let start: [u8; 3] = r.array()?;
        let rows = r.take(start[2] as usize)?;
        let count = u32::from_le_bytes(r.array()?) as usize;
        let listed = r.take(count.checked_mul(4).ok_or(Abort::Malformed)?)?;
        let listed: Vec<u32> = listed.as_chunks().0.iter().map(|b| u32::from_le_bytes(*b)).collect();
        let class = Class::named(rows, &listed, r.take(64)?).ok_or(Abort::Refused)?;
        let keys = r.take(KEYS * class.n())?.to_vec();
        r.done()?;
        let s = Setup { class, did: hash("glaze/key-description", &[description]).digest64(), keys };
        let mut fine = description.starts_with(&head(&s.class));
        for j in 0..s.class.n() {
            fine &= ext::kem_valid(s.kem(j));
            for l in 0..j {
                fine &= s.kem(j) != s.kem(l) && s.identity(j) != s.identity(l);
            }
        }
        if fine { Ok(s) } else { Err(Abort::Refused) }
    }

    fn both(&self, j: usize) -> &[u8] {
        &self.keys[KEYS * j..KEYS * (j + 1)]
    }

    fn identity(&self, j: usize) -> &[u8] {
        &self.both(j)[..IDENTITY]
    }

    fn kem(&self, j: usize) -> &[u8] {
        &self.both(j)[IDENTITY..]
    }

    /// The polynomials of an image.
    fn k(&self) -> usize {
        self.class.polys() - self.class.l()
    }

    /// Whether j derives its point of the polynomial of i, as the T - 1 parties after i do. The others get it.
    fn derives(&self, i: usize, j: usize) -> bool {
        (j + self.class.n() - i) % self.class.n() < self.class.t()
    }

    /// Bytes of the point that i sends to j.
    fn sent(&self, i: usize, j: usize) -> usize {
        if self.derives(i, j) { 0 } else { SHORT * self.class.l() }
    }

    fn view(&self, listed: &[u8]) -> Digest {
        hash("glaze/key-view", &[&self.did, listed]).digest64()
    }
}

/// Values below a bound from a stream, 3 bytes a try under a mask. A value that is kept does not depend on the number
/// of tries.
fn below(x: Xof, mask: u32, bound: u32, polys: usize) -> Values {
    let (mut stream, mut out, mut c) = (x.finish(), Zeroizing::new(vec![[0u32; 256]; polys]), 0);
    while c < 256 * polys {
        let low = stream.byte() as u32 | (stream.byte() as u32) << 8;
        let value = (low | (stream.byte() as u32) << 16) & mask;
        if ct::open(value < bound) {
            out[c / 256][c % 256] = value;
            c += 1;
        }
    }
    out
}

/// Adds a public factor times a vector, modulo p'.
fn add_times(to: &mut [Poly], by: u32, from: &[Poly]) {
    for j in 0..to.len() {
        for c in 0..256 {
            to[j][c] = prime::reduce(to[j][c] as u64 + by as u64 * from[j][c] as u64);
        }
    }
}

/// The value at x of the polynomial with these values at these public points.
fn through(points: &[i64], values: &[Values], x: i64) -> Values {
    let mut out = Zeroizing::new(vec![[0u32; 256]; values[0].len()]);
    for a in 0..points.len() {
        let (mut above, mut under) = (1, 1);
        for b in (0..points.len()).filter(|&b| b != a) {
            above = prime::mul(above, prime::reduce_signed(x - points[b]));
            under = prime::mul(under, prime::reduce_signed(points[a] - points[b]));
        }
        add_times(&mut out, prime::mul(above, prime::inverse(under as i64)), &values[a]);
    }
    out
}

/// Whether two vectors are equal. Their lengths are public, and the values give no early exit. The answer is opened.
fn equal(a: &[Poly], b: &[Poly]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut d = 0;
    for j in 0..a.len() {
        for c in 0..256 {
            d |= a[j][c] ^ b[j][c];
        }
    }
    ct::open(core::hint::black_box(d) == 0)
}

fn pack_short(x: &[Poly], out: &mut Vec<u8>) {
    for j in 0..x.len() {
        wire::pack(&x[j], 20, out);
    }
}

/// (G7) and the record, from the listed commitments and their openings.
fn record(
    s: &Setup,
    sid: &Digest,
    tossed: ([u8; 32], Digest),
    listed: &[u8],
    openings: &[u8],
) -> Result<Vec<u8>, Abort> {
    let (mut r, mut t) = (Reader::new(openings), vec![[0u32; 256]; s.k()]);
    for j in 0..s.class.n() {
        let op = r.take(PACKED * s.k() + 32)?;
        if hash("glaze/key-commit", &[sid, &number(j), op]).digest64() != listed[64 * j..64 * j + 64] {
            return Err(Abort::Test);
        }
        let image = store::unpack(&op[..PACKED * s.k()])?;
        for x in 0..t.len() {
            ring::add_assign(&mut t[x], &image[x]);
        }
    }
    r.done()?;
    let lst = hash("glaze/key-list", &[sid, listed]).digest64();
    let mut out = [&s.did[..], sid, &lst, &tossed.1, &tossed.0].concat();
    store::pack(&t, &mut out);
    Ok(out)
}

/// Refused memory is no fault.
fn ended(why: rests::Fail) -> Abort {
    if why == rests::Fail::Memory { Abort::Refused } else { Abort::Own }
}

/// (G5) on all listed sets that hold party i. A job that is not run counts as refused.
fn check<W: Workers + ?Sized>(
    source: &Source,
    i: usize,
    seeds: &Seeds,
    table: &Table,
    workers: &W,
) -> Result<(), Abort> {
    let (parts, count) = (rests::jobs(source.class(), i, DEPTH), part_count(workers.count()));
    let mut seen: Vec<Result<Vec<rests::Pass>, Abort>> = vec![Err(Abort::Refused); count];
    let mut jobs: Vec<Job> = Vec::with_capacity(count);
    for (w, slot) in seen.iter_mut().enumerate() {
        let own = parts.iter().skip(w).step_by(count);
        jobs.push(Box::new(move || *slot = own.map(|&p| table.check(p).map_err(ended)).collect()));
    }
    workers.run(jobs);
    let passes = seen.into_iter().collect::<Result<Vec<_>, Abort>>()?.concat();
    if rests::covers(source, i, seeds, &passes) { Ok(()) } else { Err(Abort::Own) }
}

/// A party's run. Each step takes it by value, and its secrets lie on the heap.
pub struct KeyGen {
    s: Setup,
    i: usize,
    round: u8,
    kem: Box<Zeroizing<Digest>>,
    run: Box<Zeroizing<Digest>>,
    signer: Box<Zeroizing<[[u8; 32]; 2]>>,
    held: Vec<(u32, u8)>,
    seeds: Seeds,
    sent: Vec<Link>,
    roots: Zeroizing<Vec<Digest>>,
    own: Digest,
    listed: Vec<u8>,
    sid: Digest,
    salt: Digest,
    rho: [u8; 32],
    /// Sum for each other party, until round 4.
    sums: Zeroizing<Vec<gauss::Poly>>,
    /// The points that the run knows, added up: from round 4 on, the share.
    share: Values,
    drawn: Box<Zeroizing<Digest>>,
    opening: Zeroizing<Vec<u8>>,
    guard: Box<Zeroizing<[u8; 32]>>,
    /// Changes the second draw of the part (1) or of Drawn (2), or cuts the second (3) or the first (4) part short, as a
    /// fault would.
    #[cfg(test)]
    bend: u8,
    /// Changes one value once at the place of this number in steps 7 and 10.
    #[cfg(test)]
    slip: std::sync::Mutex<Option<u8>>,
}

/// What a step gives, as in version 1.
pub enum Next {
    /// The run and its next message.
    Send(Box<KeyGen>, Vec<u8>),
    /// The run ends, with the duties of run::Next::Certify.
    Certify {
        /// The record.
        record: Vec<u8>,
        /// The secret string.
        stored: Zeroizing<Vec<u8>>,
        /// The last message.
        message: Vec<u8>,
    },
}

impl KeyGen {
    fn draw<const N: usize>(&self, kind: u8, x: usize) -> Zeroizing<[u8; N]> {
        secret(hash("glaze/key-draw", &[&self.run[..], &[kind], &(x as u32).to_le_bytes()]))
    }

    fn other(&self, a: usize) -> usize {
        a + usize::from(a >= self.i)
    }

    /// Round 1, as run::KeyGen::start.
    pub fn start(
        seed: &[u8; 64],
        i: usize,
        description: &[u8],
        count: u32,
        fresh: &[u8; 64],
    ) -> Result<(KeyGen, Vec<u8>), Abort> {
        ct::wiped!(STACK, { KeyGen::begin(Setup::read(description)?, seed, i, count, fresh) })
    }

    fn begin(
        s: Setup,
        seed: &[u8; 64],
        i: usize,
        count: u32,
        fresh: &[u8; 64],
    ) -> Result<(KeyGen, Vec<u8>), Abort> {
        let (n, h) = (s.class.n(), s.class.h());
        // (G1)
        if i >= n || !store::enrolled(seed, s.both(i)) || same(fresh, &[0; 64]) || same(fresh, seed) {
            return Err(Abort::Refused);
        }
        if count == 0 || count > RUNS {
            return Err(Abort::Refused);
        }
        let held = holdings(n, h, i)?;
        let mut shared = space(held.len())?;
        shared.resize(held.len(), [0; 32]);
        let run = hash("glaze/key-run", &[seed, &s.did, &number(i), &count.to_le_bytes(), fresh]);
        let mut k = KeyGen {
            run: Box::new(secret(run)),
            kem: Box::new(store::kem_seed(seed)),
            signer: Box::new(Zeroizing::new([*store::identity_seed(seed), [0; 32]])),
            seeds: Seeds { own: Box::new([0; 32]), shared },
            sent: Vec::with_capacity(n - 1),
            roots: Zeroizing::new(Vec::with_capacity(n - 1)),
            sums: room((n - 1) * s.class.polys(), [0; 256])?,
            share: Zeroizing::new(Vec::new()),
            drawn: Box::new(Zeroizing::new([0; 64])),
            opening: Zeroizing::new(Vec::new()),
            guard: Box::new(Zeroizing::new([0; 32])),
            #[cfg(test)]
            bend: 0,
            #[cfg(test)]
            slip: Default::default(),
            round: 1,
            own: [0; 64],
            listed: Vec::new(),
            sid: [0; 64],
            salt: [0; 64],
            rho: [0; 32],
            held,
            s,
            i,
        };
        k.signer[1] = *k.draw(4, 0);
        *k.seeds.own = *k.draw(6, 0);
        let coin = k.draw::<64>(0, 0);
        k.own = ct::open(hash("glaze/key-coin", &[&k.s.did, &number(i), &coin[..]]).digest64());
        let dealt = dealt_by(&k.held, i);
        for &x in &dealt {
            k.seeds.shared[x] = *k.draw(1, x);
        }
        let mut out = space(64 + (n - 1) * (KEM + 32) + 32 * (h - 1) * dealt.len())?;
        out.extend_from_slice(&k.own);
        for a in 0..n - 1 {
            let link = k.seal(k.other(a), &dealt, &mut out)?;
            k.sent.push(link);
        }
        Ok((k, out))
    }

    fn seal(&self, j: usize, dealt: &[usize], out: &mut Vec<u8>) -> Result<Link, Abort> {
        let (ct, ss) = ext::encaps(self.s.kem(j), &self.draw(2, j)).ok_or(Abort::Refused)?;
        let mut pad = keyed("glaze/key-pad", &self.s.did, [self.i, j], &self.own, &ct, &ss).finish();
        out.extend_from_slice(&ct);
        let (from, mut sealed) = (out.len(), [0; 32]);
        for &x in dealt.iter().filter(|&&x| self.held[x].0 >> j & 1 == 1) {
            cover(&mut pad, &self.seeds.shared[x], &mut sealed);
            out.extend_from_slice(&sealed);
        }
        let tag = keyed("glaze/key-tag", &self.s.did, [self.i, j], &self.own, &ct, &ss).with(&out[from..]);
        out.extend_from_slice(&tag.digest32());
        Ok((ct, ss))
    }

    /// Takes the coordinator's reply to the last message. The workers share the check of round 3.
    pub fn reply<W: Workers + ?Sized>(mut self, msg: &[u8], workers: &W) -> Result<Next, Abort> {
        ct::wiped!(STACK, {
            let out = match self.round {
                1 => self.compare(msg)?,
                2 => self.commit(msg, workers)?,
                3 => self.open(msg)?,
                _ => return self.certify(msg),
            };
            self.round += 1;
            Ok(Next::Send(Box::new(self), out))
        })
    }

    fn list(&mut self, r: &mut Reader) -> Result<(), Abort> {
        self.listed = r.take(64 * self.s.class.n())?.to_vec();
        if self.listed[64 * self.i..64 * self.i + 64] == self.own { Ok(()) } else { Err(Abort::Refused) }
    }

    /// Round 2: (G2), the coin and the values same.
    fn compare(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        let (mut r, i, n) = (Reader::new(msg), self.i, self.s.class.n());
        self.list(&mut r)?;
        let mut got = Vec::with_capacity(n - 1);
        for a in 0..n - 1 {
            got.push(self.unseal(&mut r, self.other(a))?);
        }
        r.done()?;
        self.kem.zeroize();
        self.sid = self.s.view(&self.listed);
        // A root reads no salt.
        let source = Source::new(&self.s.class, &self.sid, &[0; 64]);
        let mut out = Vec::with_capacity(64 + 32 * (n - 1));
        out.extend_from_slice(&self.draw::<64>(0, 0)[..]);
        for a in 0..n - 1 {
            self.roots.push([0; 64]);
            source.root(i, &self.seeds, sets::with(i, 1 << a), &mut self.roots[a]);
            out.extend_from_slice(&self.same_of([i, self.other(a)], a, &got[a]).digest32());
        }
        Ok(out)
    }

    fn unseal(&mut self, r: &mut Reader, j: usize) -> Result<Link, Abort> {
        let from = dealt_by(&self.held, j);
        let ct = r.take(KEM)?.to_vec();
        let sealed = r.take(32 * from.len())?;
        let ss = ext::decaps(&self.kem, &ct).ok_or(Abort::Malformed)?;
        let cm = &self.listed[64 * j..64 * j + 64];
        let tag = keyed("glaze/key-tag", &self.s.did, [j, self.i], cm, &ct, &ss).with(sealed);
        if !same(&secret::<32>(tag)[..], r.take(32)?) {
            return Err(Abort::Test);
        }
        let mut pad = keyed("glaze/key-pad", &self.s.did, [j, self.i], cm, &ct, &ss).finish();
        uncover(&mut pad, sealed, &from, self.seeds.shared.as_flattened_mut());
        Ok((ct, ss))
    }

    fn same_of(&self, ends: [usize; 2], a: usize, link: &Link) -> Xof {
        keyed("glaze/key-same", &self.sid, ends, &[], &link.0, &link.1).with(&self.roots[a])
    }

    /// The hash of a label, the salt, sender, receiver and the root of the pair at place a.
    fn paired(&self, label: &str, ends: [usize; 2], a: usize) -> Xof {
        hash(label, &[&self.salt, &number(ends[0]), &number(ends[1]), &self.roots[a]])
    }

    /// The point or the cover from one end of the pair at place a to the other.
    fn stream(&self, ends: [usize; 2], a: usize) -> Values {
        let label = if self.s.derives(ends[0], ends[1]) { "glaze/key-point" } else { "glaze/key-cover" };
        below(self.paired(label, ends, a), (1 << 20) - 1, PRIME, self.s.class.l())
    }

    /// The tag on Sum, on the point or cover that both ends derive, and on the point that is sent.
    fn agree(&self, ends: [usize; 2], a: usize, sent: &[u8]) -> Zeroizing<[u8; 32]> {
        let (mut x, polys) = (self.paired("glaze/key-agree", ends, a), self.s.class.polys());
        absorb_sums(&mut x, &self.sums[a * polys..(a + 1) * polys]);
        let mut derived = Zeroizing::new(Vec::with_capacity(SHORT * self.s.class.l()));
        pack_short(&self.stream(ends, a), &mut derived);
        secret(x.with(&derived).with(sent))
    }

    /// Round 3: (G3), (G4), the toss, (G5), the points and the commitment.
    fn commit<W: Workers + ?Sized>(&mut self, msg: &[u8], workers: &W) -> Result<Vec<u8>, Abort> {
        let (mut r, i, n) = (Reader::new(msg), self.i, self.s.class.n());
        let (coins, sames) = (r.take(64 * n)?, r.take(32 * (n - 1))?);
        r.done()?;
        for j in 0..n {
            let cm = hash("glaze/key-coin", &[&self.s.did, &number(j), &coins[64 * j..64 * j + 64]]);
            if cm.digest64() != self.listed[64 * j..64 * j + 64] {
                return Err(Abort::Test);
            }
        }
        for a in 0..n - 1 {
            let due = secret::<32>(self.same_of([self.other(a), i], a, &self.sent[a]));
            if !same(&due[..], &sames[32 * a..32 * a + 32]) {
                return Err(Abort::Test);
            }
        }
        self.sent.clear();
        (self.rho, self.salt) = toss(&self.sid, coins);
        let part = self.draws(workers)?;
        let points = self.twice(&part)?;
        self.opening = self.contribution(&part);
        self.run.zeroize();
        *self.guard = self.waiting();
        self.own = ct::open(hash("glaze/key-commit", &[&self.sid, &number(i), &self.opening]).digest64());
        let mut out = space(64 + 32 * (n - 1) + points.iter().map(|p| p.len()).sum::<usize>())?;
        out.extend_from_slice(&self.own);
        for a in 0..n - 1 {
            out.extend_from_slice(&points[a]);
            out.extend_from_slice(&self.agree([i, self.other(a)], a, &points[a])[..]);
        }
        Ok(out)
    }

    /// (G5): the part, the sums, the check on all listed sets, and a second draw of the part and of Drawn.
    fn draws<W: Workers + ?Sized>(&mut self, workers: &W) -> Result<Zeroizing<Vec<Int>>, Abort> {
        let (class, i, key) = (&self.s.class, self.i, self.draw::<64>(5, 0));
        let (source, polys) = (Source::new(class, &self.sid, &self.salt), class.polys());
        let part = source.part(i, &self.seeds, &key).ok_or(Abort::Own)?;
        let table = Table::new(&source, i, &self.seeds).map_err(|_| Abort::Own)?;
        let mut good = table.drawn(&mut self.drawn).is_ok();
        for a in 0..class.n() - 1 {
            let j = a + usize::from(a >= i);
            good &= source.sum(i, &self.seeds, j, &mut self.sums[a * polys..(a + 1) * polys]);
        }
        if !good {
            return Err(Abort::Own);
        }
        check(&source, i, &self.seeds, &table, workers)?;
        let (again, mut second) =
            (source.part(i, &self.seeds, &key).ok_or(Abort::Own)?, Zeroizing::new([0; 64]));
        #[cfg(test)]
        let (part, again) = self.bent(part, again);
        if part.len() != polys || again.len() != polys {
            return Err(Abort::Own);
        }
        let mut differ = 0;
        for c in 0..256 * polys {
            differ |= part[c / 256][c % 256] ^ again[c / 256][c % 256];
        }
        let good = Table::new(&source, i, &self.seeds).and_then(|t| t.drawn(&mut second)).is_ok();
        #[cfg(test)]
        let second = second.map(|x| x ^ (self.bend == 2) as u8);
        if good && ct::open(differ == 0) && same(&second[..], &self.drawn[..]) {
            Ok(part)
        } else {
            Err(Abort::Own)
        }
    }

    /// Step 7, formed twice, so that a passing fault in one forming shows as a difference. A point is opened only after
    /// the test, since a fault can drop its cover.
    fn twice(&mut self, part: &[Int]) -> Result<Points, Abort> {
        let (out, kept) = self.points(part);
        #[cfg(test)]
        self.defer(12..15);
        let again = self.points(part);
        if out.len() != again.0.len() {
            return Err(Abort::Own);
        }
        let mut good = equal(&kept, &again.1);
        for a in 0..out.len() {
            good &= out[a].len() == again.0[a].len() && same(&out[a], &again.0[a]);
        }
        if !good {
            return Err(Abort::Own);
        }
        out.iter().for_each(|point| ct::open_slice(point));
        self.share = kept;
        Ok(out)
    }

    /// Step 7: the covered point for each other party that gets one, and the sum of the own point and of those that
    /// the run derives.
    fn points(&self, part: &[Int]) -> (Points, Values) {
        let (i, n, l) = (self.i, self.s.class.n(), self.s.class.l());
        let mut first = Zeroizing::new(vec![[0u32; 256]; l]);
        for c in 0..256 * l {
            first[c / 256][c % 256] = prime::reduce_signed(part[c / 256][c % 256]);
        }
        let (mut places, mut values) = (vec![0], Vec::with_capacity(self.s.class.t()));
        values.push(first);
        for a in (0..n - 1).filter(|&a| self.s.derives(i, self.other(a))) {
            places.push(self.other(a) as i64 + 1);
            values.push(self.stream([i, self.other(a)], a));
        }
        #[cfg(test)]
        (0..2).for_each(|x| values[x][0][0] ^= self.slips(1 + x as u8));
        let (mut share, mut out) =
            (through(&places, &values, i as i64 + 1), vec![Zeroizing::new(Vec::new()); n - 1]);
        for a in 0..n - 1 {
            let j = self.other(a);
            if !self.s.derives(i, j) {
                let mut point = through(&places, &values, j as i64 + 1);
                add_times(&mut point, 1, &self.stream([i, j], a));
                #[cfg(test)]
                [3, 7]
                    .iter()
                    .for_each(|&at| point[l - 1][255] ^= self.slips(if j + 1 == i { at } else { 3 }));
                out[a].reserve_exact(self.s.sent(i, j));
                pack_short(&point, &mut out[a]);
                #[cfg(test)]
                out[a].truncate(self.s.sent(i, j) - self.slips(8) as usize);
            }
            if self.s.derives(j, i) {
                add_times(&mut share, 1, &self.stream([j, i], a));
            }
        }
        #[cfg(test)]
        (0..1).for_each(|x| share[x][0] ^= self.slips(4));
        #[cfg(test)]
        share.truncate(l - self.slips(9) as usize);
        #[cfg(test)]
        out.truncate(n - 1 - self.slips(10) as usize);
        (out, share)
    }

    /// Steps 8 and 9: the image of the part under masks of pairs that cancel in the sum, and 32 fresh bytes.
    fn contribution(&self, part: &[Int]) -> Zeroizing<Vec<u8>> {
        let (l, k) = (self.s.class.l(), self.s.k());
        let mut lifted = Zeroizing::new(vec![[0u32; 256]; l + k]);
        for j in 0..l + k {
            lifted[j] = glaze::fips::reduce(&part[j]);
        }
        let mut image = Zeroizing::new(vec![[0u32; 256]; k]);
        mldsa::sample::expand_a(self.s.class.rows()[0].core.format.set(), &self.rho)
            .times(&lifted[..l], &mut image);
        for r in 0..k {
            ring::add_assign(&mut image[r], &lifted[l + r]);
        }
        for a in 0..self.s.class.n() - 1 {
            let pair = named(sets::with(self.i, 1 << a));
            let x = hash("glaze/key-mask", &[&self.salt, &pair, &self.roots[a]]);
            let mask = below(x, (1 << 23) - 1, ring::Q, k);
            for r in 0..k {
                if a >= self.i {
                    ring::add_assign(&mut image[r], &mask[r]);
                } else {
                    ring::sub_assign(&mut image[r], &mask[r]);
                }
            }
        }
        let mut out = Zeroizing::new(Vec::with_capacity(PACKED * k + 32));
        store::pack(&image, &mut out);
        out.extend_from_slice(&self.draw::<32>(3, 0)[..]);
        out
    }

    /// A digest of all that waits in memory for the store. It reads all 32 bits of each value of the share.
    fn waiting(&self) -> Zeroizing<[u8; 32]> {
        let mut share = Zeroizing::new(Vec::with_capacity(1024 * self.share.len()));
        wire::pack(self.share.as_flattened(), 32, &mut share);
        let (roots, seeds) = (self.roots.as_flattened(), self.seeds.shared.as_flattened());
        secret(hash("glaze/key-guard", &[roots, &self.seeds.own[..], seeds, &self.drawn[..], &share]))
    }

    /// Round 4: (G6), the share and the opening.
    fn open(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        let (mut r, i) = (Reader::new(msg), self.i);
        self.list(&mut r)?;
        if !same(&self.waiting()[..], &self.guard[..]) {
            return Err(Abort::Own);
        }
        let mut came = Vec::with_capacity(self.s.class.n() - 1);
        for a in 0..self.s.class.n() - 1 {
            let j = self.other(a);
            let sent = r.take(self.s.sent(j, i))?;
            if !same(&self.agree([j, i], a, sent)[..], r.take(32)?) {
                return Err(Abort::Test);
            }
            came.push(sent);
        }
        r.done()?;
        let share = self.summed(&came)?;
        #[cfg(test)]
        self.defer(15..16);
        if !equal(&share, &self.summed(&came)?) {
            return Err(Abort::Own);
        }
        self.share = share;
        self.sums.zeroize();
        *self.guard = self.waiting();
        Ok(self.opening.to_vec())
    }

    /// Step 10: the share, from the points that the run keeps and those that came. The run forms it twice.
    fn summed(&self, came: &[&[u8]]) -> Result<Values, Abort> {
        let mut share = self.share.clone();
        for a in (0..came.len()).filter(|&a| !came[a].is_empty()) {
            let values = wire::unpack(came[a], 20, 256 * self.s.class.l())?;
            if values.iter().any(|&x| x >= PRIME) {
                return Err(Abort::Malformed);
            }
            let covered = self.stream([self.other(a), self.i], a);
            #[cfg(test)]
            let (values, covered) = self.slipped(values, covered);
            add_times(&mut share, 1, values.as_chunks().0);
            add_times(&mut share, PRIME - 1, &covered);
        }
        #[cfg(test)]
        share.truncate(self.share.len() - self.slips(11) as usize);
        Ok(share)
    }

    /// Round 5: (G7), the record, the string to store and a signature.
    fn certify(&mut self, msg: &[u8]) -> Result<Next, Abort> {
        let record = record(&self.s, &self.sid, (self.rho, self.salt), &self.listed, msg)?;
        if !same(&self.waiting()[..], &self.guard[..]) {
            return Err(Abort::Own);
        }
        let (kid, i, n) = (store::kid(&record), self.i, self.s.class.n());
        let seeds = Seeds { own: Box::new([0; 32]), shared: Vec::new() };
        let (seeds, share) = (core::mem::replace(&mut self.seeds, seeds), core::mem::take(&mut *self.share));
        let mut body = Body { pairs: vec![[0; 32]; n], seeds, share, drawn: Box::new([0; 64]) };
        body.drawn.copy_from_slice(&self.drawn[..]);
        for a in 0..n - 1 {
            let x = hash("glaze/key-pair", &[&kid, &named(sets::with(i, 1 << a)), &self.roots[a]]);
            body.pairs[self.other(a)] = *secret(x);
        }
        let inner = Store::new(i, read(&self.s, &record)?.0, body).ok_or(Abort::Own)?.write();
        let mut stored = Zeroizing::new(space(2 + record.len() + inner.len() + 32)?);
        stored.extend_from_slice(&number(i));
        stored.extend_from_slice(&record);
        stored.extend_from_slice(&inner);
        stored.extend_from_slice(&store::tag(&kid, i, &inner)[..]);
        let text = store::certifies(&kid, i);
        let sig = ext::sign(&self.signer[0], CONTEXT, &text, &self.signer[1]).ok_or(Abort::Own)?;
        Ok(Next::Certify { record, stored, message: sig })
    }
}

/// The record of glaze-groups and the name g, from a record of this description.
fn read(s: &Setup, record: &[u8]) -> Result<(Record, Digest), Abort> {
    if record.len() != NAMES + PACKED * s.k() {
        return Err(Abort::Malformed);
    }
    let mut r = Reader::new(record);
    let (did, sid, _, salt, rho): (Digest, _, _, _, _) =
        (r.array()?, r.array()?, r.take(64)?, r.array()?, r.array()?);
    let (t, mut t1, mut t0) = (store::unpack(&record[NAMES..])?, Vec::new(), Vec::new());
    if did != s.did {
        return Err(Abort::Refused);
    }
    for p in &t {
        let (high, low) = mldsa::round::power2rounds(p);
        t1.push(high.map(i64::from));
        t0.push(low.map(i64::from));
    }
    let public = Public::from_parts(s.class.rows()[0].core.format, rho, &t1, &t0);
    let known = Record::of_run(&s.class, &did, &sid, &salt, &public).ok_or(Abort::Refused)?;
    Ok((known, glaze::session::key_name(&public)))
}

/// (G8).
fn certified(s: &Setup, kid: &Digest, record: &[u8], certificate: &[u8]) -> Result<Record, Abort> {
    let out = read(s, record)?.0;
    if store::kid(record) != *kid {
        return Err(Abort::Refused);
    }
    if certificate.len() != SIGNATURE * s.class.n() {
        return Err(Abort::Malformed);
    }
    for (j, sig) in certificate.chunks(SIGNATURE).enumerate() {
        if !ext::verify(s.identity(j), CONTEXT, &store::certifies(kid, j), sig) {
            return Err(Abort::Refused);
        }
    }
    Ok(out)
}

/// The key of a record, if it names the description that the caller trusts, has the kid that the group uses, and all
/// parties have certified it.
pub fn verify(description: &[u8], kid: &Digest, record: &[u8], certificate: &[u8]) -> Result<Record, Abort> {
    certified(&Setup::read(description)?, kid, record, certificate)
}

/// The name g of the public key in a record, which a host tests before it sends its signature.
pub fn name(description: &[u8], record: &[u8]) -> Result<Digest, Abort> {
    Ok(read(&Setup::read(description)?, record)?.1)
}

/// Load, as store::load: the store from the string that a run left on disk under this kid and party.
pub fn load(
    description: &[u8],
    filed: (&Digest, usize),
    stored: &[u8],
    certificate: &[u8],
) -> Result<Store, Abort> {
    ct::wiped!(STACK, {
        let (s, mut r) = (Setup::read(description)?, Reader::new(stored));
        let (i, record) = (r.number()?, r.take(NAMES + PACKED * s.k())?);
        if i >= s.class.n() || i != filed.1 {
            return Err(Abort::Refused);
        }
        let (inner, end) = (r.take(Store::size(&s.class))?, r.take(32)?);
        r.done()?;
        let known = certified(&s, filed.0, record, certificate)?;
        // (G9)
        if !same(&store::tag(filed.0, i, inner)[..], end) {
            return Err(Abort::Test);
        }
        Store::read(&known, i, inner)
            .map_err(|e| if e == Refused::Form { Abort::Malformed } else { Abort::Test })
    })
}

/// The coordinator. It holds no secret.
pub struct Relay {
    s: Setup,
    seen: Vec<Vec<u8>>,
    parcels: Vec<Vec<usize>>,
}

impl Relay {
    /// For a description.
    pub fn new(description: &[u8]) -> Result<Relay, Abort> {
        let s = Setup::read(description)?;
        let n = s.class.n();
        let mut parcels = vec![vec![KEM + 32; n]; n];
        for set in sets::subsets(n, s.class.h()) {
            for j in 0..n {
                parcels[sets::dealer(n, set)][j] += 32 * (set >> j & 1) as usize;
            }
        }
        Ok(Relay { s, seen: Vec::new(), parcels })
    }

    /// Takes the messages of all parties, and gives each the values sent to all, then those sent to it.
    pub fn round(&mut self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let (n, round) = (self.s.class.n(), self.seen.len());
        if messages.len() != n || round >= 5 {
            return Err(Abort::Refused);
        }
        let (mut common, mut each) = (Vec::new(), vec![Vec::new(); n]);
        for i in 0..n {
            let mut r = Reader::new(&messages[i]);
            common.extend_from_slice(r.take([64, 64, 64, PACKED * self.s.k() + 32, SIGNATURE][round])?);
            for j in (0..n).filter(|&j| j != i) {
                let width = [self.parcels[i][j], 32, self.s.sent(i, j) + 32, 0, 0][round];
                each[j].extend_from_slice(r.take(width)?);
            }
            r.done()?;
        }
        let out = each.iter().map(|own| [&common[..], own].concat()).collect();
        self.seen.push(common);
        Ok(out)
    }

    /// The record, from round 4 on. It counts only beside the certificate.
    pub fn record(&self) -> Result<Vec<u8>, Abort> {
        if self.seen.len() < 4 {
            return Err(Abort::Refused);
        }
        let sid = self.s.view(&self.seen[0]);
        record(&self.s, &sid, toss(&sid, &self.seen[1]), &self.seen[2], &self.seen[3])
    }
}

#[cfg(test)]
mod tests;

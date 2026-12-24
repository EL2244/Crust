//! The five rounds of a party, and the coordinator that relays them.
use crate::Abort;
use crate::Digest;
use crate::STACK;
use crate::Workers;
use crate::absorb_sums;
use crate::drawn;
use crate::draws;
use crate::draws::Source;
use crate::hash;
use crate::named;
use crate::number;
use crate::points;
use crate::rests;
use crate::rests::Totals;
use crate::room;
use crate::same;
use crate::secret;
use crate::sets;
use crate::space;
use crate::store;
use crate::store::PACKED;
use crate::store::Setup;
use glaze::ring::Int;
use mldsa::keccak::Stream;
use mldsa::keccak::Xof;
use mldsa::ring;
use mldsa::ring::Poly;
use pingo::ext;
use pingo::ext::KEM;
use pingo::ext::SIGNATURE;
use pingo::wire::Reader;
use zeroize::Zeroize;
use zeroize::Zeroizing;

#[cfg(feature = "joined")]
pub mod formed;
#[cfg(feature = "groups")]
pub mod groups;

/// The most runs of a party on one description.
const RUNS: u32 = 1 << 20;

/// The bound on the values of u_0, which an honest run exceeds with chance under 2^-22 on the widest class.
const CENTRE: i32 = 1 << 18;

/// A ciphertext with its shared key.
type Link = (Vec<u8>, kem::Secret);

/// A party's run. Each step takes it by value, so no run is resumed. Its secrets lie on the heap, so a move leaves none
/// behind.
pub struct KeyGen {
    s: Setup,
    i: usize,
    round: u8,
    /// The seed of the encapsulation key, until round 2, and the key of the run's draws, until round 3.
    kem: Box<Zeroizing<Digest>>,
    run: Box<Zeroizing<Digest>>,
    /// The seed of the identity key, and the hedge of its signature, which version 4 wipes and derives anew.
    signer: Box<Zeroizing<[[u8; 32]; 2]>>,
    /// The holders and the dealer of each seed that this party holds, and the seeds.
    held: Vec<(u32, u8)>,
    seeds: Zeroizing<Vec<u8>>,
    /// The own encapsulations and the roots of pairs, for the other parties in order.
    sent: Vec<Link>,
    roots: Zeroizing<Vec<Digest>>,
    /// The own digest cm or com, and all that came back (in version 4 each com with its padded contribution).
    own: Digest,
    listed: Vec<u8>,
    sid: Digest,
    salt: Digest,
    rho: [u8; 32],
    /// The values agree that this party expects (in version 4 first the values same), and what it keeps after
    /// pair keys and seeds: the digest of its draws, or the shares and rests of the listed sets that hold it.
    expected: Zeroizing<Vec<u8>>,
    entries: Zeroizing<Vec<u8>>,
    opening: Zeroizing<Vec<u8>>,
    /// A digest of all that waits in memory for the store.
    guard: Box<Zeroizing<[u8; 32]>>,
}

/// What a step gives.
pub enum Next {
    /// The run and its next message.
    Send(Box<KeyGen>, Vec<u8>),
    /// The run ends. If the host holds no other key under store::name of the record, the caller writes the string to
    /// disk, then sends the message, and calls load once the certificate arrives.
    Certify {
        /// The record.
        record: Vec<u8>,
        /// The secret string.
        stored: Zeroizing<Vec<u8>>,
        /// The last message.
        message: Vec<u8>,
    },
}

/// The hash of a label, a name, sender, receiver and more, then an encapsulation.
fn keyed(label: &str, name: &Digest, ends: [usize; 2], more: &[u8], ct: &[u8], ss: &[u8; 32]) -> Xof {
    hash(label, &[name, &number(ends[0]), &number(ends[1]), more, ct, ss])
}

/// Writes the exclusive or of 32 bytes and the next bytes of a pad.
fn cover(pad: &mut Stream, from: &[u8], to: &mut [u8]) {
    pad.squeeze(to);
    for b in 0..32 {
        to[b] ^= from[b];
    }
}

/// Writes the seeds of a parcel to their places.
fn uncover(pad: &mut Stream, sealed: &[u8], places: &[usize], seeds: &mut [u8]) {
    for at in 0..places.len() {
        let x = places[at];
        cover(pad, &sealed[32 * at..32 * at + 32], &mut seeds[32 * x..32 * x + 32]);
    }
}

/// A x_1 + x_2 modulo q, for the matrix of rho.
fn image(s: &Setup, rho: &[u8; 32], x: &[Poly]) -> Zeroizing<Vec<Poly>> {
    let (l, k) = s.class.parts();
    let mut out = Zeroizing::new(vec![[0u32; 256]; k]);
    mldsa::sample::expand_a(s.class.rows[0].format.set(), rho).times(&x[..l], &mut out);
    for r in 0..k {
        ring::add_assign(&mut out[r], &x[l + r]);
    }
    out
}

fn view(s: &Setup, listed: &[u8]) -> Digest {
    hash("glaze/key-view", &[&s.did, listed]).digest64()
}

/// rho and the salt.
fn toss(sid: &Digest, coins: &[u8]) -> ([u8; 32], Digest) {
    let (mut stream, mut out) = (hash("glaze/key-toss", &[sid, coins]).finish(), ([0; 32], [0; 64]));
    stream.squeeze(&mut out.0);
    stream.squeeze(&mut out.1);
    out
}

/// Whether a value of u_0 reaches its bound.
fn long(sums: &[Poly]) -> bool {
    let mut found = false;
    for j in 0..sums.len() {
        for c in 0..256 {
            found |= ring::centre(sums[j][c]).abs() >= CENTRE;
        }
    }
    found
}

/// The openings, each against its commitment: the sum of the parts of u_0, and the images.
fn opened(
    s: &Setup,
    sid: &Digest,
    listed: &[u8],
    openings: &[u8],
) -> Result<(Vec<Poly>, Vec<Vec<Poly>>), Abort> {
    let (mut r, polys) = (Reader::new(openings), s.opened());
    let first = polys - s.class.parts().1;
    let (mut sums, mut images) = (vec![[0u32; 256]; first], Vec::new());
    for j in 0..s.class.n() {
        let op = r.take(PACKED * polys + 32)?;
        let com = hash("glaze/key-commit", &[sid, &number(j), op]).digest64();
        if com != listed[64 * j..64 * j + 64] {
            return Err(Abort::Test);
        }
        let part = store::unpack(&op[..PACKED * first])?;
        images.push(store::unpack(&op[PACKED * first..PACKED * polys])?);
        for x in 0..first {
            ring::add_assign(&mut sums[x], &part[x]);
        }
    }
    r.done()?;
    Ok((sums, images))
}

/// Whether the images from party least on lie on the polynomial through those before.
fn aligned(images: &[Vec<Poly>], least: usize) -> bool {
    for j in least..images.len() {
        if points::through(images, least, j as u32 + 1) != images[j] {
            return false;
        }
    }
    true
}

/// (G7) and the record, from the listed commitments and their openings.
fn record(
    s: &Setup,
    sid: &Digest,
    tossed: ([u8; 32], Digest),
    listed: &[u8],
    openings: &[u8],
) -> Result<Vec<u8>, Abort> {
    let ((sums, images), least) = (opened(s, sid, listed, openings)?, s.class.rows[0].t);
    if !aligned(&images, least) {
        return Err(Abort::Test);
    }
    let mut t = points::through(&images, least, 0);
    if s.class.centre.is_some() {
        if long(&sums) {
            return Err(Abort::Test);
        }
        let less = image(s, &tossed.0, &sums);
        for x in 0..t.len() {
            ring::sub_assign(&mut t[x], &less[x]);
        }
    }
    let lst = hash("glaze/key-list", &[sid, listed]).digest64();
    let mut out = s.did.to_vec();
    out.extend_from_slice(sid);
    out.extend_from_slice(&lst);
    out.extend_from_slice(&tossed.1);
    out.extend_from_slice(&tossed.0);
    store::pack(&sums, &mut out);
    store::pack(&t, &mut out);
    Ok(out)
}

/// The holders and the dealer of each seed that party i holds.
fn holdings(n: usize, m: usize, i: usize) -> Result<Vec<(u32, u8)>, Abort> {
    let (mut held, others) = (space(sets::choose(n - 1, m - 1))?, sets::subsets(n - 1, m - 1));
    for x in 0..others.len() {
        let holders = sets::with(i, others[x]);
        held.push((holders, sets::dealer(n, holders) as u8));
    }
    Ok(held)
}

/// The places of the seeds that party j deals.
fn dealt_by(held: &[(u32, u8)], j: usize) -> Vec<usize> {
    let mut out = Vec::new();
    for x in 0..held.len() {
        if held[x].1 as usize == j {
            out.push(x);
        }
    }
    out
}

/// What the key check leaves: the entries for the store and the sums over all draws.
type Checked = (Zeroizing<Vec<u8>>, Totals);

impl KeyGen {
    fn draw<const N: usize>(&self, kind: u8, x: usize) -> Zeroizing<[u8; N]> {
        secret(hash("glaze/key-draw", &[&self.run[..], &[kind], &(x as u32).to_le_bytes()]))
    }

    /// The other party at place a.
    fn other(&self, a: usize) -> usize {
        a + usize::from(a >= self.i)
    }

    /// Round 1, for party i (from 0) on its lasting seed, the description that it trusts, the count from 1 of its runs on
    /// this description, which the caller has raised on disk, and 64 fresh bytes. The message is cm, then a parcel for each
    /// other party.
    pub fn start(
        seed: &[u8; 64],
        i: usize,
        description: &[u8],
        count: u32,
        fresh: &[u8; 64],
    ) -> Result<(KeyGen, Vec<u8>), Abort> {
        ct::wiped!(STACK, { KeyGen::begin(Setup::read(description)?, seed, i, count, fresh) })
    }

    pub(crate) fn begin(
        s: Setup,
        seed: &[u8; 64],
        i: usize,
        count: u32,
        fresh: &[u8; 64],
    ) -> Result<(KeyGen, Vec<u8>), Abort> {
        let (n, m) = (s.class.n(), s.class.m());
        // (G1)
        if i >= n || !store::enrolled(seed, s.both(i)) || same(fresh, &[0; 64]) || same(fresh, seed) {
            return Err(Abort::Refused);
        }
        if count == 0 || count > RUNS {
            return Err(Abort::Refused);
        }
        let held = holdings(n, m, i)?;
        let mut k = KeyGen {
            run: Box::new(secret(hash(
                "glaze/key-run",
                &[seed, &s.did, &number(i), &count.to_le_bytes(), fresh],
            ))),
            kem: Box::new(store::kem_seed(seed)),
            signer: Box::new(Zeroizing::new([*store::identity_seed(seed), [0; 32]])),
            seeds: room(32 * held.len(), 0)?,
            sent: Vec::with_capacity(n - 1),
            roots: Zeroizing::new(Vec::with_capacity(n - 1)),
            expected: Zeroizing::new(Vec::with_capacity(32 * (n - 1))),
            entries: Zeroizing::new(Vec::new()),
            opening: Zeroizing::new(Vec::new()),
            guard: Box::new(Zeroizing::new([0; 32])),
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
        let coin = k.draw::<64>(0, 0);
        k.own = ct::open(hash("glaze/key-coin", &[&k.s.did, &number(i), &coin[..]]).digest64());
        let dealt = dealt_by(&k.held, i);
        for at in 0..dealt.len() {
            let (x, drawn) = (dealt[at], k.draw::<32>(1, dealt[at]));
            k.seeds[32 * x..32 * x + 32].copy_from_slice(&drawn[..]);
        }
        let mut out = space(64 + (n - 1) * (KEM + 32) + 32 * (m - 1) * dealt.len())?;
        out.extend_from_slice(&k.own);
        for a in 0..n - 1 {
            let link = k.seal(k.other(a), &dealt, &mut out)?;
            k.sent.push(link);
        }
        Ok((k, out))
    }

    /// Appends the parcel for party j, with the dealt seeds that it holds.
    fn seal(&self, j: usize, dealt: &[usize], out: &mut Vec<u8>) -> Result<Link, Abort> {
        let (ct, ss) = ext::encaps(self.s.kem(j), &self.draw(2, j)).ok_or(Abort::Refused)?;
        let mut pad = keyed("glaze/key-pad", &self.s.did, [self.i, j], &self.own, &ct, &ss).finish();
        out.extend_from_slice(&ct);
        let (from, mut sealed) = (out.len(), [0; 32]);
        for at in 0..dealt.len() {
            let x = dealt[at];
            if self.held[x].0 >> j & 1 == 1 {
                cover(&mut pad, &self.seeds[32 * x..32 * x + 32], &mut sealed);
                out.extend_from_slice(&sealed);
            }
        }
        let tag = keyed("glaze/key-tag", &self.s.did, [self.i, j], &self.own, &ct, &ss).with(&out[from..]);
        out.extend_from_slice(&tag.digest32());
        Ok((ct, ss))
    }

    /// Takes the coordinator's reply to the last message. The workers share the draws and checks of round 3.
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

    /// Reads the list of digests, in which the own one must stand.
    fn list(&mut self, r: &mut Reader) -> Result<(), Abort> {
        self.listed = r.take(64 * self.s.class.n())?.to_vec();
        if self.listed[64 * self.i..64 * self.i + 64] == self.own { Ok(()) } else { Err(Abort::Refused) }
    }

    /// Round 2, on all cm and a parcel from each other party: (G2). The message is the coin, then same for each other
    /// party.
    fn compare(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        let (mut r, i, n) = (Reader::new(msg), self.i, self.s.class.n());
        self.list(&mut r)?;
        let got = self.unseal_all(&mut r)?;
        r.done()?;
        self.kem.zeroize();
        self.sid = view(&self.s, &self.listed);
        let mut out = Vec::with_capacity(64 + 32 * (n - 1));
        out.extend_from_slice(&self.draw::<64>(0, 0)[..]);
        for a in 0..n - 1 {
            let root = self.pair_root(a);
            self.roots.push(*root);
            out.extend_from_slice(&self.same_of([i, self.other(a)], a, &got[a]).digest32());
        }
        Ok(out)
    }

    fn unseal_all(&mut self, r: &mut Reader) -> Result<Vec<Link>, Abort> {
        let mut got = Vec::with_capacity(self.s.class.n() - 1);
        for a in 0..self.s.class.n() - 1 {
            got.push(self.unseal(r, self.other(a))?);
        }
        Ok(got)
    }

    /// Opens the parcel of party j, and keeps its seeds.
    fn unseal(&mut self, r: &mut Reader, j: usize) -> Result<Link, Abort> {
        let from = dealt_by(&self.held, j);
        let ct = r.take(KEM)?.to_vec();
        let sealed = r.take(32 * from.len())?;
        let ss = ext::decaps(&self.kem, &ct).ok_or(Abort::Malformed)?;
        let cm = self.listed[64 * j..64 * j + 64].to_vec();
        let tag = keyed("glaze/key-tag", &self.s.did, [j, self.i], &cm, &ct, &ss).with(sealed);
        if !same(&secret::<32>(tag)[..], r.take(32)?) {
            return Err(Abort::Test);
        }
        let mut pad = keyed("glaze/key-pad", &self.s.did, [j, self.i], &cm, &ct, &ss).finish();
        uncover(&mut pad, sealed, &from, &mut self.seeds);
        Ok((ct, ss))
    }

    /// The root of the pair with the party at place a.
    fn pair_root(&self, a: usize) -> Zeroizing<Digest> {
        let shape = (self.s.class.n() - 1, self.s.class.m() - 1);
        draws::root(&self.sid, self.i, shape, &self.seeds, 1 << a)
    }

    /// The hash behind same, from one end of the pair at place a to the other.
    fn same_of(&self, ends: [usize; 2], a: usize, link: &Link) -> Xof {
        keyed("glaze/key-same", &self.sid, ends, &[], &link.0, &link.1).with(&self.roots[a])
    }

    /// (G3): each coin opens its commitment.
    fn coins_open(&self, coins: &[u8]) -> bool {
        for j in 0..self.s.class.n() {
            let cm = hash("glaze/key-coin", &[&self.s.did, &number(j), &coins[64 * j..64 * j + 64]]);
            if cm.digest64() != self.listed[64 * j..64 * j + 64] {
                return false;
            }
        }
        true
    }

    /// (G4): each other party holds the same root of the pair.
    fn roots_agree(&self, sames: &[u8]) -> bool {
        for a in 0..self.s.class.n() - 1 {
            let x = self.same_of([self.other(a), self.i], a, &self.sent[a]);
            if !same(&secret::<32>(x)[..], &sames[32 * a..32 * a + 32]) {
                return false;
            }
        }
        true
    }

    /// Round 3, on all coins and same from each other party: (G3), (G4), the toss and the key check. The message is
    /// a commitment to the contributions, then agree for each other party.
    fn commit<W: Workers + ?Sized>(&mut self, msg: &[u8], workers: &W) -> Result<Vec<u8>, Abort> {
        let (mut r, i, n) = (Reader::new(msg), self.i, self.s.class.n());
        let coins = r.take(64 * n)?;
        let sames = r.take(32 * (n - 1))?;
        r.done()?;
        if !self.coins_open(coins) || !self.roots_agree(sames) {
            return Err(Abort::Test);
        }
        self.sent.clear();
        (self.rho, self.salt) = toss(&self.sid, coins);
        let (entries, totals) = self.check(workers)?;
        self.entries = entries;
        self.again(&totals.common)?;
        self.opening = self.contribution(&totals.carried)?;
        self.run.zeroize();
        if !self.s.class.list.sets().is_empty() {
            self.seeds.zeroize();
        }
        *self.guard = self.waiting();
        let com = hash("glaze/key-commit", &[&self.sid, &number(i), &self.opening]);
        self.own = ct::open(com.digest64());
        let (mut out, polys) = (Vec::with_capacity(64 + 32 * (n - 1)), self.s.class.polys());
        out.extend_from_slice(&self.own);
        for a in 0..n - 1 {
            let (other, sums) = (self.other(a), &totals.common[a * polys..(a + 1) * polys]);
            out.extend_from_slice(&self.agree([i, other], a, sums)[..]);
            let back = self.agree([other, i], a, sums);
            self.expected.extend_from_slice(&back[..]);
        }
        Ok(out)
    }

    /// The tag from one end of the pair at place a to the other, on the sum of all draws that both make.
    fn agree(&self, ends: [usize; 2], a: usize, sums: &[gauss::Poly]) -> Zeroizing<[u8; 32]> {
        let mut x =
            hash("glaze/key-agree", &[&self.salt, &number(ends[0]), &number(ends[1]), &self.roots[a]]);
        absorb_sums(&mut x, sums);
        secret(x)
    }

    /// (G5): makes all draws, and checks the rest in each listed set that holds this party, at each row of its size. It
    /// gives what the store needs, with p, f and the common sums.
    fn check<W: Workers + ?Sized>(&self, workers: &W) -> Result<Checked, Abort> {
        let class = &self.s.class;
        let source = Source::new(class, &self.sid, &self.salt, self.i);
        let named = !class.list.sets().is_empty();
        if !named && class.own_count() > self.s.few {
            let all = rests::all(&source, &self.seeds, workers)?;
            all.check(class, workers)?;
            return Ok((self.digest_of(&all.totals), all.totals));
        }
        if !named {
            // No share or rest is kept here, so one forming serves.
            let asked = class.all_sets(self.i);
            let made = rests::once(&source, &self.seeds, &asked, workers)?;
            rests::check(class, &asked, &made, workers)?;
            return Ok((self.digest_of(&made.totals), made.totals));
        }
        let asked = class.own_sets(self.i);
        let made = rests::direct(&source, &self.seeds, &asked, workers)?;
        rests::check(class, &asked, &made, workers)?;
        #[cfg(not(feature = "joined"))]
        let mut entries = Zeroizing::new(space(2 * PACKED * class.polys() * asked.len())?);
        #[cfg(feature = "joined")]
        let mut entries = Zeroizing::new(space(3 * PACKED * class.polys() * asked.len())?);
        for x in 0..asked.len() {
            store::pack_long(made.share(x), &mut entries);
            #[cfg(feature = "joined")]
            if class.list.grid() > 0 {
                store::formed::pack_rest(made.rest(x), &mut entries);
                continue;
            }
            store::pack_long(made.rest(x), &mut entries);
        }
        Ok((entries, made.totals))
    }

    /// The digest of all draws, as the store keeps it.
    fn digest_of(&self, totals: &Totals) -> Zeroizing<Vec<u8>> {
        Zeroizing::new(drawn(&self.salt, self.i, &totals.common).to_vec())
    }

    fn waiting(&self) -> Zeroizing<[u8; 32]> {
        secret(hash("glaze/key-guard", &[self.roots.as_flattened(), &self.seeds, &self.entries]))
    }

    /// Draws the noise of the party alone once more, since no peer compares it.
    fn again(&self, common: &[gauss::Poly]) -> Result<(), Abort> {
        let source = Source::new(&self.s.class, &self.sid, &self.salt, self.i);
        let (mut noise, mut scratch) = (room(self.s.class.polys(), [0; 256])?, source.scratch()?);
        let good = source.draw(&self.seeds, 0, &[0], &mut scratch, &mut noise);
        let last = &common[common.len() - noise.len()..];
        let equal = same(&drawn(&self.salt, self.i, &noise)[..], &drawn(&self.salt, self.i, last)[..]);
        if good && equal { Ok(()) } else { Err(Abort::Own) }
    }

    /// The opening: on a recentred key p plus a noise, under masks of pairs that cancel in the sum, then the image of f,
    /// all modulo q, and 32 fresh bytes.
    fn contribution(&self, carried: &[Int]) -> Result<Zeroizing<Vec<u8>>, Abort> {
        let (class, polys) = (&self.s.class, self.s.class.polys());
        let mut out = Zeroizing::new(Vec::with_capacity(PACKED * self.s.opened() + 32));
        let mut lifted = Zeroizing::new(vec![[0u32; 256]; 2 * polys]);
        for j in 0..2 * polys {
            lifted[j] = glaze::fips::reduce(&carried[j]);
        }
        if let Some(v) = class.centre {
            self.recentre(v, &mut lifted[..polys])?;
            store::pack(&lifted[..polys], &mut out);
        }
        store::pack(&image(&self.s, &self.rho, &lifted[polys..]), &mut out);
        let fresh = self.draw::<32>(3, 0);
        out.extend_from_slice(&fresh[..]);
        Ok(out)
    }

    /// Adds the noise of this party and the masks of all its pairs.
    fn recentre(&self, v: [u64; 2], part: &mut [Poly]) -> Result<(), Abort> {
        let key = self.draw(5, 0);
        let noise = draws::centre(&self.s.class, v, &self.salt, self.i, &key).ok_or(Abort::Own)?;
        for j in 0..part.len() {
            ring::add_assign(&mut part[j], &ring::lifted(&noise[j]));
        }
        for a in 0..self.s.class.n() - 1 {
            self.mask(a, part);
        }
        Ok(())
    }

    /// Adds or takes off the mask of the pair with the party at place a.
    fn mask(&self, a: usize, part: &mut [Poly]) {
        let pair = named(sets::with(self.i, 1 << a));
        let mut mask = hash("glaze/key-mask", &[&self.salt, &pair, &self.roots[a]]).finish();
        let mut c = 0;
        while c < 256 * part.len() {
            let low = mask.byte() as u32 | (mask.byte() as u32) << 8;
            let x = low | (mask.byte() as u32 & 0x7f) << 16;
            // A value that is kept does not depend on the number of tries.
            if ct::open(x < ring::Q) {
                let y = part[c / 256][c % 256];
                part[c / 256][c % 256] = if a >= self.i { ring::add(y, x) } else { ring::sub(y, x) };
                c += 1;
            }
        }
    }

    /// Round 4, on all commitments and agree from each other party: (G6). The message is the opening.
    fn open(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        let mut r = Reader::new(msg);
        self.list(&mut r)?;
        let agreed = r.take(self.expected.len())?;
        r.done()?;
        if same(&self.expected, agreed) { Ok(self.opening.to_vec()) } else { Err(Abort::Test) }
    }

    /// Round 5, on all openings: (G7), the record, the string to store and a signature.
    fn certify(&self, msg: &[u8]) -> Result<Next, Abort> {
        let record = record(&self.s, &self.sid, (self.rho, self.salt), &self.listed, msg)?;
        let n = self.s.class.n();
        if !same(&self.waiting()[..], &self.guard[..]) {
            return Err(Abort::Own);
        }
        let kid = store::kid(&record);
        let seeds = if self.s.class.list.sets().is_empty() { self.seeds.len() } else { 0 };
        let length = 2 + record.len() + 32 * n + seeds + self.entries.len();
        let mut stored = Zeroizing::new(space(length)?);
        stored.extend_from_slice(&number(self.i));
        stored.extend_from_slice(&record);
        for a in 0..n - 1 {
            stored.extend_from_slice(&self.pair_key(&kid, a)[..]);
        }
        stored.extend_from_slice(&self.seeds[..seeds]);
        stored.extend_from_slice(&self.entries);
        let tag = store::tag(&kid, self.i, &stored[2 + record.len()..]);
        stored.extend_from_slice(&tag[..]);
        let text = store::certifies(&kid, self.i);
        let sig = ext::sign(&self.signer[0], store::CONTEXT, &text, &self.signer[1]).ok_or(Abort::Own)?;
        Ok(Next::Certify { record, stored, message: sig })
    }

    /// The key of the pair with the party at place a.
    fn pair_key(&self, kid: &Digest, a: usize) -> Zeroizing<[u8; 32]> {
        let pair = named(sets::with(self.i, 1 << a));
        secret(hash("glaze/key-pair", &[kid, &pair, &self.roots[a]]))
    }
}

/// The coordinator of key generation. It holds no secret.
pub struct Relay {
    s: Setup,
    /// The values for all of each round so far.
    seen: Vec<Vec<u8>>,
    /// Bytes of the value for all in each round, and of the parcel from each party to each other.
    common: [usize; 5],
    parcels: Vec<Vec<usize>>,
}

impl Relay {
    /// For a description.
    pub fn new(description: &[u8]) -> Result<Relay, Abort> {
        Ok(Relay::on(Setup::read(description)?))
    }

    pub(crate) fn on(s: Setup) -> Relay {
        let n = s.class.n();
        let (mut parcels, all) = (vec![vec![KEM + 32; n]; n], sets::subsets(n, s.class.m()));
        for x in 0..all.len() {
            let dealer = sets::dealer(n, all[x]);
            for j in 0..n {
                parcels[dealer][j] += 32 * (all[x] >> j & 1) as usize;
            }
        }
        Relay { common: [64, 64, 64, PACKED * s.opened() + 32, SIGNATURE], parcels, s, seen: Vec::new() }
    }

    /// Takes the messages of all parties, and gives each the values sent to all, then those sent to it.
    pub fn round(&mut self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let (n, round) = (self.parcels.len(), self.seen.len());
        if messages.len() != n || round >= 5 {
            return Err(Abort::Refused);
        }
        let (mut common, mut each) = (Vec::new(), vec![Vec::new(); n]);
        for i in 0..n {
            self.take(i, &messages[i], &mut common, &mut each)?;
        }
        let mut out = Vec::with_capacity(n);
        for j in 0..n {
            let mut reply = Vec::with_capacity(common.len() + each[j].len());
            reply.extend_from_slice(&common);
            reply.extend_from_slice(&core::mem::take(&mut each[j]));
            out.push(reply);
        }
        self.seen.push(common);
        Ok(out)
    }

    /// Cuts the message of party i into its value for all and its values for each other party.
    fn take(
        &self,
        i: usize,
        message: &[u8],
        common: &mut Vec<u8>,
        each: &mut [Vec<u8>],
    ) -> Result<(), Abort> {
        let mut r = Reader::new(message);
        common.extend_from_slice(r.take(self.common[self.seen.len()])?);
        self.parts(i, &mut r, each)?;
        r.done()
    }

    fn parts(&self, i: usize, r: &mut Reader, each: &mut [Vec<u8>]) -> Result<(), Abort> {
        for j in 0..each.len() {
            let part = r.take(self.width(i, j))?.to_vec();
            each[j].extend_from_slice(&part);
        }
        Ok(())
    }

    /// Bytes of the value from i to j in this round.
    fn width(&self, i: usize, j: usize) -> usize {
        if j == i || self.seen.len() >= 3 {
            0
        } else if self.seen.is_empty() {
            self.parcels[i][j]
        } else {
            32
        }
    }

    /// The record, from round 4 on. It counts only beside the certificate, which the last round gives.
    pub fn record(&self) -> Result<Vec<u8>, Abort> {
        if self.seen.len() < 4 {
            return Err(Abort::Refused);
        }
        let sid = view(&self.s, &self.seen[0]);
        record(&self.s, &sid, toss(&sid, &self.seen[1]), &self.seen[2], &self.seen[3])
    }
}

#[cfg(test)]
mod tests;

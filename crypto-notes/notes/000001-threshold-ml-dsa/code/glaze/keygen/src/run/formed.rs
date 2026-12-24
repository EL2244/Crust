//! Version 4, for the forms of specs/glaze-joined-forms.md. The name of a run fixes all parcels. Contributions travel
//! under a pad beside their commitment. Coin and sd leave under veils that only the values of all other parties open,
//! and the signature waits for gates from all. So a run that is copied or repeated shows nothing on a view that the good
//! party does not hold. In the late form the key lies on a grid, and only sums of contributions open.
use super::KEM;
use super::SIGNATURE;
use super::aligned;
use super::dealt_by;
use super::image;
use super::long;
use super::toss;
use super::view;
use crate::Abort;
use crate::Digest;
use crate::STACK;
use crate::Workers;
use crate::hash;
use crate::joined::GRID;
use crate::named;
use crate::number;
use crate::points;
use crate::same;
use crate::secret;
use crate::sets;
use crate::space;
use crate::store;
use crate::store::PACKED;
use crate::store::Setup;
use crate::store::formed::read;
use glaze::ring::Int;
use mldsa::keccak::Stream;
use mldsa::ring;
use mldsa::ring::Poly;
use pingo::ext;
use pingo::wire;
use pingo::wire::Reader;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// The digest of a build and its platform. Two builds that may compute otherwise name two digests.
pub type Build = [u8; 32];

/// Bytes of the fractions and of the wide values of a polynomial.
const FRACTION: usize = 32 * GRID as usize;
const WIDE: usize = 1024;
/// The inverse of 2^6 modulo q.
const DOWN: u32 = ring::Q - ((ring::Q - 1) >> GRID);

/// Bytes of the parts of a contribution: the fractions, the part of u_0 and the image.
fn parts(s: &Setup) -> [usize; 3] {
    let (c, on_grid) = (&s.class, s.class.list.grid() > 0);
    let centre = if c.centre.is_some() { c.polys() } else { 0 };
    let fractions = if on_grid { FRACTION * c.polys() } else { 0 };
    [fractions, centre * if on_grid { WIDE } else { PACKED }, PACKED * c.parts().1]
}

fn width(s: &Setup) -> usize {
    let p = parts(s);
    p[0] + p[1] + p[2]
}

/// The digest of the parcel from one party to another.
fn parcel(did: &Digest, from: usize, to: usize, bytes: &[u8]) -> Digest {
    hash("glaze/key-parcel", &[did, &number(from), &number(to), bytes]).digest64()
}

/// Adds a veil to 64 bytes, or takes it off. which is 0 for a coin, under sid, and 1 for sd, under lst. toward holds
/// the values of all other parties toward i.
fn veil(which: u8, name: &Digest, i: usize, toward: &[u8], x: &mut [u8]) {
    let v = secret::<64>(hash("glaze/key-veil", &[&[which], name, &number(i), toward]));
    for b in 0..64 {
        x[b] ^= v[b];
    }
}

/// The gate from one party to another on a list, under the root of the pair.
fn gate(lst: &Digest, from: usize, to: usize, root: &Digest) -> Zeroizing<[u8; 32]> {
    secret(hash("glaze/key-gate", &[lst, &number(from), &number(to), root]))
}

/// Adds up values of 32 bytes, by exclusive or.
fn sum(values: &[u8], out: &mut [u8; 32]) {
    for b in 0..values.len() {
        out[b % 32] ^= values[b];
    }
}

/// The stream that gives the commitment of party l and then the pad on its contribution.
fn sealing(sid: &Digest, l: usize, sd: &[u8]) -> Stream {
    hash("glaze/key-seal", &[sid, &number(l), sd]).finish()
}

/// Adds the next bytes of a stream.
fn cover(stream: &mut Stream, x: &mut [u8]) {
    let mut pad = Zeroizing::new([0u8; 64]);
    for part in x.chunks_mut(64) {
        stream.squeeze(&mut pad[..part.len()]);
        for b in 0..part.len() {
            part[b] ^= pad[b];
        }
    }
}

fn list_name(sid: &Digest, listed: &[u8]) -> Digest {
    hash("glaze/key-list", &[sid, listed]).digest64()
}

/// The contributions, once each sd opens its listed commitment.
fn opened(s: &Setup, sid: &Digest, listed: &[u8], sds: &[u8]) -> Result<Vec<Vec<u8>>, Abort> {
    let (size, mut out) = (64 + width(s), Vec::with_capacity(s.class.n()));
    for l in 0..s.class.n() {
        let (mut stream, mut com) = (sealing(sid, l, &sds[64 * l..64 * l + 64]), [0; 64]);
        stream.squeeze(&mut com);
        if com != listed[size * l..size * l + 64] {
            return Err(Abort::Test);
        }
        let mut op = listed[size * l + 64..size * (l + 1)].to_vec();
        cover(&mut stream, &mut op);
        out.push(op);
    }
    Ok(out)
}

/// What a record holds of u_0, and t.
type Public = (Vec<Poly>, Vec<Poly>);

/// From points, as in version 2.
fn from_points(s: &Setup, rho: &[u8; 32], ops: &[Vec<u8>]) -> Result<Public, Abort> {
    let (first, least) = (parts(s)[1], s.class.rows[0].t);
    let (mut sums, mut images) = (vec![[0u32; 256]; first / PACKED], Vec::new());
    for op in ops {
        let part = store::unpack(&op[..first])?;
        images.push(store::unpack(&op[first..])?);
        for x in 0..sums.len() {
            ring::add_assign(&mut sums[x], &part[x]);
        }
    }
    if !aligned(&images, least) || long(&sums) {
        return Err(Abort::Test);
    }
    let mut t = points::through(&images, least, 0);
    if s.class.centre.is_some() {
        let less = image(s, rho, &sums);
        for x in 0..t.len() {
            ring::sub_assign(&mut t[x], &less[x]);
        }
    }
    Ok((sums, t))
}

/// From masked sums, for a key on the grid.
fn from_sums(s: &Setup, rho: &[u8; 32], ops: &[Vec<u8>]) -> Result<Public, Abort> {
    let (p, polys, mask) = (parts(s), s.class.polys(), (1 << GRID) - 1);
    let (mut low, mut wide) = (vec![[0u32; 256]; polys], vec![0u32; p[1] / 4]);
    let mut t = vec![[0u32; 256]; s.class.parts().1];
    for op in ops {
        let fractions = wire::unpack(&op[..p[0]], GRID, 256 * polys)?;
        for c in 0..fractions.len() {
            low[c / 256][c % 256] = (low[c / 256][c % 256] + fractions[c]) & mask;
        }
        for (to, b) in wide.iter_mut().zip(op[p[0]..].chunks(4)) {
            *to = to.wrapping_add(u32::from_le_bytes([b[0], b[1], b[2], b[3]]));
        }
        let part = store::unpack(&op[p[0] + p[1]..])?;
        for x in 0..t.len() {
            ring::add_assign(&mut t[x], &part[x]);
        }
    }
    // U is the least value from U_0 on that has the fraction of the sum of all pieces.
    let (mut high, mut whole) = (vec![[0u32; 256]; wide.len() / 256], low.clone());
    for c in 0..wide.len() {
        let (j, at) = (c / 256, c % 256);
        if (wide[c] as i32).unsigned_abs() >= 1 << (18 + GRID) {
            return Err(Abort::Test);
        }
        let u = wide[c] as i32 + (low[j][at].wrapping_sub(wide[c]) & mask) as i32;
        (high[j][at], whole[j][at]) = (ring::from_signed(u >> GRID), ring::reduce_signed(u as i64));
    }
    let less = image(s, rho, &whole);
    for x in 0..t.len() {
        for c in 0..256 {
            t[x][c] = ring::mul(ring::sub(t[x][c], less[x][c]), DOWN);
        }
    }
    high.append(&mut low);
    Ok((high, t))
}

/// (G7) and the record, from the listed commitments with their padded values and all sd.
fn record(
    s: &Setup,
    sid: &Digest,
    tossed: ([u8; 32], Digest),
    listed: &[u8],
    sds: &[u8],
) -> Result<Vec<u8>, Abort> {
    let ops = opened(s, sid, listed, sds)?;
    let (centre, t) = if s.class.list.grid() > 0 {
        from_sums(s, &tossed.0, &ops)?
    } else {
        from_points(s, &tossed.0, &ops)?
    };
    let mut out = [&s.did[..], sid, &list_name(sid, listed), &tossed.1, &tossed.0].concat();
    store::pack(&centre, &mut out);
    store::pack(&t, &mut out);
    Ok(out)
}

/// A party's run. Each step takes it by value.
pub struct KeyGen {
    run: super::KeyGen,
    /// What round 1 sent to all.
    entry: Vec<u8>,
    /// The string behind the hedge of the signature.
    hedge: Box<Zeroizing<[u8; 64]>>,
    /// The string that opens the commitment, and the sum of the gates toward this party.
    sd: Box<Zeroizing<[u8; 64]>>,
    gates: Box<Zeroizing<[u8; 32]>>,
    #[cfg(test)]
    off: tests::Off,
}

/// What a step gives.
pub enum Next {
    /// The run and its next message.
    Send(Box<KeyGen>, Vec<u8>),
    /// The run ends. The caller acts as at the end of a run of version 1, and calls store::formed::load.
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
    /// Round 1, as in version 1, with the digest of this build and platform, which is not zero. The message is cm, the digest of the parcel
    /// for each other party, and these parcels.
    pub fn start(
        seed: &[u8; 64],
        i: usize,
        description: &[u8],
        build: &Build,
        count: u32,
        fresh: &[u8; 64],
    ) -> Result<(KeyGen, Vec<u8>), Abort> {
        ct::wiped!(STACK, { KeyGen::begin(read(description)?, seed, i, build, count, fresh) })
    }

    pub(crate) fn begin(
        s: Setup,
        seed: &[u8; 64],
        i: usize,
        build: &Build,
        count: u32,
        fresh: &[u8; 64],
    ) -> Result<(KeyGen, Vec<u8>), Abort> {
        if same(fresh, &[0; 64]) || same(fresh, seed) || *build == [0; 32] {
            return Err(Abort::Refused);
        }
        let bytes = secret::<64>(hash("glaze/key-build", &[seed, build, fresh]));
        let (mut run, plain) = super::KeyGen::begin(s, seed, i, count, &bytes)?;
        run.signer[1].zeroize();
        ct::open_slice(&plain);
        let (n, dealt, mut at) = (run.s.class.n(), dealt_by(&run.held, i), 64);
        let mut entry = Vec::with_capacity(64 * n);
        entry.extend_from_slice(&run.own);
        for a in 0..n - 1 {
            let (j, from) = (run.other(a), at);
            at += KEM + 32 + 32 * dealt.iter().filter(|&&x| run.held[x].0 >> j & 1 == 1).count();
            entry.extend_from_slice(&parcel(&run.s.did, i, j, &plain[from..at]));
        }
        let mut out = space(entry.len() + plain.len() - 64)?;
        out.extend_from_slice(&entry);
        out.extend_from_slice(&plain[64..]);
        let (sd, gates) = (Box::new(Zeroizing::new([0; 64])), Box::new(Zeroizing::new([0; 32])));
        let k = KeyGen {
            hedge: Box::new(run.draw(4, 0)),
            run,
            entry,
            sd,
            gates,
            #[cfg(test)]
            off: Default::default(),
        };
        Ok((k, out))
    }

    /// Takes the coordinator's reply to the last message. The workers share the draws and checks of round 3.
    pub fn reply<W: Workers + ?Sized>(mut self, msg: &[u8], workers: &W) -> Result<Next, Abort> {
        ct::wiped!(STACK, {
            let out = match self.run.round {
                1 => self.compare(msg)?,
                2 => self.commit(msg, workers)?,
                3 => self.open(msg)?,
                _ => return self.certify(msg),
            };
            self.run.round += 1;
            Ok(Next::Send(Box::new(self), out))
        })
    }

    /// Round 2, on all entries of round 1 and a parcel from each other party: (G2). The coin leaves under the values
    /// same that this run expects from all others, and same for each of them follows.
    fn compare(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        let k = &mut self.run;
        let (mut r, i, n) = (Reader::new(msg), k.i, k.s.class.n());
        let (entries, mut listed) = (r.take(64 * n * n)?, true);
        for a in 0..n - 1 {
            let j = k.other(a);
            let got = r.take(KEM + 32 + 32 * dealt_by(&k.held, j).len())?;
            let at = 64 * (n * j + 1 + i - usize::from(i > j));
            listed &= parcel(&k.s.did, j, i, got) == entries[at..at + 64];
        }
        r.done()?;
        if entries[64 * n * i..64 * n * (i + 1)] != self.entry {
            return Err(Abort::Refused);
        }
        #[cfg(test)]
        let listed = listed || self.off.parcels;
        if !listed {
            return Err(Abort::Test);
        }
        k.listed = entries.chunks(64 * n).flat_map(|e| &e[..64]).copied().collect();
        let got = k.unseal_all(&mut Reader::new(&msg[entries.len()..]))?;
        k.kem.zeroize();
        k.sid = view(&k.s, entries);
        let mut toward = Zeroizing::new(Vec::with_capacity(32 * (n - 1)));
        let mut out = Zeroizing::new(Vec::with_capacity(64 + 32 * (n - 1)));
        out.extend_from_slice(&k.draw::<64>(0, 0)[..]);
        for a in 0..n - 1 {
            let root = k.pair_root(a);
            k.roots.push(*root);
            toward.extend_from_slice(&secret::<32>(k.same_of([k.other(a), i], a, &k.sent[a]))[..]);
            out.extend_from_slice(&secret::<32>(k.same_of([i, k.other(a)], a, &got[a]))[..]);
        }
        veil(0, &k.sid, i, &toward, &mut out[..64]);
        k.sent.clear();
        k.expected = toward;
        Ok(out.to_vec())
    }

    /// Round 3: (G3), (G4), the toss and (G5). The message is the commitment, the padded contribution, and agree for
    /// each other party.
    fn commit<W: Workers + ?Sized>(&mut self, msg: &[u8], workers: &W) -> Result<Vec<u8>, Abort> {
        let k = &mut self.run;
        let (mut r, i, n) = (Reader::new(msg), k.i, k.s.class.n());
        let coins = r.take(64 * n)?;
        let sames = r.take(32 * (n - 1))?;
        r.done()?;
        if !k.coins_open(coins) || !same(&k.expected, sames) {
            return Err(Abort::Test);
        }
        k.expected.zeroize();
        (k.rho, k.salt) = toss(&k.sid, coins);
        let (entries, totals) = k.check(workers)?;
        k.entries = entries;
        k.again(&totals.common)?;
        k.opening = contribution(k, &totals.carried)?;
        let mut out = self.bind();
        let k = &mut self.run;
        k.run.zeroize();
        if !k.s.class.list.sets().is_empty() {
            k.seeds.zeroize();
        }
        *k.guard = k.waiting();
        let polys = k.s.class.polys();
        for a in 0..n - 1 {
            let (other, sums) = (k.other(a), &totals.common[a * polys..(a + 1) * polys]);
            out.extend_from_slice(&k.agree([i, other], a, sums)[..]);
            let back = k.agree([other, i], a, sums);
            k.expected.extend_from_slice(&back[..]);
        }
        Ok(out)
    }

    /// Commits to the contribution and pads it. sd names the contribution, so no fault puts two values under one pad.
    fn bind(&mut self) -> Vec<u8> {
        let k = &mut self.run;
        *self.sd = secret(hash("glaze/key-opener", &[&k.run[..], &k.sid, &k.opening]));
        let mut stream = sealing(&k.sid, k.i, &self.sd[..]);
        stream.squeeze(&mut k.own);
        cover(&mut stream, &mut k.opening);
        k.own = ct::open(k.own);
        ct::open_slice(&k.opening);
        let mut out = Vec::with_capacity(64 + k.opening.len() + 32 * (k.s.class.n() - 1));
        out.extend_from_slice(&k.own);
        out.extend_from_slice(&k.opening);
        out
    }

    /// Round 4, on all commitments with their padded values and agree from each other party: (G6). sd leaves under the
    /// gates that this run expects from all others, and a gate for each of them follows.
    fn open(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        let k = &mut self.run;
        let (mut r, i, n, size) = (Reader::new(msg), k.i, k.s.class.n(), 64 + width(&k.s));
        let listed = r.take(size * n)?;
        k.listed = space(listed.len())?;
        k.listed.extend_from_slice(listed);
        let agreed = r.take(k.expected.len())?;
        r.done()?;
        let own = &k.listed[size * i..size * (i + 1)];
        if own[..64] != k.own || own[64..] != k.opening[..] {
            return Err(Abort::Refused);
        }
        if !same(&k.expected, agreed) {
            return Err(Abort::Test);
        }
        let lst = list_name(&k.sid, &k.listed);
        let mut toward = Zeroizing::new(Vec::with_capacity(32 * (n - 1)));
        let mut out = Zeroizing::new(Vec::with_capacity(64 + 32 * (n - 1)));
        out.extend_from_slice(&self.sd[..]);
        for a in 0..n - 1 {
            toward.extend_from_slice(&gate(&lst, k.other(a), i, &k.roots[a])[..]);
            out.extend_from_slice(&gate(&lst, i, k.other(a), &k.roots[a])[..]);
        }
        sum(&toward, &mut self.gates);
        veil(1, &lst, i, &toward, &mut out[..64]);
        self.sd.zeroize();
        Ok(out.to_vec())
    }

    /// Round 5, on all sd and the sum of the gates: the test of this sum, (G7), and then the string to store and a
    /// signature, whose hedge names kid.
    fn certify(self, msg: &[u8]) -> Result<Next, Abort> {
        let k = &self.run;
        let (mut r, n) = (Reader::new(msg), k.s.class.n());
        let (sds, gates) = (r.take(64 * n)?, r.take(32)?);
        r.done()?;
        let gated = same(&self.gates[..], gates);
        #[cfg(test)]
        let gated = gated || self.off.gates;
        if !gated {
            return Err(Abort::Test);
        }
        let record = record(&k.s, &k.sid, (k.rho, k.salt), &k.listed, sds)?;
        if !same(&k.waiting()[..], &k.guard[..]) {
            return Err(Abort::Own);
        }
        let kid = store::kid(&record);
        let length = 2 + record.len() + 32 * n + k.seeds.len() + k.entries.len();
        let mut stored = Zeroizing::new(space(length)?);
        stored.extend_from_slice(&number(k.i));
        stored.extend_from_slice(&record);
        for a in 0..n - 1 {
            stored.extend_from_slice(&k.pair_key(&kid, a)[..]);
        }
        stored.extend_from_slice(&k.seeds);
        stored.extend_from_slice(&k.entries);
        let tag = store::tag(&kid, k.i, &stored[2 + record.len()..]);
        stored.extend_from_slice(&tag[..]);
        let text = store::certifies(&kid, k.i);
        let hedge = secret::<32>(hash("glaze/key-hedge", &[&self.hedge[..], &text]));
        let sig = ext::sign(&k.signer[0], store::CONTEXT, &text, &hedge).ok_or(Abort::Own)?;
        Ok(Next::Certify { record, stored, message: sig })
    }
}

/// The contribution of a run, from the dealt pieces and f.
fn contribution(k: &super::KeyGen, carried: &[Int]) -> Result<Zeroizing<Vec<u8>>, Abort> {
    let polys = k.s.class.polys();
    let mut out = Zeroizing::new(Vec::with_capacity(width(&k.s)));
    let mut lifted = Zeroizing::new(vec![[0u32; 256]; 2 * polys]);
    for j in 0..2 * polys {
        lifted[j] = glaze::fips::reduce(&carried[j]);
    }
    if k.s.class.list.grid() > 0 {
        masked(k, &carried[..polys], &mut out)?;
        let mut own = image(&k.s, &k.rho, &lifted[..polys]);
        for a in 0..k.s.class.n() - 1 {
            k.mask(a, &mut own);
        }
        store::pack(&own, &mut out);
        return Ok(out);
    }
    if let Some(v) = k.s.class.centre {
        k.recentre(v, &mut lifted[..polys])?;
        store::pack(&lifted[..polys], &mut out);
    }
    store::pack(&image(&k.s, &k.rho, &lifted[polys..]), &mut out);
    Ok(out)
}

/// Adds the masks of all pairs modulo 2^32, each value from so many bytes of the pair's stream.
fn add_masks(k: &super::KeyGen, wide: bool, x: &mut [u32]) {
    let mut b = Zeroizing::new([0u8; 4]);
    for a in 0..k.s.class.n() - 1 {
        let parts: [&[u8]; 3] = [&k.salt, &named(sets::with(k.i, 1 << a)), &k.roots[a]];
        let keyed = if wide { hash("glaze/key-wide", &parts) } else { hash("glaze/key-fraction", &parts) };
        let mut mask = keyed.finish();
        for c in 0..x.len() {
            mask.squeeze(&mut b[..if wide { 4 } else { 1 }]);
            let m = u32::from_le_bytes(*b);
            x[c] = if a >= k.i { x[c].wrapping_add(m) } else { x[c].wrapping_sub(m) };
        }
    }
}

/// Appends the fractions of the dealt pieces, and on a recentred key their sum with a noise, both under masks.
fn masked(k: &super::KeyGen, dealt: &[Int], out: &mut Vec<u8>) -> Result<(), Abort> {
    let mut x = Zeroizing::new(vec![0u32; 256 * dealt.len()]);
    for c in 0..x.len() {
        x[c] = dealt[c / 256][c % 256] as u32;
    }
    add_masks(k, false, &mut x);
    for c in 0..x.len() {
        x[c] &= (1 << GRID) - 1;
    }
    wire::pack(&x, GRID, out);
    if let Some(v) = k.s.class.centre {
        let key = k.draw(5, 0);
        let noise = crate::draws::centre(&k.s.class, v, &k.salt, k.i, &key).ok_or(Abort::Own)?;
        for c in 0..x.len() {
            x[c] = (dealt[c / 256][c % 256] as u32).wrapping_add(noise[c / 256][c % 256] as u32);
        }
        add_masks(k, true, &mut x);
        for c in 0..x.len() {
            out.extend_from_slice(&x[c].to_le_bytes());
        }
    }
    Ok(())
}

/// For test vectors: psi and the contribution of party 0, where run is seed, each held seed is its first half, sid and
/// the salt are zero and rho has the value 5 in each byte.
#[cfg(feature = "lab")]
pub(crate) fn pinned(
    s: Setup,
    own: &[u8; 64],
    seed: &Digest,
    workers: &dyn Workers,
) -> Result<[Vec<u8>; 2], Abort> {
    let mut k = super::KeyGen::begin(s, own, 0, 1, seed)?.0;
    k.seeds.chunks_mut(32).for_each(|x| x.copy_from_slice(&seed[..32]));
    (**k.run, k.rho) = (*seed, [5; 32]);
    for a in 0..k.s.class.n() - 1 {
        let root = k.pair_root(a);
        k.roots.push(*root);
    }
    let source = crate::draws::Source::new(&k.s.class, &k.sid, &k.salt, 0);
    let made = crate::rests::direct(&source, &k.seeds, &[], workers)?;
    let v = k.s.class.centre.ok_or(Abort::Refused)?;
    let psi = crate::draws::centre(&k.s.class, v, &k.salt, 0, &k.draw(5, 0)).ok_or(Abort::Own)?;
    let psi = psi.iter().flatten().flat_map(|x| x.to_le_bytes()).collect();
    Ok([psi, contribution(&k, &made.totals.carried)?.to_vec()])
}

/// For test vectors: what a record holds of U and t, from these contributions under the same rho.
#[cfg(feature = "lab")]
pub(crate) fn summed(s: &Setup, ops: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
    if ops.iter().any(|op| op.len() != width(s)) {
        return Err(Abort::Malformed);
    }
    let ((centre, t), mut out) = (from_sums(s, &[5; 32], ops)?, Vec::new());
    store::pack(&centre, &mut out);
    store::pack(&t, &mut out);
    Ok(out)
}

/// The coordinator. It holds no secret. It removes the veils, and passes on the sum of the gates toward a party, and no
/// single one.
pub struct Relay(super::Relay);

impl Relay {
    /// For a description.
    pub fn new(description: &[u8]) -> Result<Relay, Abort> {
        Ok(Relay::on(read(description)?))
    }

    pub(crate) fn on(s: Setup) -> Relay {
        let mut inner = super::Relay::on(s);
        inner.common = [64 * inner.s.class.n(), 64, 64 + width(&inner.s), 64, SIGNATURE];
        Relay(inner)
    }

    /// Takes the messages of all parties, and gives each the values sent to all, then those sent to it.
    pub fn round(&mut self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let (r, n) = (&mut self.0, messages.len());
        let round = r.seen.len();
        if n != r.parcels.len() || round >= 5 {
            return Err(Abort::Refused);
        }
        let (mut common, mut each) = (Vec::new(), vec![Vec::new(); n]);
        for i in 0..n {
            let mut from = Reader::new(&messages[i]);
            common.extend_from_slice(from.take(r.common[round])?);
            for j in 0..n {
                let part = if round == 3 && j != i { 32 } else { r.width(i, j) };
                each[j].extend_from_slice(from.take(part)?);
            }
            from.done()?;
        }
        if round % 2 == 1 {
            let sid = view(&r.s, &r.seen[0]);
            let name = if round == 1 { sid } else { list_name(&sid, &r.seen[2]) };
            for j in 0..n {
                veil(round as u8 / 2, &name, j, &each[j], &mut common[64 * j..64 * j + 64]);
            }
        }
        let mut out = Vec::with_capacity(n);
        for j in 0..n {
            let mut own = core::mem::take(&mut each[j]);
            if round == 3 {
                let mut gates = [0; 32];
                sum(&own, &mut gates);
                own = gates.to_vec();
            }
            out.push([&common[..], &own].concat());
        }
        r.seen.push(common);
        Ok(out)
    }

    /// The record, from round 4 on. It counts only beside the certificate, which the last round gives.
    pub fn record(&self) -> Result<Vec<u8>, Abort> {
        let r = &self.0;
        if r.seen.len() < 4 {
            return Err(Abort::Refused);
        }
        let sid = view(&r.s, &r.seen[0]);
        record(&r.s, &sid, toss(&sid, &r.seen[1]), &r.seen[2], &r.seen[3])
    }
}

#[cfg(test)]
mod tests;

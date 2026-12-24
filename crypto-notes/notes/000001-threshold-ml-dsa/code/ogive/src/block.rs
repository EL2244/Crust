//! Blocks: commitments open ahead of the message, by Commit, Open and Take.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Name;
use crate::Parties;
use crate::Party;
use crate::frame::GATE;
use crate::frame::LINK;
use crate::frame::TAG;
use crate::frame::f;
use crate::frame::h;
use crate::group::Group;
use crate::halves;
use crate::keeper::Attempt;
use crate::keeper::Drawn;
use crate::keeper::Keeper;
use crate::link::Link;
use crate::link::partners;
use crate::nonce;
use crate::pack::Reader;
use crate::params::BLOCK;
use crate::params::Form;
use crate::params::HALF_W;
use crate::params::SEED;
use crate::pool::Pool;
use crate::score;
use crate::signer::Signer;
use crate::switch::Rule;
use crate::switch::kept;
use crate::wipe::Wiped;
use crate::wipe::same;
use crate::wipe::xor;
use mldsa::Poly;

/// What Open keeps: the digests cm by place, the values of the sums and ct.
type Opened = (Vec<u8>, Vec<u16>, Digest);

/// A block between Commit and Take.
pub(crate) struct Block {
    pub pool: Name,
    pub first: u16,
    pub count: usize,
    sd: Wiped<[u8; SEED]>,
    cm: Digest,
    drawn: Vec<Vec<Drawn>>,
    /// In a box, so that its absence leaves no unset room.
    opened: Option<Box<Opened>>,
}

/// The head of a request on a block.
pub(crate) fn put_head(pool: &Name, first: u16, count: usize) -> Vec<u8> {
    let mut out = pool.to_vec();
    out.extend_from_slice(&first.to_le_bytes());
    out.push(count as u8);
    out
}
fn read_head(r: &mut Reader, b: &[u8]) -> Result<(Name, u16, usize), Abort> {
    Ok((r.array(b)?, r.word(b)?, usize::from(r.byte(b)?)))
}
/// The digest cm of party l's seed, and the pads that follow it in one stream, unless it runs out.
pub(crate) fn commitment(
    g: &Group,
    pid: &Digest,
    first: u16,
    count: usize,
    l: Party,
    sd: &[u8],
) -> (Digest, Option<Wiped<Vec<u16>>>) {
    let x = h(g.terms.form, b"commit").part(&g.gid).part(pid).word(first).word(count as u16);
    let (mut stream, mut cm) = (x.word(l).part(sd).open(), [0; 64]);
    stream.squeeze(&mut cm);
    (cm, halves::pads(&g.terms.row, &mut stream, count))
}
/// The name ct of a content.
pub(crate) fn content(
    g: &Group,
    pid: &Digest,
    s: Parties,
    first: u16,
    count: usize,
    cms: &[u8],
    sums: &[u8],
) -> Digest {
    let x = h(g.terms.form, b"content").part(&g.gid).part(pid).word(s).word(first).word(count as u16);
    x.part(cms).part(sums).public()
}
/// The values of count sums, each in two halves.
pub(crate) fn read_sums(g: &Group, b: &[u8], count: usize) -> Result<Vec<u16>, Abort> {
    let (len, mut out) = (halves::half_len(&g.terms.row), Vec::with_capacity(2 * HALF_W * count));
    if b.len() != 2 * count * len {
        return Err(Abort::Malformed);
    }
    for m in 0..2 * count {
        out.extend_from_slice(&halves::take_half(&g.terms.row, &b[len * m..len * (m + 1)])?);
    }
    Ok(out)
}
/// The pads of all places, if each seed opens its digest (B2). The coordinator runs this test before it relays seeds.
fn all_pads(
    g: &Group,
    pid: &Digest,
    places: &[Party],
    first: u16,
    count: usize,
    cms: &[u8],
    sds: &[u8],
) -> Result<Vec<Wiped<Vec<u16>>>, Abort> {
    let mut out = Vec::new();
    for at in 0..places.len() {
        let (cm, pads) = commitment(g, pid, first, count, places[at], &sds[SEED * at..SEED * (at + 1)]);
        if !same(&cm, &cms[64 * at..64 * (at + 1)]) {
            return Err(Abort::Coordinator);
        }
        match pads {
            Some(p) => out.push(p),
            None => return Err(Abort::Nobody),
        }
    }
    Ok(out)
}
/// The opened sums of a block, from public values alone.
pub(crate) fn opened_sums(
    g: &Group,
    pid: &Digest,
    places: &[Party],
    first: u16,
    count: usize,
    cms: &[u8],
    sums: &[u16],
    sds: &[u8],
) -> Result<Vec<Vec<Poly>>, Abort> {
    let pads = all_pads(g, pid, places, first, count, cms, sds)?;
    let (m, from, mut out) = (g.terms.row.modulus(), halves::sources(g.terms.form), Vec::new());
    for j in 0..count {
        let mut x = vec![0u16; 2 * HALF_W];
        for p in 0..2 * HALF_W {
            let (pair, at) = (from[p / HALF_W], HALF_W * j + p % HALF_W);
            let pad = halves::add(u32::from(pads[pair[0]].0[at]), u32::from(pads[pair[1]].0[at]), m);
            x[p] = halves::sub(u32::from(sums[2 * HALF_W * j + p]), pad, m) as u16;
        }
        out.push(halves::open(&g.terms.row, &x));
    }
    Ok(out)
}

/// The coins of Rime's test for attempt j.
fn coins(link: &Link, j: u16) -> Wiped<[u64; 64]> {
    let (bytes, mut out) = (link.stream(b"accept").word(j).stream(512), Wiped::new([0u64; 64]));
    for m in 0..64 {
        out.0[m] = crate::pack::bits_at(&bytes.0, 64 * m, 64);
    }
    out
}
/// All that a group draws for attempt j, with what it commits to, or None if a draw fails.
fn draw(g: &Group, link: &Link, toss: &Digest, j: u16) -> Option<(Drawn, Wiped<Vec<Poly>>)> {
    let x = nonce::draw(g, link, toss, j)?;
    if g.terms.form == Form::Three {
        let noise = score::noise(g, link, toss, j)?;
        Some((Drawn { y: x.y, noise, coins: Wiped::new([0; 64]) }, x.w))
    } else {
        Some((Drawn { y: x.y, noise: Wiped::new([0; 3]), coins: coins(link, j) }, x.w))
    }
}
/// Draws attempt j, and appends its part under the pad.
fn put_attempt(g: &Group, pool: &Pool, j: u16, pad: &[u16], out: &mut Vec<u8>) -> Option<Vec<Drawn>> {
    let (mut drawn, mut images) = (Vec::new(), Vec::new());
    for m in 0..pool.links.len() {
        let (x, w) = draw(g, &pool.links[m], &pool.toss, j)?;
        drawn.push(x);
        images.push(w);
    }
    let (row, mut part) = (&g.terms.row, Wiped::new(vec![0u16; HALF_W]));
    halves::code(row, g.terms.form, pool.at, &images[0].0, &images[images.len() - 1].0, &mut part.0);
    for p in 0..HALF_W {
        part.0[p] = halves::add(u32::from(part.0[p]), u32::from(pad[p]), row.modulus()) as u16;
    }
    halves::put_half(row, &part.0, out);
    Some(drawn)
}
/// The pad under which a link key travels from sender, between this party and its mate.
fn link_pad(s: &Signer, pool: &Pool, sender: Party) -> Wiped<Key> {
    f::<32>(s.key(pool.places[pool.at ^ 2]), LINK, u32::from(sender), &pool.pid)
}
/// gate(giver, ..) under the pair key with l.
fn gate(s: &Signer, l: Party, giver: Party, ct: &Digest) -> Wiped<[u8; SEED]> {
    f::<SEED>(s.key(l), GATE, u32::from(giver), ct)
}
/// The length of the link string that Open carries.
fn link_len(g: &Group) -> usize {
    if g.terms.form == Form::Three { 0 } else { 32 }
}
/// Whether Open takes a link key.
fn takes_link(g: &Group, pool: &Pool) -> bool {
    g.terms.form != Form::Three && (pool.link.is_none() || !kept(Rule::Once))
}
/// Whether Open goes on with this link string: after the first one it must be the string that the party took.
fn fits_link(g: &Group, pool: &Pool, link: &[u8]) -> bool {
    g.terms.form == Form::Three || takes_link(g, pool) || same(link, &pool.taken)
}
/// Leaves the seeds as they came, but in a test that drops the test of the own seed.
fn own_seed(sds: &mut [u8], at: usize, sd: &[u8; SEED]) {
    if !kept(Rule::OwnSeed) {
        sds[SEED * at..SEED * (at + 1)].copy_from_slice(sd);
    }
}

impl Keeper {
    /// Takes the block of a pool and first index out of the process.
    fn take_block(&mut self, pool: &Name, first: u16) -> Result<Block, Abort> {
        let mut at = 0;
        while at < self.blocks.len() && (self.blocks[at].pool != *pool || self.blocks[at].first != first) {
            at += 1;
        }
        if at < self.blocks.len() { Ok(self.blocks.remove(at)) } else { Err(Abort::Refused) }
    }
    /// The block and the reply of Commit, or None if a draw fails.
    fn committed(&self, at: usize, first: u16, count: usize) -> Result<Option<(Block, Vec<u8>)>, Abort> {
        let (g, pool, i) = (&self.s.g, &self.pools[at], self.s.i);
        let x = h(g.terms.form, b"token").part(&g.gid).part(&pool.pid).word(first).word(count as u16);
        let sd = f::<SEED>(self.s.key(i), TAG, 0, &x.word(i).public());
        let (cm, pads) = commitment(g, &pool.pid, first, count, i, &sd.0[..]);
        let pads = match pads {
            Some(p) => p,
            None => return Err(Abort::Nobody),
        };
        ct::open_slice(&cm);
        let (mut out, mut drawn) = (cm.to_vec(), Vec::new());
        for m in 0..count {
            match put_attempt(g, pool, first + m as u16, &pads.0[HALF_W * m..HALF_W * (m + 1)], &mut out) {
                Some(x) => drawn.push(x),
                None => return Ok(None),
            }
        }
        Ok(Some((Block { pool: pool.name(), first, count, sd, cm, drawn, opened: None }, out)))
    }
    /// Commit: draws the attempts a to a + K - 1 of a pool, and sends cm and their parts under pads. Among two pairs
    /// it also sends the mate's link key, in the same bytes for each block. A failed draw ends the pool.
    pub fn commit(&mut self, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(crate::wipe::STEP, {
            let mut r = Reader::new(Abort::Malformed);
            let (name, first, count) = read_head(&mut r, request)?;
            r.done(request)?;
            let at = self.pool(&name)?;
            let end = usize::from(first) + count;
            let fits = count >= 1 && count <= BLOCK && end <= usize::from(self.pools[at].attempts);
            if !fits || first < self.pools[at].next || !self.room_for_block(count) {
                return Err(Abort::Refused);
            }
            self.pools[at].next = end as u16;
            let (block, mut out) = match self.committed(at, first, count)? {
                Some(x) => x,
                None => {
                    self.forget(&name);
                    return Err(Abort::Nobody);
                }
            };
            let pool = &self.pools[at];
            if self.s.g.terms.form != Form::Three {
                let mut key = link_pad(&self.s, pool, self.s.i);
                let mate = pool.places[pool.at ^ 2];
                xor(&mut key.0[..], &pool.links[0].stream(b"link").word(mate).secret::<32>().0[..]);
                out.extend_from_slice(&key.0[..]);
            }
            self.blocks.push(block);
            Ok(out)
        })
    }
    /// Open: binds the block to all digests and the sum, and sends the seed under the gates of the partners. Among two
    /// pairs the first Open that passes takes the own link key, and later ones refuse another link string.
    pub fn open(&mut self, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(crate::wipe::STEP, {
            let mut r = Reader::new(Abort::Malformed);
            let (name, first, count) = read_head(&mut r, request)?;
            let mut block = self.take_block(&name, first)?;
            let at = self.pool(&name)?;
            if count != block.count || block.opened.is_some() {
                return Err(Abort::Refused);
            }
            let (g, pool, i) = (&self.s.g, &self.pools[at], self.s.i);
            let cms = r.take(request, 64 * pool.places.len())?;
            let sums = r.take(request, 2 * count * halves::half_len(&g.terms.row))?;
            let takes = takes_link(g, pool);
            let link = r.take(request, link_len(g))?;
            r.done(request)?;
            if !same(&cms[64 * pool.at..64 * (pool.at + 1)], &block.cm) {
                return Err(Abort::Coordinator);
            }
            if !fits_link(g, pool, &link) {
                return Err(Abort::Refused);
            }
            let values = read_sums(g, &sums, count)?;
            let ct = content(g, &pool.pid, pool.set, first, count, &cms, &sums);
            let others = partners(g.terms.form, pool.at);
            let mut out = Wiped::new(Vec::with_capacity(SEED * (1 + others.len())));
            out.0.extend_from_slice(&block.sd.0[..]);
            for m in 0..others.len() {
                let l = pool.places[others[m]];
                xor(&mut out.0[..SEED], &gate(&self.s, l, l, &ct).0[..]);
                out.0.extend_from_slice(&gate(&self.s, l, i, &ct).0[..]);
            }
            if takes {
                let mut key = link_pad(&self.s, pool, pool.places[pool.at ^ 2]);
                xor(&mut key.0[..], &link);
                self.pools[at].link = Some(key);
                self.pools[at].taken.copy_from_slice(&link);
            }
            block.opened = Some(Box::new((cms, values, ct)));
            self.blocks.push(block);
            Ok(out.0.to_vec())
        })
    }
    /// Take: tests all seeds, the own one too, opens the sums and marks the attempts free. It sends nothing.
    pub fn take(&mut self, request: &[u8]) -> Result<(), Abort> {
        ct::wiped!(crate::wipe::STEP, {
            let mut r = Reader::new(Abort::Malformed);
            let (name, first, count) = read_head(&mut r, request)?;
            let mut block = self.take_block(&name, first)?;
            let pool = &self.pools[self.pool(&name)?];
            let (cms, sums, ct) = match block.opened.take() {
                Some(x) => *x,
                None => return Err(Abort::Refused),
            };
            if count != block.count {
                return Err(Abort::Refused);
            }
            let mut sds = r.take(request, SEED * pool.places.len())?;
            r.done(request)?;
            own_seed(&mut sds, pool.at, &block.sd.0);
            let mut w = opened_sums(&self.s.g, &pool.pid, &pool.places, first, count, &cms, &sums, &sds)?;
            let set = pool.set;
            for m in 0..count {
                let (w, drawn) = (w.remove(0), block.drawn.remove(0));
                self.free.push(Attempt { pool: name, set, j: first + m as u16, ct, w, drawn });
            }
            Ok(())
        })
    }
}

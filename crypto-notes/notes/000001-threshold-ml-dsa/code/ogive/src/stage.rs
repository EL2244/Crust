//! Three signers after the message: Score, Claim, Release and Reclaim. Entry e of a vector of a stage is bit e of a
//! word. Groups go by number in digests, and by the order led, held in a party's own state.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Party;
use crate::frame::Framed;
use crate::frame::SEAL;
use crate::frame::f;
use crate::frame::h;
use crate::group::Group;
use crate::group::Pick;
use crate::halves::add;
use crate::halves::sub;
use crate::keeper::Keeper;
use crate::keeper::head;
use crate::link::Link;
use crate::link::partners;
use crate::list::List;
use crate::list::Step;
use crate::list::half;
use crate::list::opened;
use crate::pack::Bits;
use crate::pack::Reader;
use crate::pack::bits_at;
use crate::pack::holds_bits;
use crate::params::Form::Three;
use crate::params::HALF_Z;
use crate::params::P;
use crate::params::Row;
use crate::pool::Kit;
use crate::pool::Pool;
use crate::response;
use crate::score;
use crate::signer::Signer;
use crate::switch::Rule;
use crate::switch::kept;
use crate::wipe::Wiped;
use crate::wipe::same;
use crate::wipe::xor;
use core::hint::black_box;
use rime::parts;
use zeroize::Zeroize;

/// What a list keeps of its last stage.
pub(crate) struct Stage {
    /// The digest d, which is secret after a Claim, and the public digest pb of the requests.
    pub d: Wiped<Digest>,
    pub pb: Digest,
    /// The places with a pick, by their number in the list, with their picks, kits and the own values o.
    pub places: Vec<usize>,
    pub picks: Vec<Pick>,
    pub kits: Wiped<Vec<Kit>>,
    pub o: Wiped<Vec<[u8; 2]>>,
    /// After Release: the own seal and the called place.
    pub seal: Wiped<Key>,
    pub called: usize,
}
impl Stage {
    pub(crate) fn new(d1: &Digest) -> Self {
        let (kits, o, seal) = (Wiped::new(Vec::new()), Wiped::new(Vec::new()), Wiped::new([0; 32]));
        Self { d: Wiped::new(*d1), pb: *d1, places: Vec::new(), picks: Vec::new(), kits, o, seal, called: 0 }
    }
}

/// Bits of the reply to Score on s places.
pub(crate) fn reply_bits(row: &Row, s: usize) -> usize {
    (row.circle() + 1) * s * (s + 1) / 2 + 2 * s * row.bits as usize
}
/// The digest pb after a request.
pub(crate) fn asked(pb: &Digest, request: &[u8]) -> Digest {
    h(Three, b"asked").part(pb).part(request).public()
}
/// The mask of the seal of party i.
pub(crate) fn sealing(pb: &Digest, i: Party, seal: &[u8]) -> Wiped<Vec<u32>> {
    response::mask(h(Three, b"mask").part(pb).word(i).part(seal))
}
/// All ones if the low bit of x is set.
fn spread(x: u64) -> u64 {
    black_box((x & 1).wrapping_neg())
}
/// All ones under a rule that is kept, and zero under one that a test drops.
fn under(rule: Rule) -> u64 {
    u64::from(kept(rule)).wrapping_neg()
}
/// count words from a stream.
pub(crate) fn words(x: Framed, count: usize) -> Wiped<Vec<u64>> {
    let (b, mut out) = (x.stream(8 * count), Wiped::new(vec![0u64; count]));
    for m in 0..count {
        out.0[m] = bits_at(&b.0, 64 * m, 64);
    }
    out
}
/// Turns a table by a secret amount, so that entry x becomes the old entry x + by modulo its length, a power of two.
fn turn(table: &mut [u64], by: u32) {
    let (len, mut step) = (table.len(), 0);
    let mut old = Wiped::new(vec![0u64; len]);
    while 1 << step < len {
        old.0.copy_from_slice(table);
        let mask = spread(u64::from(by >> step));
        for x in 0..len {
            table[x] ^= mask & (old.0[x] ^ old.0[(x + (1 << step)) % len]);
        }
        step += 1;
    }
}
/// The entry of a table at a secret place.
fn entry(table: &[u64], at: u32) -> u64 {
    let mut out = 0;
    for x in 0..table.len() {
        out |= table[x] & spread(u64::from((x as u32 ^ at).wrapping_sub(1) >> 31));
    }
    out
}
/// Bit v of a word, for a secret v below size.
fn bit(word: u128, v: u32, size: usize) -> u64 {
    let mut out = 0;
    for x in 0..size {
        out |= (word >> x) as u64 & 1 & u64::from((x as u32 ^ v).wrapping_sub(1) >> 31);
    }
    out
}
/// The cancelling masks: uniform above the diagonal, with a zero sum over the places in each entry.
pub(crate) fn cancelling(link: &Link, d: &Digest, s: usize) -> Wiped<Vec<u64>> {
    let (mut m, mut sum) = (words(link.stream(b"cancel").part(d), s), 0u64);
    for k in 0..s {
        let above = m.0[k] & (!1u64 << k) & under(Rule::Cancel);
        m.0[k] = above | (sum & (1 << k));
        sum ^= above;
    }
    m
}
/// The pieces of the vectors e_k: the constant 1 as a piece of group 0 at entry k, and hiding bits above it.
fn vectors(link: &Link, group: usize, d: &Digest, s: usize) -> Wiped<Vec<u64>> {
    let mut e = words(link.stream(b"hide").part(d), s);
    for k in 0..s {
        e.0[k] = (e.0[k] & (!1u64 << k) & under(Rule::Hide)) | (u64::from(group == 0) << k);
    }
    e
}
fn veil(link: &Link, opened: &Digest, place: usize, kit: usize) -> u64 {
    let x = link.stream(b"veil").part(opened).word(place as u16).word(kit as u16).secret::<1>();
    u64::from(x.0[0]) & under(Rule::Veil)
}
/// The reply to Score, on the digest d of the stage, whose first kit has the number kit.
fn tables(row: &Row, pool: &Pool, list: &List, kit: usize) -> Vec<u8> {
    let (x, size, width) = (&list.stage, row.circle(), row.bits as usize);
    let (s, d, led, held) = (x.places.len(), &*x.d.0, &pool.links[0], &pool.links[1]);
    let mut out = Bits::new(reply_bits(row, s));
    for k in 0..s {
        out.put(u64::from(x.o.0[k][0]).wrapping_add(veil(led, &list.opened, x.places[k], kit + k)), width);
    }
    for k in 0..s {
        out.put(veil(held, &list.opened, x.places[k], kit + k), width);
    }
    let (e0, e1) = (vectors(led, pool.at, d, s), vectors(held, (pool.at + 2) % 3, d, s));
    let mut zero = words(led.stream(b"zero").part(d), s * (size + 1));
    let other = words(held.stream(b"zero").part(d), s * (size + 1));
    let (own, far) =
        (words(led.stream(b"row").part(d), s * size), words(held.stream(b"row").part(d), s * size));
    let (cancel, mut terms) = (cancelling(led, d, s), Wiped::new(vec![0u64; size]));
    for m in 0..zero.0.len() {
        zero.0[m] ^= other.0[m];
    }
    for k in 0..s {
        let (bits, o) = (&x.kits.0[k].bits, &x.o.0[k]);
        for v in 0..size {
            let (b0, b1) = (spread((bits[0] >> v) as u64), spread((bits[1] >> v) as u64));
            terms.0[v] = (b0 & (e0.0[k] ^ e1.0[k])) ^ (b1 & e0.0[k]) ^ zero.0[(size + 1) * k + v];
        }
        turn(&mut terms.0, u32::from(o[0]).wrapping_add(u32::from(o[1])).wrapping_add(row.lo()));
        for v in 0..size {
            out.put((terms.0[v] ^ cancel.0[k] ^ (own.0[size * k + v] & under(Rule::Rows))) >> k, s - k);
        }
        let pad = entry(&far.0[size * k..size * (k + 1)], u32::from(o[0])) & under(Rule::Rows);
        out.put((pad ^ (zero.0[(size + 1) * k + size] & under(Rule::Spare))) >> k, s - k);
    }
    out.bytes.0.to_vec()
}

/// A word as a part of eight bytes.
fn long(d: Framed, x: u64) -> Framed {
    d.part(&x.to_le_bytes())
}
/// Claim, on told and the claimed bits of the first count places. It tests only told's length and padding.
fn claim(row: &Row, at: usize, x: &mut Stage, told: &[u8], claimed: u64, count: usize) -> Result<(), Abort> {
    let (s, width, size) = (x.places.len(), row.bits as usize, row.circle());
    if !holds_bits(told, s * width) {
        return Err(Abort::Malformed);
    }
    let (led, held, lacked) = (at, (at + 2) % 3, (at + 1) % 3);
    let (mut o, mut pc) = (Wiped::new(vec![0u8; 3 * s]), Wiped::new([0u64; 3]));
    for k in 0..s {
        o.0[s * led + k] = x.o.0[k][0];
        o.0[s * held + k] = x.o.0[k][1];
        o.0[s * lacked + k] = bits_at(told, width * k, width) as u8;
    }
    for k in 0..count {
        let sum =
            u32::from(o.0[k]).wrapping_add(u32::from(o.0[s + k])).wrapping_add(u32::from(o.0[2 * s + k]));
        let v = sum.wrapping_add(row.lo()) & (size as u32 - 1);
        pc.0[led] |= bit(x.kits.0[k].bits[0], v, size) << k;
        pc.0[held] |= bit(x.kits.0[k].bits[1], v, size) << k;
    }
    pc.0[lacked] = pc.0[led] ^ pc.0[held] ^ claimed;
    let read = under(Rule::Pieces) & (under(Rule::Earlier) | claimed);
    let mut d = h(Three, b"claim").part(&x.d.0[..]);
    for m in 0..3 {
        d = d.part(&o.0[s * m..s * (m + usize::from(kept(Rule::Told)))]);
    }
    d = long(d.word(count as u16), claimed);
    x.d = long(long(long(d, pc.0[0] & read), pc.0[1] & read), pc.0[2] & read).secret();
    Ok(())
}
/// (L4): the pieces of both own groups are true.
fn true_coin(pool: &Pool, d1: &Digest, coin: &[u8]) -> bool {
    let mut fine = true;
    for m in 0..2 {
        let group = (pool.at + 2 * m) % 3;
        let mut piece = half(&pool.links[m], d1, pool.places[group]);
        if kept(Rule::Halves) {
            xor(&mut piece.0[..], &half(&pool.links[m], d1, pool.places[(group + 1) % 3]).0[..]);
        }
        fine &= same(&piece.0[..], &coin[32 * group..32 * (group + 1)]);
    }
    fine
}
/// Opens a stage on the next n places: picks, kits from number kit on, the digest d and the own values o.
fn enter(g: &Group, pool: &mut Pool, list: &mut List, n: usize, kit: usize) {
    let (mut places, mut picks, mut hashes) = (Vec::new(), Vec::new(), Vec::new());
    for k in list.done..list.done + n {
        if let Some(p) = list.pick(g, k) {
            hashes.extend_from_slice(&p.ctilde);
            places.push(k);
            picks.push(p);
        }
    }
    let s = places.len();
    let (mut kits, mut o) = (Wiped::new(Vec::with_capacity(s)), Wiped::new(vec![[0u8; 2]; s]));
    for k in 0..s {
        kits.0.push(Kit { mask: pool.kits.0[kit + k].mask, bits: pool.kits.0[kit + k].bits });
    }
    if kept(Rule::Counter) {
        for m in usize::from(pool.counter)..kit + s {
            pool.kits.0[m].zeroize();
        }
        pool.counter = (kit + s) as u16;
    }
    for k in 0..s {
        for m in 0..2 {
            let (x, w) = (&list.attempts[places[k]].drawn[m], parts::times(65, &picks[k].c, &pool.shares[m]));
            let count = score::count(&g.scale, &x.y, &w, &x.noise) as u8;
            o.0[k][m] = kits.0[k].mask[m].wrapping_add(count) & (g.terms.row.circle() - 1) as u8;
        }
    }
    let x = &mut list.stage;
    x.d = h(Three, b"stage").part(&x.d.0[..]).word(n as u16).word(kit as u16).part(&hashes).secret();
    (x.places, x.picks, x.kits, x.o) = (places, picks, kits, o);
    list.done += n;
}
/// key(owner, ..) under the pair key with l.
fn key(s: &Signer, l: Party, owner: Party, lb: &Digest) -> Wiped<Key> {
    f::<32>(s.key(l), SEAL, u32::from(owner), lb)
}
/// The key for partner l, under the cover of the group that l lacks.
fn covered(s: &Signer, l: Party, lacked: &Link, lb: &Digest) -> Wiped<Key> {
    let mut sent = key(s, l, l, lb);
    if kept(Rule::Cover) {
        xor(&mut sent.0[..], &lacked.stream(b"cover").part(lb).secret::<32>().0[..]);
    }
    sent
}
/// The coded half of the two responses at place k of the stage, with the common mask on lb.
fn coded(pool: &Pool, list: &List, k: usize, lb: &Digest) -> Wiped<Vec<u32>> {
    let (x, c) = (&list.attempts[list.stage.places[k]], &list.stage.picks[k].c);
    let led = response::respond(&x.drawn[0].y, &parts::times(65, c, &pool.shares[0]), response::THIRD);
    let held = response::respond(&x.drawn[1].y, &parts::times(65, c, &pool.shares[1]), response::THIRD);
    let mut m = response::mask(h(Three, b"blind").part(&pool.common.0[..]).part(lb));
    for p in 0..HALF_Z {
        let q = p + HALF_Z;
        m.0[p] = if pool.at == 0 {
            add(sub(add(led.0[p], held.0[p], P), held.0[q], P), m.0[p], P)
        } else if pool.at == 1 {
            add(sub(add(held.0[q], led.0[q], P), led.0[p], P), m.0[p], P)
        } else {
            sub(add(held.0[p], led.0[q], P), m.0[p], P)
        };
    }
    m
}

impl Keeper {
    /// Score: opens a stage on the next n places of a list, after the test of the coin or a claim of misses.
    pub fn score(&mut self, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(crate::wipe::STEP, {
            let mut list = self.take_list(&head(request)?)?;
            let at = self.pool(&list.pool)?;
            let (g, pool, mut r) = (&self.s.g, &mut self.pools[at], Reader::new(Abort::Malformed));
            r.skip(request, 16)?;
            let (n, kit, reply) =
                (usize::from(r.byte(request)?), usize::from(r.word(request)?), r.rest(request)?);
            if g.terms.form != Three || list.step == Step::Released {
                return Err(Abort::Refused);
            }
            if list.step == Step::Tested {
                let s = list.stage.places.len();
                claim(&g.terms.row, pool.at, &mut list.stage, &reply, 0, s)?;
            } else if reply.len() != 96 {
                return Err(Abort::Malformed);
            } else if !true_coin(pool, &list.d1, &reply) {
                return Err(Abort::Nobody);
            } else {
                list.opened = opened(g, &list.d1, &reply);
                list.stage.d = Wiped::new(list.opened);
                list.coin = reply;
            }
            let places = n >= 1 && list.done + n <= list.attempts.len();
            if !places || kit < usize::from(pool.counter) || kit + n > pool.kits.0.len() {
                return Err(Abort::Refused);
            }
            list.stage.pb = asked(&list.stage.pb, request);
            enter(g, pool, &mut list, n, kit);
            let out = tables(&g.terms.row, pool, &list, kit);
            list.step = Step::Tested;
            self.lists.push(list);
            Ok(out)
        })
    }
    /// Release: claims misses up to place k of the stage and a pass there, and sends the sealed half of the response
    /// with the covered keys for the two others.
    pub fn release(&mut self, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(crate::wipe::STEP, {
            let mut list = self.take_list(&head(request)?)?;
            let pool = &self.pools[self.pool(&list.pool)?];
            let (s, i, mut r) = (&self.s, self.s.i, Reader::new(Abort::Malformed));
            r.skip(request, 16)?;
            let (k, told) = (usize::from(r.byte(request)?), r.rest(request)?);
            if s.g.terms.form != Three || list.step != Step::Tested || k < 1 || k > list.stage.places.len() {
                return Err(Abort::Refused);
            }
            claim(&s.g.terms.row, pool.at, &mut list.stage, &told, 1 << (k - 1), k)?;
            let lb: Wiped<Digest> = h(Three, b"call").part(&list.stage.d.0[..]).word(k as u16).secret();
            list.stage.pb = asked(&list.stage.pb, request);
            let others = partners(Three, pool.at);
            let mut seal = key(s, pool.places[others[0]], i, &lb.0);
            xor(&mut seal.0[..], &key(s, pool.places[others[1]], i, &lb.0).0[..]);
            let (mut m, mask) = (coded(pool, &list, k - 1, &lb.0), sealing(&list.stage.pb, i, &seal.0[..]));
            for p in 0..HALF_Z {
                m.0[p] = add(m.0[p], mask.0[p], P);
            }
            let mut out = Vec::with_capacity(crate::params::PART + 64);
            out.extend_from_slice(&response::packed(&m.0).0);
            for a in 0..2 {
                let l = pool.places[others[a]];
                let lacked = &pool.links[usize::from(others[a] == (pool.at + 1) % 3)];
                out.extend_from_slice(&covered(s, l, lacked, &lb.0).0[..]);
            }
            let called = list.stage.places[k - 1];
            list.stage = Stage { seal, called, d: lb, ..Stage::new(&list.stage.pb) };
            list.step = Step::Released;
            self.lists.push(list);
            Ok(out)
        })
    }
    /// Reclaim: on the own seal, frees the places after the called one and forgets the list. It sends nothing.
    pub fn reclaim(&mut self, request: &[u8]) -> Result<(), Abort> {
        ct::wiped!(crate::wipe::SMALL, {
            let mut list = self.take_list(&head(request)?)?;
            if request.len() != 48 {
                return Err(Abort::Malformed);
            }
            if list.step != Step::Released {
                return Err(Abort::Refused);
            }
            if !same(&request[16..], &list.stage.seal.0[..]) && kept(Rule::Showing) {
                return Err(Abort::Nobody);
            }
            let mut later = list.attempts.split_off(list.stage.called + usize::from(kept(Rule::Mark)));
            self.free.append(&mut later);
            Ok(())
        })
    }
}

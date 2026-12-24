//! Two pairs after the message: Flags, Answer and Call.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::Party;
use crate::frame::h;
use crate::group::Group;
use crate::group::Pick;
use crate::keeper::Keeper;
use crate::keeper::head;
use crate::list::List;
use crate::list::Step;
use crate::list::half;
use crate::list::opened;
use crate::pack::Reader;
use crate::params::Form;
use crate::params::HALF_Z;
use crate::params::PART;
use crate::pool::Pool;
use crate::response;
use crate::sets;
use crate::switch::Rule;
use crate::switch::kept;
use crate::wipe::Wiped;
use crate::wipe::same;
use crate::wipe::xor;
use core::hint::black_box;
use rime::parts;

/// A place whose body has left, or was filled.
pub(crate) struct Place {
    pub k: usize,
    pub pick: Pick,
    pub show: Wiped<Key>,
    /// The flag, and 1 if the body counts as sent.
    pub marks: Wiped<[u8; 2]>,
}
/// What a list keeps of its chain.
pub(crate) struct Chain {
    /// The next chain value, and the link keys of the two parties of the other pair.
    pub ch: Wiped<Digest>,
    pub far: Vec<Wiped<Key>>,
    pub places: Vec<Place>,
}
impl Chain {
    pub(crate) fn new() -> Self {
        Self { ch: Wiped::new([0; 64]), far: Vec::new(), places: Vec::new() }
    }
}

/// The value of a link key in the coin of the other pair.
pub(crate) fn across(form: Form, link: &Key, d1: &Digest) -> Wiped<Key> {
    if kept(Rule::Across) { h(form, b"across").part(link).part(d1).secret() } else { Wiped::new([0; 32]) }
}
pub(crate) fn key(form: Form, link: &Key, d: &Digest, k: usize, b: u8) -> Wiped<Key> {
    h(form, b"key").part(link).part(d).word(k as u16).part(&[b]).secret()
}
fn start(form: Form, link: &Key, d: &Digest) -> Wiped<Key> {
    h(form, b"start").part(link).part(d).secret()
}
/// The first chain value of a group, from both values of mate and both values of start.
pub(crate) fn begin(form: Form, d: &Digest, group: Parties, values: &[u8]) -> Wiped<Digest> {
    if kept(Rule::Start) {
        h(form, b"begin").part(d).word(group).part(values).secret()
    } else {
        Wiped::new([0; 64])
    }
}
/// The next chain value. keys holds both keys for a miss if the flag is 1, and zeros if it is 0.
pub(crate) fn next(form: Form, ch: &Digest, flag: u8, keys: &[u8]) -> Wiped<Digest> {
    h(form, b"chain").part(ch).part(&[flag]).part(&keys[..if kept(Rule::Both) { 64 } else { 32 }]).secret()
}
/// The string from which the sender took its link key. Pads and fill read it, so that two link keys give unrelated
/// pads.
fn owned(taken: &[u8]) -> &[u8] {
    &taken[..if kept(Rule::Owned) { 32 } else { 0 }]
}
/// The pad of a body: the low bit of its first byte for the flag, and 32 bytes for the key.
pub(crate) fn body_pad(form: Form, ch: &Digest, j: Party, taken: &[u8]) -> Wiped<[u8; 33]> {
    h(form, b"body").part(ch).word(j).part(owned(taken)).secret()
}
/// show, from a chain value and both keys for a pass.
pub(crate) fn show(form: Form, ch: &Digest, keys: &[u8]) -> Wiped<Key> {
    h(form, b"show").part(&ch[..if kept(Rule::Live) { 64 } else { 0 }]).part(keys).secret()
}
pub(crate) fn slot_pad(form: Form, ch: &Digest, show: &Key, j: Party, taken: &[u8]) -> Wiped<Vec<u8>> {
    let x = h(form, b"slot").part(ch).part(&show[..if kept(Rule::Lock) { 32 } else { 0 }]);
    x.word(j).part(owned(taken)).stream(PART)
}
/// The keys of both far parties for the bit b at place k.
fn far_keys(form: Form, x: &Chain, d: &Digest, k: usize, b: u8) -> Wiped<[u8; 64]> {
    let mut out = Wiped::new([0; 64]);
    out.0[..32].copy_from_slice(&key(form, &x.far[0].0, d, k, b).0[..]);
    out.0[32..].copy_from_slice(&key(form, &x.far[1].0, d, k, b).0[..]);
    out
}
/// All ones if the bit is 1.
fn spread(bit: u8) -> u8 {
    black_box(bit.wrapping_neg())
}
/// Sets out to x under a mask of ones, and leaves it under a mask of zeros.
fn choose(mask: u8, x: &[u8], out: &mut [u8]) {
    for m in 0..out.len() {
        out[m] ^= mask & (out[m] ^ x[m]);
    }
}
/// (L4), then the start of the chain. It gives the own values of mate and start.
fn open_chain(g: &Group, pool: &Pool, link: &Key, list: &mut List, coin: Vec<u8>) -> Result<Vec<u8>, Abort> {
    let (form, own, first) = (g.terms.form, &pool.links[0], pool.at & 2);
    let mut piece = half(own, &list.d1, pool.places[first]);
    xor(&mut piece.0[..], &half(own, &list.d1, pool.places[first + 1]).0[..]);
    for m in 0..2 {
        list.chain.far.push(own.stream(b"link").word(pool.places[(first ^ 2) + m]).secret());
        xor(&mut piece.0[..], &across(form, &list.chain.far[m].0, &list.d1).0[..]);
    }
    if !same(&piece.0[..], &coin[16 * first..16 * first + 32]) {
        return Err(Abort::Nobody);
    }
    list.opened = opened(g, &list.d1, &coin);
    list.coin = coin;
    let (d, mut values) = (&list.opened, Wiped::new(Vec::with_capacity(128)));
    for m in 0..2 {
        values.0.extend_from_slice(
            &own.stream(b"mate").part(d).word(pool.places[first + m]).secret::<32>().0[..],
        );
    }
    for m in 0..2 {
        values.0.extend_from_slice(&start(form, &list.chain.far[m].0, d).0[..]);
    }
    let group = sets::only(pool.places[first]) | sets::only(pool.places[first + 1]);
    list.chain.ch = begin(form, d, group, &values.0);
    let at = 32 * (pool.at & 1);
    Ok(crate::pack::join(&values.0[at..at + 32], &start(form, link, d).0[..]))
}
/// The own part of the response at place k, packed.
fn part(pool: &Pool, list: &List, k: usize, pick: &Pick) -> Wiped<Vec<u8>> {
    let z = response::respond(&list.attempts[k].drawn[0].y, &parts::times(65, &pick.c, &pool.shares[0]), 1);
    response::packed(&z.0[HALF_Z * (pool.at & 1)..HALF_Z * (pool.at & 1) + HALF_Z])
}
/// The flag of the group at place k, by Rime's test.
fn flag(g: &Group, pool: &Pool, list: &List, k: usize, pick: &Pick) -> u8 {
    let (x, w) = (&list.attempts[k].drawn[0], parts::times(65, &pick.c, &pool.shares[0]));
    let e = parts::exponent(1, g.terms.row.ln_mz, &x.y, &w, parts::energy(&w));
    u8::from(parts::accept(&g.trials, e, &x.coins.0))
}
/// The bodies of the next n places and the slots of the list: the flags, the keys, then the slots. All start as fill,
/// which a body or part replaces while a slot is left. With no slots each body is written.
fn bodies(g: &Group, pool: &Pool, link: &Key, list: &mut List, n: usize) -> Wiped<Vec<u8>> {
    let (form, i, d, mut picks) = (g.terms.form, pool.i, list.opened, Vec::new());
    for k in list.done..list.done + n {
        if let Some(p) = list.pick(g, k) {
            picks.push((k, p));
        }
    }
    let (s, w) = (picks.len(), list.slots);
    let (keys, slots) = (s.div_ceil(8), s.div_ceil(8) + 32 * s);
    let fill = if kept(Rule::Fill) { pool.links[0].stream(b"fill") } else { h(form, b"fill") };
    let fill = fill.part(&d).word(i).part(owned(&pool.taken));
    let mut out = fill.stream(if w == 0 { 0 } else { slots + PART * w });
    if w == 0 {
        out = Wiped::new(vec![0; slots]);
    }
    let mut used = Wiped::new([0u8]);
    for m in 0..s {
        let (k, pick) = picks.remove(0);
        let b = flag(g, pool, list, k, &pick);
        let sent = u8::from(w == 0) | (used.0[0].wrapping_sub(w as u8) >> 7);
        let mut body = body_pad(form, &list.chain.ch.0, i, &pool.taken);
        xor(&mut body.0[1..], &key(form, link, &d, k, b).0[..]);
        let bit = ((body.0[0] ^ b) & 1) << (m % 8);
        let old = out.0[m / 8];
        out.0[m / 8] ^= spread(sent) & (1 << (m % 8)) & (old ^ bit);
        choose(spread(sent), &body.0[1..], &mut out.0[keys + 32 * m..keys + 32 * (m + 1)]);
        let shown = show(form, &list.chain.ch.0, &far_keys(form, &list.chain, &d, k, 1).0[..]);
        if w > 0 {
            let mut slot = slot_pad(form, &list.chain.ch.0, &shown.0, i, &pool.taken);
            xor(&mut slot.0, &part(pool, list, k, &pick).0);
            for t in 0..w {
                let here = (used.0[0] ^ t as u8).wrapping_sub(1) >> 7;
                choose(spread(here & b), &slot.0, &mut out.0[slots + PART * t..slots + PART * (t + 1)]);
            }
            used.0[0] = used.0[0].wrapping_add(b & sent);
        }
        let mut misses = far_keys(form, &list.chain, &d, k, 0);
        choose(!spread(b), &[0; 64], &mut misses.0[..]);
        list.chain.ch = next(form, &list.chain.ch.0, b, &misses.0[..]);
        let mut marks = Wiped::new([0; 2]);
        (marks.0[0], marks.0[1]) = (b, sent);
        list.chain.places.push(Place { k, pick, show: shown, marks });
    }
    if s % 8 != 0 {
        out.0[s / 8] &= (1 << (s % 8)) - 1;
    }
    list.done += n;
    out
}

impl Keeper {
    /// Flags: sends the bodies of the next n places, after the test of the coin in the first request. Each request
    /// names its first place. In the form with slots this is Answer, whose one request names all places.
    pub fn flags(&mut self, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(crate::wipe::STEP, {
            let mut list = self.take_list(&head(request)?)?;
            let (g, pool) = (&self.s.g, &self.pools[self.pool(&list.pool)?]);
            let link = match &pool.link {
                Some(x) => &x.0,
                None => return Err(Abort::Refused),
            };
            let (first, mut r) = (list.step == Step::Listed, Reader::new(Abort::Malformed));
            r.skip(request, 16)?;
            let (from, n) = (usize::from(r.byte(request)?), usize::from(r.byte(request)?));
            let coin = r.take(request, if first { 64 } else { 0 })?;
            r.done(request)?;
            let left = list.attempts.len() - list.done;
            if from != list.done || n < 1 || n > left || (list.slots > 0 && n != list.attempts.len()) {
                return Err(Abort::Refused);
            }
            let mut out = if first { open_chain(g, pool, link, &mut list, coin)? } else { Vec::new() };
            out.extend_from_slice(&bodies(g, pool, link, &mut list, n).0);
            list.step = Step::Tested;
            self.lists.push(list);
            Ok(out)
        })
    }
    /// Call: on the value show of place k of the list, frees the later places, forgets the list and sends the part of
    /// the response. In the form with slots it sends nothing.
    pub fn call(&mut self, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(crate::wipe::STEP, {
            let mut list = self.take_list(&head(request)?)?;
            let pool = &self.pools[self.pool(&list.pool)?];
            if request.len() != 49 {
                return Err(Abort::Malformed);
            }
            let (k, mut at) = (usize::from(request[16]), 0);
            while at < list.chain.places.len() && list.chain.places[at].k != k {
                at += 1;
            }
            if at == list.chain.places.len() {
                return Err(Abort::Refused);
            }
            let x = &list.chain.places[at];
            let mut differ = x.marks.0[1] ^ 1;
            for m in 0..32 {
                differ |= (x.show.0[m] ^ request[17 + m]) & spread(u8::from(kept(Rule::Showing)));
            }
            differ |= (x.marks.0[0] ^ 1) & u8::from(kept(Rule::Flag));
            if !ct::open(black_box(differ) == 0) {
                return Err(Abort::Nobody);
            }
            let out = if list.slots == 0 { part(pool, &list, k, &x.pick).0.to_vec() } else { Vec::new() };
            let mut later = list.attempts.split_off(k + usize::from(kept(Rule::Mark)));
            self.free.append(&mut later);
            Ok(out)
        })
    }
}

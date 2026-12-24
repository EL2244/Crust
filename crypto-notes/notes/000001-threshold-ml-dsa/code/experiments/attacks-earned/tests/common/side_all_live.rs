//! The all-live signer under attack: keys from the crate's dealer, small hosts around the crate's parties, and a
//! coordinator of the cheaters that forms each request from public values by specs/all-live.md.
use all_live::parts::{Pick, Table, offset, steer, table};
use all_live::{Abort, Committed, Flagged, Group, Pieces, Revealed, Row, Session, Signer};
use attacks_earned::source;
use mldsa::{Poly, PublicKey, Q, Set, SignedPoly, Xof, encode, ring};
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;

/// Bytes of a ciphertext, of a packed piece and of the head of a record.
pub const KEM: usize = 1568;
pub const PIECE: usize = 1408;
pub const HEAD: usize = 4451;

/// H of the specification.
pub fn h(label: &str, parts: &[&[u8]], len: usize) -> Vec<u8> {
    let mut x = Xof::labelled(format!("all-live/{label}").as_bytes());
    parts.iter().for_each(|p| x.absorb(p));
    let mut out = vec![0; len];
    x.finish().squeeze(&mut out);
    out
}

pub fn le(x: usize) -> [u8; 2] {
    (x as u16).to_le_bytes()
}

fn xor(a: &[u8], b: &[u8]) -> Vec<u8> {
    a.iter().zip(b).map(|(x, y)| x ^ y).collect()
}

fn take(b: &[u8], bits: u32, count: usize) -> Vec<Poly> {
    (0..count).map(|l| encode::unpack(b, 32 * bits as usize * l, bits)).collect()
}

/// The sum of vectors modulo q.
pub fn sum<'a>(all: impl IntoIterator<Item = &'a Vec<Poly>>) -> Vec<Poly> {
    let mut all = all.into_iter();
    let mut out = all.next().unwrap().clone();
    all.for_each(|v| out.iter_mut().zip(v).for_each(|(a, b)| ring::add_assign(a, b)));
    out
}

/// a - b modulo q.
pub fn less(a: &[Poly], b: &[Poly]) -> Vec<Poly> {
    a.iter().zip(b).map(|(x, y)| attacks_earned::algebra::minus(x, y)).collect()
}

/// c times each polynomial, modulo q.
pub fn times(c: &Poly, v: &[Poly]) -> Vec<Poly> {
    v.iter().map(|x| ring::multiply(c, x)).collect()
}

/// What a parcel hides: the packed piece, then the keys.
#[derive(Clone, PartialEq)]
pub struct Share(pub Vec<u8>);

impl Share {
    /// What the holder of this seed reads in a parcel.
    pub fn open(seed: &[u8; 64], parcel: &[u8]) -> Share {
        let shared = kem::decapsulate(kem::Set::MlKem1024, seed, &parcel[..KEM]).unwrap();
        let hidden = &parcel[KEM..parcel.len() - 64];
        Share(xor(hidden, &h("parcel-pad", &[&shared[..]], hidden.len())))
    }
    /// The 5 and 6 polynomials of the piece.
    pub fn piece(&self) -> Vec<SignedPoly> {
        let value = |p: usize| i32::from(self.0[p / 2] >> (4 * (p % 2)) & 15) - 7;
        (0..11).map(|l| std::array::from_fn(|i| value(256 * l + i))).collect()
    }
    pub fn one(&self) -> Vec<Poly> {
        self.piece()[..5].iter().map(ring::lifted).collect()
    }
    pub fn two(&self) -> Vec<Poly> {
        self.piece()[5..].iter().map(ring::lifted).collect()
    }
    /// The key at place j.
    pub fn key(&self, j: usize) -> &[u8] {
        &self.0[PIECE + 32 * (j - 1)..PIECE + 32 * j]
    }
    /// A parcel with no seal for place i under this head, by line 5 of Deal.
    pub fn wrap(&self, ek: &[u8], coins: &[u8; 32], i: usize, head: &[u8]) -> Vec<u8> {
        let (ct, shared) = kem::encapsulate(kem::Set::MlKem1024, ek, coins).unwrap();
        let hidden = xor(&self.0, &h("parcel-pad", &[&shared[..]], self.0.len()));
        let tag = h("parcel-tag", &[&shared[..], &le(i), head, &hidden], 32);
        [ct, hidden, tag].concat()
    }
    /// The parcel with a seal on this record, from the lasting key in the share.
    pub fn sealed(&self, parcel: &[u8], i: usize, record: &[u8]) -> Vec<u8> {
        [parcel, &h("record-tag", &[self.key(i), &le(i), &h("group", &[record], 64)], 32)].concat()
    }
}

/// The record with the digest of this parcel, which has no seal, at place i.
pub fn listing(record: &[u8], i: usize, parcel: &[u8]) -> Vec<u8> {
    let mut out = record.to_vec();
    out[HEAD + 32 * (i - 1)..HEAD + 32 * i].copy_from_slice(&h("parcel", &[parcel], 32));
    out
}

pub fn seeds(name: &str, n: usize) -> Vec<[u8; 64]> {
    (1..=n).map(|i| source(name, i, 0)).collect()
}

pub fn keys(seeds: &[[u8; 64]]) -> Vec<Vec<u8>> {
    seeds.iter().map(all_live::enrol).collect()
}

/// A key, with the seeds of its places.
#[derive(Clone)]
pub struct Dealt {
    pub seeds: Vec<[u8; 64]>,
    pub record: Vec<u8>,
    pub parcels: Vec<Vec<u8>>,
}

impl Dealt {
    pub fn on(row: &Row, seeds: Vec<[u8; 64]>, bytes: &[u8; 64]) -> Dealt {
        let (record, parcels) = all_live::deal(row, &keys(&seeds), bytes).unwrap();
        Dealt { seeds, record, parcels }
    }
    pub fn new(kind: Pieces, t: u16, n: u16, name: &str) -> Dealt {
        Dealt::on(&Row::find(kind, t, n).unwrap(), seeds(name, n.into()), &source(name, 0, 0))
    }
    pub fn load(&self, i: usize) -> Result<Signer, Abort> {
        Signer::load(&self.seeds[i - 1], i as u16, &self.record, &self.parcels[i - 1])
    }
    /// What place i holds. It serves cheaters for their own places, a stated leak, and the judge.
    pub fn share(&self, i: usize) -> Share {
        Share::open(&self.seeds[i - 1], &self.parcels[i - 1])
    }
    pub fn public_key(&self) -> &[u8] {
        &self.record[3..1955]
    }
    /// Hosts that keep the duties which the fields of Host name, with a standing approval of this message.
    pub fn hosts(&self, places: impl IntoIterator<Item = usize>, msg: &[u8]) -> Vec<Host> {
        let host = |i| {
            let host = Host::new(self.load(i).unwrap(), Book::new(Filing::Group));
            host.approve(msg);
            host
        };
        places.into_iter().map(host).collect()
    }
}

/// The name under which a host files an approval.
#[derive(Clone, Copy)]
pub enum Filing {
    Group,
    PublicKey,
}

/// The approvals of one machine, which may serve two keys.
pub struct Book(Filing, HashMap<Vec<u8>, Vec<u8>>);

impl Book {
    pub fn new(filing: Filing) -> Rc<RefCell<Book>> {
        Rc::new(RefCell::new(Book(filing, HashMap::new())))
    }
    fn name(&self, s: &Signer) -> Vec<u8> {
        match self.0 {
            Filing::Group => [&s.group().id()[..], &s.party().to_le_bytes()].concat(),
            Filing::PublicKey => s.group().public_key().to_vec(),
        }
    }
}

/// Where a host takes the 48 bytes of Commit.
#[derive(Clone, Copy, PartialEq)]
pub enum Bytes {
    Fresh,
    Repeated,
    /// A secret hash of the request, so that a retry gives the same reply.
    FromRequest,
}

/// A host around one party of the crate. The public fields hold the duties that plays drop, and new sets them as
/// section 7 does. It counts no sessions and serves each link.
pub struct Host {
    signer: Box<Signer>,
    book: Rc<RefCell<Book>>,
    pub bytes: Bytes,
    /// The number of the next draw from the source.
    pub draw: u64,
    /// With no approval it calls reveal on empty strings.
    pub passes_empty: bool,
    /// It finds a state whatever the link of its Commit.
    pub any_link: bool,
    /// It hands a Reveal request to its newest state, and does not look for its digest.
    pub newest: bool,
    /// The releases that a count on its disk still allows, if it counts.
    pub left: Option<Rc<Cell<usize>>>,
    committed: Vec<(u8, Vec<u8>, Committed)>,
    revealed: Vec<(u8, Revealed)>,
    flagged: Vec<(u8, Flagged)>,
}

impl Host {
    pub fn new(signer: Signer, book: Rc<RefCell<Book>>) -> Host {
        let (committed, revealed, flagged) = (vec![], vec![], vec![]);
        let (signer, bytes, draw) = (Box::new(signer), Bytes::Fresh, 1);
        Host {
            signer,
            book,
            bytes,
            draw,
            passes_empty: false,
            any_link: false,
            newest: false,
            left: None,
            committed,
            revealed,
            flagged,
        }
    }
    pub fn i(&self) -> usize {
        self.signer.party().into()
    }
    pub fn approve(&self, msg: &[u8]) {
        let name = self.book.borrow().name(&self.signer);
        self.book.borrow_mut().1.insert(name, msg.to_vec());
    }
    /// The bytes that a source gives which repeats.
    pub fn repeated(i: usize) -> [u8; 48] {
        source("commit", i, 0)
    }
    pub fn commit(&mut self, link: u8, request: &[u8]) -> Option<Vec<u8>> {
        self.draw += 1;
        let fresh = match self.bytes {
            Bytes::Fresh => source("commit", self.i(), self.draw),
            Bytes::Repeated => Host::repeated(self.i()),
            Bytes::FromRequest => h("host", &[&Host::repeated(self.i()), request], 48).try_into().unwrap(),
        };
        let (state, reply) = self.signer.commit(request, &fresh).ok()?;
        self.committed.push((link, reply[64..128].to_vec(), state));
        Some(reply)
    }
    pub fn reveal(&mut self, link: u8, request: &[u8]) -> Option<Vec<u8>> {
        let book = self.book.borrow();
        let msg = book.1.get(&book.name(&self.signer)).cloned().or(self.passes_empty.then(Vec::new))?;
        let own = request.get(64 * self.i() - 32..64 * self.i() + 32)?;
        let fits = |s: &(u8, Vec<u8>, _)| (self.any_link || s.0 == link) && (self.newest || s.1 == own);
        let at = self.committed.iter().rposition(fits)?;
        let (state, reply) = self.signer.reveal(self.committed.remove(at).2, request, b"", &msg).ok()?;
        self.revealed.push((link, state));
        Some(reply)
    }
    pub fn flag(&mut self, link: u8, request: &[u8]) -> Option<Vec<u8>> {
        let at = self.revealed.iter().position(|s| s.0 == link && request.starts_with(s.1.head()))?;
        let (state, reply) = self.signer.flag(self.revealed.remove(at).1, request).ok()?;
        self.flagged.push((link, state));
        Some(reply)
    }
    pub fn respond(&mut self, link: u8, request: &[u8]) -> Option<Vec<u8>> {
        let at = self.flagged.iter().position(|s| s.0 == link && request.starts_with(s.1.head()))?;
        let reply = self.signer.respond(self.flagged.remove(at).1, request).ok()?;
        if let Some(left) = &self.left {
            left.set(left.get().checked_sub((request.len() - 32) / 2)?);
        }
        Some(reply)
    }
    /// Drops open states, which is safe at any time.
    pub fn drop_states(&mut self) {
        (self.committed, self.revealed, self.flagged) = (vec![], vec![], vec![]);
    }
}

/// The link of the honest coordinator, and that of the cheaters' one.
pub const HONEST: u8 = 1;
pub const CHEAT: u8 = 2;

pub type Step = fn(&mut Host, u8, &[u8]) -> Option<Vec<u8>>;

/// The replies of all hosts on the honest link. Silence is an empty reply.
pub fn ask(hosts: &mut [Host], step: Step, request: &[u8]) -> Vec<Vec<u8>> {
    hosts.iter_mut().map(|p| step(p, HONEST, request).unwrap_or_default()).collect()
}

/// One session of the crate's coordinator with all N hosts.
pub fn session(g: &Group, hosts: &mut [Host], msg: &[u8], number: u64) -> Result<Option<Vec<u8>>, Abort> {
    let call = source("call", 0, number);
    let mut s = Session::committed(g, &call, &ask(hosts, Host::commit, &call))?;
    let request = s.reveal(g, b"", msg)?;
    let request = s.revealed(g, &ask(hosts, Host::reveal, &request))?;
    let Some(request) = s.flagged(g, &ask(hosts, Host::flag, &request))? else { return Ok(None) };
    s.responded(g, &ask(hosts, Host::respond, &request))
}

/// The signatures of 12 such sessions that the stock verifiers accept, and the first refusal.
pub fn signs(record: &[u8], hosts: &mut [Host], msg: &[u8]) -> (usize, Option<Abort>) {
    let g = Group::read(record).unwrap();
    let all: Vec<_> = (0..12).map(|k| session(&g, hosts, msg, k)).collect();
    let good = |s: &&Vec<u8>| harness::stock::verifies(g.public_key(), b"", msg, s);
    (all.iter().flatten().flatten().filter(good).count(), all.iter().find_map(|r| r.as_ref().err().copied()))
}

/// What anyone reads in a record.
pub struct Public {
    pub n: usize,
    pub bits: u32,
    pub attempts: usize,
    pub variance: f64,
    hidden: u64,
    pub gid: [u8; 64],
    pub key: Box<PublicKey>,
    pub t: Vec<Poly>,
    steer: Table,
}

impl Public {
    pub fn read(record: &[u8]) -> Public {
        let g = Group::read(record).unwrap();
        let key = Box::new(PublicKey::expand(Set::MlDsa65, g.public_key()).unwrap());
        let whole = |l: usize| {
            let high = encode::unpack(record, 35 + 320 * l, 10);
            let low = encode::unpack_centred(record, 1955 + 416 * l, 4096, 13);
            std::array::from_fn(|i| ring::add(high[i] << 13, low[i]))
        };
        let t: Vec<Poly> = (0..6).map(whole).collect();
        let low: Vec<SignedPoly> = t.iter().map(|p| mldsa::round::power2rounds(p).1).collect();
        let ([variance, _, _, bits, hidden], steer) = (g.row().numbers(), table(&key.a, &low));
        let (n, attempts) = (g.row().parties(), g.row().attempts());
        Public {
            n,
            bits: bits as u32,
            attempts,
            variance: variance as f64,
            hidden,
            gid: *g.id(),
            key,
            t,
            steer,
        }
    }
    /// A x modulo q.
    pub fn image(&self, x: &[Poly]) -> Vec<Poly> {
        let mut out = vec![[0; 256]; 6];
        self.key.a.times(x, &mut out);
        out
    }
    /// The variance of the place of a value inside its cell.
    pub fn cell(&self) -> f64 {
        (f64::from(Q) / f64::from(1 << self.bits)).powi(2) / 12.0
    }
    /// ssid, from the body of a Reveal request and a message.
    pub fn ssid(&self, body: &[u8], msg: &[u8]) -> Vec<u8> {
        h("session", &[&self.gid, &mldsa::hash::mu(&self.key.tr, b"", msg).unwrap(), body], 64)
    }
    /// Steer, on an opened sum.
    pub fn pick(&self, msg: &[u8], w: &[Poly]) -> Option<Pick> {
        steer(&self.steer, self.hidden, &mldsa::hash::mu(&self.key.tr, b"", msg).unwrap(), w)
    }
    fn pads(&self, j: usize, sd: &[u8]) -> Vec<Poly> {
        let pad = |k| h("commit-pad", &[&self.gid, &le(j), sd, &le(k)], 192 * self.bits as usize);
        (0..self.attempts).flat_map(|k| take(&pad(k), self.bits, 6)).collect()
    }
    /// Open of the specification, on the cells of count parties with the pads taken off.
    fn middle(&self, cells: &[Poly], count: usize) -> Vec<Poly> {
        let (mask, q) = ((1u64 << self.bits) - 1, u64::from(Q));
        let one = |x: u32| ((((2 * (u64::from(x) & mask) + count as u64) * q) >> (self.bits + 1)) % q) as u32;
        cells.iter().map(|p| p.map(one)).collect()
    }
    /// The mask of a pair for attempt k.
    pub fn mask(&self, key: &[u8], label: &[u8], k: usize) -> Vec<Poly> {
        let b = h("mask", &[key, label, &le(k)], 12_800);
        let value = |p: usize| {
            b[10 * p..10 * p + 10].iter().rev().fold(0, |r, &x| (256 * r + u64::from(x)) % u64::from(Q))
        };
        (0..5).map(|l| std::array::from_fn(|i| value(256 * l + i) as u32)).collect()
    }
}

fn wrapped(a: &[Poly], b: &[Poly], sign: u32) -> Vec<Poly> {
    a.iter()
        .zip(b)
        .map(|(x, y)| std::array::from_fn(|i| x[i].wrapping_add(sign.wrapping_mul(y[i]))))
        .collect()
}

/// A session that the cheaters' coordinator leads, up to the accept bits. It fills each place that has no host itself,
/// with a seed and cells of its choice, since nothing authenticates the values of other places.
pub struct Run {
    ssid: Vec<u8>,
    pub label: Vec<u8>,
    pub picks: Vec<Option<Pick>>,
    /// For each host, its opened cells, six polynomials an attempt, and its accept bits.
    pub cells: Vec<Vec<Poly>>,
    pub bits: Vec<Vec<bool>>,
}

impl Run {
    /// It asks for Commit under the request call, or takes replies that it has seen on another link. Its own seeds
    /// and cells follow from number, so each number gives other challenges.
    pub fn flagged(
        p: &Public,
        hosts: &mut [Host],
        msg: &[u8],
        call: [u8; 32],
        number: u64,
        seen: Option<&[Vec<u8>]>,
    ) -> Option<Run> {
        let values: Vec<Vec<u8>> = match seen {
            Some(values) => values.to_vec(),
            None => hosts.iter_mut().map(|x| x.commit(CHEAT, &call)).collect::<Option<_>>()?,
        };
        let at = |j: usize| hosts.iter().position(|x| x.i() == j);
        let places: Vec<Option<usize>> = (1..=p.n).map(at).collect();
        let mut sds: Vec<Vec<u8>> = (1..=p.n).map(|j| source::<48>("own", j, number).to_vec()).collect();
        let padded: Vec<Vec<Poly>> = values.iter().map(|v| take(&v[128..], p.bits, 6 * p.attempts)).collect();
        let (mut digests, mut total) = (vec![], vec![[0; 256]; 6 * p.attempts]);
        let mut open = total.clone();
        for j in 1..=p.n {
            match places[j - 1] {
                Some(m) => {
                    digests.extend(&values[m][64..128]);
                    total = wrapped(&total, &padded[m], 1);
                }
                None => {
                    digests.extend(h("commit", &[&p.gid, &le(j), &sds[j - 1]], 64));
                    let own = p.pads(j, &source::<48>("cells", j, number));
                    total = wrapped(&wrapped(&total, &p.pads(j, &sds[j - 1]), 1), &own, 1);
                    open = wrapped(&open, &own, 1);
                }
            }
        }
        let mut body = vec![0; 192 * p.bits as usize * p.attempts];
        for (l, x) in total.iter().enumerate() {
            encode::pack(&x.map(|v| v & ((1 << p.bits) - 1)), p.bits, &mut body, 32 * p.bits as usize * l);
        }
        let body = [digests, body].concat();
        let ssid = p.ssid(&body, msg);
        let request = [&ssid[..32], &body].concat();
        let opened: Vec<_> = hosts.iter_mut().map(|x| x.reveal(CHEAT, &request)).collect();
        let mut cells = vec![];
        for (m, x) in hosts.iter().enumerate() {
            sds[x.i() - 1] = opened[m].as_ref()?[64..].to_vec();
            let own = wrapped(&padded[m], &p.pads(x.i(), &sds[x.i() - 1]), u32::MAX);
            open = wrapped(&open, &own, 1);
            cells.push(p.middle(&own, 1));
        }
        let request = [&ssid[16..48], &sds.concat()].concat();
        let flags: Vec<Vec<u8>> = hosts.iter_mut().map(|x| x.flag(CHEAT, &request)).collect::<Option<_>>()?;
        let bits = flags
            .iter()
            .map(|b| (0..p.attempts).map(|k| b[64 + k / 8] >> (k % 8) & 1 == 1).collect())
            .collect();
        let picks: Vec<_> = p.middle(&open, p.n).chunks(6).map(|w| p.pick(msg, w)).collect();
        let hash = |x: &Option<Pick>| x.as_ref().map_or(vec![0; 49], |x| [&[1], &x.hash[..]].concat());
        let label = h("label", &[&ssid, &picks.iter().flat_map(hash).collect::<Vec<u8>>()], 64);
        Some(Run { ssid, label, picks, cells, bits })
    }
    /// The attempts that all hosts accept.
    pub fn accepted(&self) -> Vec<usize> {
        (0..self.picks.len()).filter(|&k| self.bits.iter().all(|b| b[k])).collect()
    }
    pub fn c(&self, k: usize) -> &Poly {
        &self.picks[k].as_ref().unwrap().c
    }
    /// For each listed attempt, the responses of all hosts.
    pub fn respond(&self, hosts: &mut [Host], list: &[usize]) -> Option<Vec<Vec<Vec<Poly>>>> {
        let request = [self.ssid[32..].to_vec(), list.iter().flat_map(|&k| le(k)).collect()].concat();
        let replies: Vec<Vec<u8>> =
            hosts.iter_mut().map(|x| x.respond(CHEAT, &request)).collect::<Option<_>>()?;
        Some(
            (0..list.len())
                .map(|m| replies.iter().map(|r| take(&r[64 + 3680 * m..], 23, 5)).collect())
                .collect(),
        )
    }
    /// The response of party i to attempt k, less the masks under the listed keys (j, k_ij).
    pub fn unmasked(
        &self,
        p: &Public,
        i: usize,
        k: usize,
        z: &[Poly],
        known: &[(usize, &[u8])],
    ) -> Vec<Poly> {
        let off = |z: Vec<Poly>, &(j, key): &(usize, &[u8])| {
            let mask = p.mask(key, &self.label, k);
            if j > i { less(&z, &mask) } else { sum([&z, &mask]) }
        };
        known.iter().fold(z.to_vec(), off)
    }
    /// Combine, on the responses of all N places to attempt k.
    pub fn combine(&self, p: &Public, k: usize, all: &[Vec<Poly>]) -> Option<Vec<u8>> {
        let (pick, mut sig) = (self.picks[k].as_ref()?, vec![0; Set::MlDsa65.sig_len()]);
        let z = sum(all.iter().chain([&offset(pick.offset)]));
        p.key.assemble_for(&pick.c, &pick.hash, &z, &pick.w1, &mut sig).then_some(sig)
    }
}

/// A released sum: the attempt, its challenge, the sum of the honest responses less the masks of the cheaters, and the
/// sum of the opened cells of the honest parties.
pub struct Release {
    pub k: usize,
    pub c: Poly,
    pub z: Vec<Poly>,
    pub w: Vec<Poly>,
}

/// Asks the hosts for the listed attempts, and takes off the masks that the cheaters (place, share) know.
pub fn released(
    p: &Public,
    run: &Run,
    hosts: &mut [Host],
    list: &[usize],
    cheats: &[(usize, Share)],
) -> Vec<Release> {
    let Some(all) = run.respond(hosts, list) else { return vec![] };
    let one = |(&k, zs): (&usize, Vec<Vec<Poly>>)| {
        let bare = |(x, z): (&Host, &Vec<Poly>)| {
            let known: Vec<_> = cheats.iter().map(|(j, s)| (*j, s.key(x.i()))).collect();
            run.unmasked(p, x.i(), k, z, &known)
        };
        let z: Vec<_> = hosts.iter().zip(&zs).map(bare).collect();
        let w: Vec<_> = run.cells.iter().map(|w| w[6 * k..6 * k + 6].to_vec()).collect();
        Release { k, c: *run.c(k), z: sum(&z), w: sum(&w) }
    };
    list.iter().zip(all).map(one).collect()
}

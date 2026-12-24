//! The five rounds of specs/glaze-keygen.md as a coordinator and corrupt parties see them. Honest parties run
//! glaze-keygen through its public calls. A run reads only the lasting seed, the count and the bytes, so a new run on
//! the old three and the recorded replies is a copy. What cheaters know follows here from their own lasting seeds and
//! from messages, by the formulas of the specification. A judge applies the same formulas to honest machines.
use crate::plain::{self, World};
use glaze::fips::Public;
use glaze::list::{self, List};
use glaze::params::Row;
use glaze::ring::Int;
use glaze::session::{Group, Key, Signer};
use glaze::steer::Pick;
use glaze_keygen::run::{KeyGen, Next};
use glaze_keygen::store::{self, Store};
use glaze_keygen::{Abort, Alone, Digest, lab};
use harness::seed::Seeds;
use kem::Set::MlKem1024;
use mldsa::Poly;
use mldsa::Set::MlDsa87;
use mldsa::keccak::{Stream, Xof};
use mldsa::ring;
use std::collections::BTreeMap;
use std::sync::Arc;

#[path = "../../../glaze/keygen/src/tables.rs"]
mod tables;

/// Bytes of a ciphertext.
pub const KEM: usize = 1568;
/// Bytes of a packed polynomial.
pub const PACKED: usize = 736;
/// Bytes of a record before u_0 and t.
pub const NAMES: usize = 288;
/// The bound of (G7) on the values of u_0.
pub const BOUND: i32 = 1 << 18;
/// Seeds by their holder sets.
pub type Held = BTreeMap<u32, [u8; 32]>;

/// Hk, as a stream.
pub fn hk(label: &str, parts: &[&[u8]]) -> Stream {
    let mut x = Xof::labelled(format!("glaze/key-{label}").as_bytes());
    parts.iter().for_each(|p| x.absorb(p));
    x.finish()
}

/// Hk, at a size.
pub fn digest<const N: usize>(label: &str, parts: &[&[u8]]) -> [u8; N] {
    let mut out = [0; N];
    hk(label, parts).squeeze(&mut out);
    out
}

/// A party in 2 bytes.
pub fn number(i: usize) -> [u8; 2] {
    (i as u16).to_le_bytes()
}

/// A set in 8 bytes.
pub fn named(set: u32) -> [u8; 8] {
    u64::from(set).to_le_bytes()
}

/// The set of these parties.
pub fn set_of(parties: &[usize]) -> u32 {
    parties.iter().map(|i| 1 << i).sum()
}

/// The members of a set.
pub fn members(set: u32) -> Vec<usize> {
    (0..32).filter(|i| set >> i & 1 == 1).collect()
}

/// The sets of one size among n parties, in order.
pub fn subsets(n: usize, size: usize) -> Vec<u32> {
    let mut all: Vec<u32> = (0..1u32 << n).filter(|s| s.count_ones() as usize == size).collect();
    all.sort_by_key(|s| std::cmp::Reverse(s.reverse_bits()));
    all
}

/// pack.
pub fn pack(x: &[Poly]) -> Vec<u8> {
    let mut out = vec![0; PACKED * x.len()];
    x.iter().enumerate().for_each(|(j, p)| mldsa::encode::pack(p, 23, &mut out, PACKED * j));
    out
}

/// Its inverse.
pub fn unpack(b: &[u8]) -> Vec<Poly> {
    (0..b.len() / PACKED).map(|j| mldsa::encode::unpack(b, PACKED * j, 23)).collect()
}

/// Residues modulo q.
pub fn residues(x: &[Int]) -> Vec<Poly> {
    x.iter().map(glaze::fips::reduce).collect()
}

/// Centred values.
pub fn centred(x: &[Poly]) -> Vec<Int> {
    x.iter().map(|p| p.map(|v| i64::from(ring::centre(v)))).collect()
}

/// a + w b modulo q.
pub fn plus(a: &[Poly], w: i64, b: &[Poly]) -> Vec<Poly> {
    let w = ring::reduce_signed(w);
    a.iter().zip(b).map(|(a, b)| std::array::from_fn(|c| ring::add(a[c], ring::mul(w, b[c])))).collect()
}

/// Adds w b to a.
pub fn add(a: &mut [Int], w: i64, b: &[Int]) {
    a.as_flattened_mut().iter_mut().zip(b.as_flattened()).for_each(|(a, b)| *a += w * b);
}

fn inverse(a: u32) -> u32 {
    let step = |(out, power): (u32, u32), bit: u32| {
        (if (mldsa::Q - 2) >> bit & 1 == 1 { ring::mul(out, power) } else { out }, ring::mul(power, power))
    };
    (0..23).fold((1, a), step).0
}

/// The value at x of the polynomial of least degree through these points.
pub fn through(points: &[(u32, Vec<Poly>)], x: u32) -> Vec<Poly> {
    let mut out = vec![[0; 256]; points[0].1.len()];
    for (u, y) in points {
        let factor =
            |w, (v, _): &(u32, _)| ring::mul(w, ring::mul(ring::sub(x, *v), inverse(ring::sub(*u, *v))));
        out = plus(&out, points.iter().filter(|p| p.0 != *u).fold(1, factor).into(), y);
    }
    out
}

/// The value at the point of party j of the polynomial of least degree that has this value at zero and vanishes at
/// the points of these parties.
pub fn vanishing(at_zero: &[Poly], zeros: &[usize], j: usize) -> Vec<Poly> {
    let mut points = vec![(0, at_zero.to_vec())];
    points.extend(zeros.iter().map(|&h| (h as u32 + 1, vec![[0; 256]; at_zero.len()])));
    through(&points, j as u32 + 1)
}

/// A party's number and lasting seed.
#[derive(Clone)]
pub struct Machine {
    /// The number.
    pub i: usize,
    /// The lasting seed.
    pub seed: [u8; 64],
}

/// The machines of a group.
pub fn machines(n: usize, seeds: Seeds) -> Vec<Machine> {
    (0..n).map(|i| Machine { i, seed: seeds.get("machine", i, 0) }).collect()
}

impl Machine {
    fn derived<const N: usize>(&self, label: &str) -> [u8; N] {
        let mut out = [0; N];
        Xof::labelled(label.as_bytes()).with(&self.seed).finish().squeeze(&mut out);
        out
    }

    /// Decaps.
    pub fn decaps(&self, ct: &[u8]) -> [u8; 32] {
        *kem::decapsulate(MlKem1024, &self.derived("glaze/enrol-kem"), ct).expect("a ciphertext")
    }

    /// A signature under the identity key.
    pub fn sign(&self, context: &[u8], text: &[u8]) -> Vec<u8> {
        let (mut pk, mut sk, mut sig) = (vec![0; 2592], vec![0; 4896], vec![0; 4627]);
        assert!(mldsa::keygen(MlDsa87, &self.derived("glaze/enrol-identity"), &mut pk, &mut sk));
        assert!(mldsa::sign(MlDsa87, &sk, context, text, &[0; 32], &mut sig));
        sig
    }

    /// Its line of a certificate.
    pub fn certify(&self, record: &[u8]) -> Vec<u8> {
        self.sign(b"glaze/certify", &[&store::kid(record)[..], &number(self.i)].concat())
    }
}

/// The count and the bytes of a run.
#[derive(Clone, Copy)]
pub struct Start(pub u32, pub [u8; 64]);

/// A message: the value for all, and the part for each party.
#[derive(Clone, Default, PartialEq)]
pub struct Message {
    /// The value for all.
    pub all: Vec<u8>,
    /// The parts, by party.
    pub to: Vec<Vec<u8>>,
}

/// The reply to party j.
pub fn reply(sent: &[Message], j: usize) -> Vec<u8> {
    let parts = sent.iter().filter_map(|m| m.to.get(j));
    sent.iter().map(|m| &m.all).chain(parts).flatten().copied().collect()
}

/// The values for all.
pub fn listed(sent: &[Message]) -> Vec<u8> {
    sent.iter().flat_map(|m| m.all.clone()).collect()
}

/// What a description makes public.
pub struct Plan {
    /// The description.
    pub description: Vec<u8>,
    /// Its name.
    pub did: Digest,
    /// The first row.
    pub row: Row,
    /// The listed sets.
    pub sets: Vec<u32>,
    /// Whether a small key is recentred by the module lab of glaze-keygen.
    pub lab: bool,
    /// Numerators of V_1 .. V_(m-1) and V_piece.
    pub levels: Vec<[u64; 2]>,
    /// Those of V_own.
    pub centre: Option<[u64; 2]>,
    /// The holder sets in order, with their dealers.
    pub holders: Vec<(u32, usize)>,
    shapes: Vec<gauss::Shape>,
}

/// The name, the salt and the seed of the matrix of a run.
#[derive(Clone, Copy)]
pub struct Names {
    /// sid.
    pub sid: Digest,
    /// The salt.
    pub salt: Digest,
    /// rho.
    pub rho: [u8; 32],
}

impl Names {
    /// As a record holds them.
    pub fn of(record: &[u8]) -> Names {
        let at = |a: usize| record[a..a + 64].try_into().expect("64 bytes");
        Names { sid: at(64), salt: at(192), rho: record[256..NAMES].try_into().expect("32 bytes") }
    }
}

impl Plan {
    /// The description of these machines at level 192.
    pub fn new(rows: &[u8], sets: &[u32], lab: bool, machines: &[Machine]) -> Plan {
        let row = list::row(rows[0]).expect("a row");
        let keys: Vec<_> = machines.iter().map(|m| store::enrol(&m.seed)).collect();
        let list = List::new(&row, rows, sets).expect("a list");
        let (description, m) =
            (store::describe(&list, 192, &keys).expect("a description"), row.n - row.t + 1);
        let over = |v: u64, parts: u64| {
            let den = 1_000_000_000 * u128::from(parts);
            row.widths.map(|w| ((2 * u128::from(v) * (w * w) as u128 * 65536 + den) / (2 * den)) as u64)
        };
        let levels = tables::variances(row.t, row.n).expect("a class").iter().map(|&v| over(v, 1)).collect();
        let centre =
            if lab { Some([1728 << 16, 73 << 16]) } else { row.recentred().then(|| over(100_000, m as u64)) };
        let holders =
            subsets(row.n, m).into_iter().enumerate().map(|(x, h)| (h, members(h)[x % m])).collect();
        let plan = Plan {
            description: Vec::new(),
            did: [0; 64],
            row,
            sets: sets.to_vec(),
            lab,
            levels,
            centre,
            holders,
            shapes: Vec::new(),
        };
        plan.on(description)
    }

    /// The same plan on these bytes as its description, with samplers for its variances.
    pub fn on(mut self, description: Vec<u8>) -> Plan {
        self.did = digest("description", &[&description]);
        if self.lab {
            self.did = Xof::labelled(b"glaze/lab-description").with(&self.did).digest64();
        }
        let (l, k) = (self.row.format.l(), self.row.format.k());
        let shape = |v: &[u64; 2]| gauss::Shape::new((v[0], 65536), (v[1], 65536), l, k);
        self.shapes = self.levels.iter().chain(&self.centre).map(shape).collect();
        self.description = description;
        self
    }

    /// N.
    pub fn n(&self) -> usize {
        self.row.n
    }

    /// m.
    pub fn m(&self) -> usize {
        self.levels.len()
    }

    /// l + k.
    pub fn polys(&self) -> usize {
        self.row.format.l() + self.row.format.k()
    }

    /// The polynomials of u_0 in an opening or a record.
    pub fn first(&self) -> usize {
        if self.centre.is_some() { self.polys() } else { 0 }
    }

    /// The weights of the estimates for sets of T.
    pub fn weights(&self) -> Vec<i32> {
        tables::weights(self.row.t, self.row.n, self.row.t).expect("weights")
    }

    /// The sets whose seeds i deals to j.
    pub fn dealt(&self, i: usize, j: usize) -> Vec<u32> {
        self.holders.iter().filter(|h| h.1 == i && h.0 >> j & 1 == 1).map(|h| h.0).collect()
    }

    fn message(&self, round: usize, i: usize, bytes: &[u8]) -> Message {
        if round > 3 {
            return Message { all: bytes.to_vec(), to: Vec::new() };
        }
        let (mut at, mut to) = (64, Vec::new());
        for j in 0..self.n() {
            let parcel = || KEM + 32 * self.dealt(i, j).len() + 32;
            let width = if j == i {
                0
            } else if round == 1 {
                parcel()
            } else {
                32
            };
            to.push(bytes[at..at + width].to_vec());
            at += width;
        }
        Message { all: bytes[..64].to_vec(), to }
    }

    /// Round 1 of the crate.
    pub fn start(&self, m: &Machine, s: &Start) -> Result<(Run, Message), Abort> {
        let start = if self.lab { lab::start } else { KeyGen::start };
        let (k, out) = start(&m.seed, m.i, &self.description, s.0, &s.1)?;
        Ok((Run { k: Box::new(k), i: m.i, round: 1 }, self.message(1, m.i, &out)))
    }

    /// The next round of the crate.
    pub fn step(&self, run: Run, reply: &[u8]) -> Result<Step, Abort> {
        let (i, round) = (run.i, run.round + 1);
        Ok(match run.k.reply(reply, &Alone)? {
            Next::Send(k, out) => Step::Sent(Run { k, i, round }, self.message(round, i, &out)),
            Next::Certify { record, stored, message } => {
                Step::Signed(Signed { record, string: stored.to_vec(), signature: message })
            }
        })
    }

    /// A copy of a run of this machine, as it stands after these replies to rounds 1 to 3.
    pub fn copy(&self, m: &Machine, s: &Start, replies: &[Vec<u8>]) -> Result<(Run, Message), Stop> {
        let mut now = self.start(m, s).map_err(|e| Stop(1, m.i, e))?;
        for (round, reply) in (2..).zip(replies) {
            let Step::Sent(run, sent) = self.step(now.0, reply).map_err(|e| Stop(round, m.i, e))? else {
                panic!()
            };
            now = (run, sent);
        }
        Ok(now)
    }

    /// Load.
    pub fn load(&self, record: &[u8], i: usize, string: &[u8], certificate: &[u8]) -> Result<Store, Abort> {
        let load = if self.lab { lab::load } else { store::load };
        load(&self.description, (&store::kid(record), i), string, certificate)
    }

    /// The string of party i on a record and a body, under its tag.
    pub fn string(&self, record: &[u8], i: usize, body: &[u8]) -> Vec<u8> {
        let tag: [u8; 32] = digest("store", &[&store::kid(record), &number(i), body]);
        [&number(i)[..], record, body, &tag].concat()
    }

    /// The public key of a record that passes (G8).
    pub fn verify(&self, record: &[u8], certificate: &[u8]) -> Option<Public> {
        if !self.lab {
            let made = store::verify(&self.description, &store::kid(record), record, certificate);
            return Some(made.ok()?.public());
        }
        // The module lab has no call for a verifier, and Load runs (G8) on any string under its tag.
        let seeds = if self.sets.is_empty() { self.dealt_to(0) + 1 } else { 0 };
        let entries = 2 * PACKED * self.polys() * self.sets.iter().filter(|s| *s & 1 == 1).count();
        let string = self.string(record, 0, &vec![0; 32 * (self.n() - 1 + seeds) + entries]);
        Some(self.load(record, 0, &string, certificate).ok()?.record().public())
    }

    fn dealt_to(&self, i: usize) -> usize {
        self.holders.iter().filter(|h| h.0 >> i & 1 == 1).count()
    }

    /// sid, the salt and rho, from the messages of rounds 1 and 2.
    pub fn names(&self, first: &[Message], second: &[Message]) -> Names {
        let sid = digest("view", &[&self.did, &listed(first)]);
        let both: [u8; 96] = digest("toss", &[&sid, &listed(second)]);
        Names { sid, rho: both[..32].try_into().expect("32"), salt: both[32..].try_into().expect("64") }
    }

    /// The image.
    pub fn image(&self, rho: &[u8; 32], x: &[Poly]) -> Vec<Poly> {
        let (l, mut out) = (self.row.format.l(), vec![[0; 256]; self.row.format.k()]);
        mldsa::sample::expand_a(self.row.format.set(), rho).times(&x[..l], &mut out);
        plus(&out, 1, &x[l..])
    }

    /// L_H(x_i).
    pub fn weight(&self, holders: u32, i: usize) -> i64 {
        let factor = |w, u: u32| ring::mul(w, ring::mul(ring::sub(u + 1, i as u32 + 1), inverse(u + 1)));
        (0..self.n() as u32).filter(|u| holders >> u & 1 == 0).fold(1, factor).into()
    }

    /// The point of party j in its opening.
    pub fn point(&self, j: usize, opening: &[u8]) -> (u32, Vec<Poly>) {
        (j as u32 + 1, unpack(&opening[PACKED * self.first()..]))
    }

    /// u_0 and t as steps 11 and (G7) form them from openings, with no test.
    pub fn key(&self, rho: &[u8; 32], openings: &[Message]) -> (Vec<Poly>, Vec<Poly>) {
        let part = |m: &Message| unpack(&m.all[..PACKED * self.first()]);
        let u0 = openings.iter().fold(vec![[0; 256]; self.first()], |sum, m| plus(&sum, 1, &part(m)));
        let points: Vec<_> = (0..self.row.t).map(|j| self.point(j, &openings[j].all)).collect();
        let at_zero = through(&points, 0);
        let t = if u0.is_empty() { at_zero } else { plus(&at_zero, -1, &self.image(rho, &u0)) };
        (u0, t)
    }

    /// u_0 and t of a record.
    pub fn opened(&self, record: &[u8]) -> (Vec<Poly>, Vec<Poly>) {
        let mut all = unpack(&record[NAMES..]);
        let t = all.split_off(self.first());
        (all, t)
    }

    fn sample(&self, level: usize, mut stream: Stream) -> Vec<Int> {
        let (l, k, shape) = (self.row.format.l(), self.row.format.k(), &self.shapes[level]);
        let (mut blocks, mut out) = (vec![[0; 136]; shape.blocks()], vec![[0; 256]; l + k]);
        blocks.iter_mut().for_each(|b| stream.squeeze(b));
        let (one, two) = out.split_at_mut(l);
        assert!(shape.sample(&blocks, one, two));
        out.iter().map(|p| p.map(i64::from)).collect()
    }

    /// Root(G), from seeds that include those of all holder sets around G.
    pub fn root(&self, sid: &Digest, group: u32, held: &Held) -> Digest {
        let seeds: Vec<u8> =
            self.holders.iter().filter(|h| h.0 & group == group).flat_map(|h| held[&h.0]).collect();
        digest("root", &[sid, &named(group), &seeds])
    }

    /// Piece(G) or Noise(G), by the size of G.
    pub fn draw(&self, names: &Names, group: u32, held: &Held) -> Vec<Int> {
        let size = group.count_ones() as usize;
        let root = match held.get(&group) {
            Some(seed) => digest("root", &[&names.sid, &named(group), seed]),
            None => self.root(&names.sid, group, held),
        };
        let label = if size == self.m() { "piece" } else { "noise" };
        self.sample(size - 1, hk(label, &[&names.salt, &named(group), &root]))
    }

    /// The sum of the pieces of these seeds, each under a weight.
    pub fn pieces(&self, names: &Names, held: &Held, weight: impl Fn(u32) -> i64 + Sync) -> Vec<Int> {
        let sets: Vec<u32> = held.keys().copied().filter(|&h| weight(h) != 0).collect();
        let part = |some: &[u32]| {
            let mut sum = vec![[0; 256]; self.polys()];
            some.iter().for_each(|&h| add(&mut sum, weight(h), &self.draw(names, h, held)));
            sum
        };
        let mut sum = vec![[0; 256]; self.polys()];
        side_by_side(sets.chunks(sets.len().div_ceil(8).max(1)).collect(), part)
            .iter()
            .for_each(|x| add(&mut sum, 1, x));
        sum
    }

    /// Draw(kind, x) of a run.
    pub fn coins<const N: usize>(&self, m: &Machine, s: &Start, kind: u8, x: usize) -> [u8; N] {
        let run: Digest = digest("run", &[&m.seed, &self.did, &number(m.i), &s.0.to_le_bytes(), &s.1]);
        digest("draw", &[&run, &[kind], &(x as u32).to_le_bytes()])
    }

    /// psi of a run.
    pub fn psi(&self, names: &Names, m: &Machine, s: &Start) -> Vec<Int> {
        let key: Digest = self.coins(m, s, 5, 0);
        self.sample(self.m(), hk("centre", &[&names.salt, &named(1 << m.i), &key]))
    }

    /// The seeds that a lasting seed opens in the recorded messages of round 1.
    pub fn received(&self, m: &Machine, first: &[Message]) -> Held {
        let mut out = Held::new();
        for j in (0..self.n()).filter(|&j| j != m.i) {
            let (ct, sealed) = first[j].to[m.i].split_at(KEM);
            let y = [&self.did[..], &number(j), &number(m.i), &first[j].all, ct, &m.decaps(ct)];
            let mut pad = hk("pad", &y);
            for (h, part) in self.dealt(j, m.i).into_iter().zip(sealed.chunks(32)) {
                out.insert(h, std::array::from_fn(|b| part[b] ^ pad.byte()));
            }
        }
        out
    }

    /// All seeds of the runs of these machines.
    pub fn held(&self, parties: &[(&Machine, Start)], first: &[Message]) -> Held {
        let mut out = Held::new();
        for (m, s) in parties {
            out.extend(self.received(m, first));
            let own = self.holders.iter().filter(|h| h.0 >> m.i & 1 == 1).enumerate();
            out.extend(own.filter(|(_, h)| h.1 == m.i).map(|(x, h)| (h.0, self.coins(m, s, 1, x))));
        }
        out
    }

    /// The seeds in a string for all sets.
    pub fn stored(&self, string: &[u8]) -> Held {
        let i = usize::from(string[0]);
        let from = 2 + NAMES + PACKED * (self.first() + self.row.format.k()) + 32 * (self.n() - 1);
        let own = self.holders.iter().filter(|h| h.0 >> i & 1 == 1);
        own.zip(string[from..].chunks(32)).map(|(h, s)| (h.0, s.try_into().expect("32 bytes"))).collect()
    }

    /// The parcel of a dealer to j with these seeds, under the ciphertext of its run.
    pub fn seal(&self, m: &Machine, s: &Start, cm: &[u8], j: usize, held: &Held) -> Vec<u8> {
        let keys = &self.description[self.description.len() - 4160 * (self.n() - j)..];
        let (ct, ss) =
            kem::encapsulate(MlKem1024, &keys[2592..4160], &self.coins(m, s, 2, j)).expect("a key");
        let y = [&self.did[..], &number(m.i), &number(j), cm, &ct, &ss[..]];
        let mut pad = hk("pad", &y);
        let sealed: Vec<u8> =
            self.dealt(m.i, j).iter().flat_map(|h| held[h]).map(|b| b ^ pad.byte()).collect();
        let tag: [u8; 32] = digest("tag", &[&y.concat(), &sealed]);
        [&ct[..], &sealed, &tag].concat()
    }

    /// same from a machine to j.
    pub fn same(&self, sid: &Digest, m: &Machine, j: usize, first: &[Message], held: &Held) -> Vec<u8> {
        let (ct, root) = (&first[j].to[m.i][..KEM], self.root(sid, set_of(&[m.i, j]), held));
        digest::<32>("same", &[sid, &number(m.i), &number(j), ct, &m.decaps(ct), &root]).to_vec()
    }

    /// agree from i to j.
    pub fn agree(&self, names: &Names, i: usize, j: usize, held: &Held) -> Vec<u8> {
        let (pair, mut sum) = (set_of(&[i, j]), vec![[0; 256]; self.polys()]);
        let groups = (2..=self.m()).flat_map(|size| subsets(self.n(), size)).filter(|g| g & pair == pair);
        groups.for_each(|g| add(&mut sum, 1, &self.draw(names, g, held)));
        let bytes: Vec<u8> = sum.as_flattened().iter().flat_map(|&x| (x as u32).to_le_bytes()).collect();
        let root = self.root(&names.sid, pair, held);
        digest::<32>("agree", &[&names.salt, &number(i), &number(j), &root, &bytes]).to_vec()
    }

    /// The mask that party i adds for its pair with j, with its sign.
    pub fn mask(&self, names: &Names, i: usize, j: usize, held: &Held) -> Vec<Poly> {
        let pair = set_of(&[i, j]);
        let mut stream = hk("mask", &[&names.salt, &named(pair), &self.root(&names.sid, pair, held)]);
        let mut next = || loop {
            let x = u32::from_le_bytes([stream.byte(), stream.byte(), stream.byte() & 0x7f, 0]);
            if x < mldsa::Q {
                return if j > i { x } else { ring::sub(0, x) };
            }
        };
        (0..self.polys()).map(|_| std::array::from_fn(|_| next())).collect()
    }

    /// com.
    pub fn com(&self, sid: &Digest, j: usize, opening: &[u8]) -> Vec<u8> {
        digest::<64>("commit", &[sid, &number(j), opening]).to_vec()
    }

    /// The string of a cheater under another record: new pair keys before the rest of its body.
    pub fn restring(&self, old: &[u8], record: &[u8], held: &Held) -> Vec<u8> {
        let (i, kid, sid) = (usize::from(old[0]), store::kid(record), Names::of(record).sid);
        let key = |j: usize| {
            let pair = set_of(&[i, j]);
            digest::<32>("pair", &[&kid, &named(pair), &self.root(&sid, pair, held)])
        };
        let mut body: Vec<u8> = (0..self.n()).filter(|&j| j != i).flat_map(key).collect();
        body.extend(&old[2 + record.len() + body.len()..old.len() - 32]);
        self.string(record, i, &body)
    }
}

/// Adds a vector to the polynomials of an opening from place at on.
pub fn shift(opening: &mut [u8], at: usize, by: &[Poly]) {
    let part = &mut opening[PACKED * at..PACKED * (at + by.len())];
    let moved = pack(&plus(&unpack(part), 1, by));
    part.copy_from_slice(&moved);
}

/// Work on each item, on a thread of its own.
pub fn side_by_side<T: Send, R: Send>(items: Vec<T>, work: impl Fn(T) -> R + Sync) -> Vec<R> {
    let work = &work;
    std::thread::scope(|scope| {
        let spawn = |x| std::thread::Builder::new().stack_size(1 << 23).spawn_scoped(scope, move || work(x));
        let jobs: Vec<_> = items.into_iter().map(|x| spawn(x).expect("a thread")).collect();
        jobs.into_iter().map(|job| job.join().expect("a job ends")).collect()
    })
}

/// Work on a thread of this name. Some variants let a thread's name stand for a fault or for another build.
pub fn as_thread<R: Send>(name: &str, work: impl FnOnce() -> R + Send) -> R {
    let thread = std::thread::Builder::new().name(name.into()).stack_size(1 << 23);
    std::thread::scope(|scope| {
        thread.spawn_scoped(scope, work).expect("a thread").join().expect("a job ends")
    })
}

/// A run of the crate.
pub struct Run {
    k: Box<KeyGen>,
    i: usize,
    round: usize,
}

/// What a run leaves in round 5.
#[derive(Clone)]
pub struct Signed {
    /// The record, which is public.
    pub record: Vec<u8>,
    /// The string of step 13.
    pub string: Vec<u8>,
    /// The signature.
    pub signature: Vec<u8>,
}

/// What a round gives.
pub enum Step {
    /// The run and its message.
    Sent(Run, Message),
    /// The end.
    Signed(Signed),
}

/// A refusal: the round, the party and the reason.
#[derive(Clone, Copy, Debug)]
pub struct Stop(pub usize, pub usize, pub Abort);

impl std::fmt::Display for Stop {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "party {} refuses in round {} ({:?})", self.1, self.0, self.2)
    }
}

/// The runs of all parties on one description, and the messages that they sent. Cheaters run the crate too, on replies
/// of their own, and a play changes their messages before honest parties see them.
pub struct Ring<'a> {
    /// The description.
    pub plan: &'a Plan,
    runs: Vec<Option<Run>>,
    /// The messages as the runs sent them, by round from 1.
    pub tape: Vec<Vec<Message>>,
    /// What the runs left in round 5.
    pub ends: Vec<Option<Signed>>,
    /// A party whose steps run on a thread of this name.
    pub apart: Option<(usize, &'static str)>,
}

impl<'a> Ring<'a> {
    /// Round 1 at all machines.
    pub fn start(plan: &'a Plan, machines: &[Machine], starts: &[Start]) -> Result<Ring<'a>, Stop> {
        let (mut runs, mut sent) = (Vec::new(), Vec::new());
        for (m, made) in
            machines.iter().zip(side_by_side(machines.iter().collect(), |m| plan.start(m, &starts[m.i])))
        {
            let (run, message) = made.map_err(|e| Stop(1, m.i, e))?;
            runs.push(Some(run));
            sent.push(message);
        }
        Ok(Ring { plan, runs, tape: vec![sent], ends: vec![None; machines.len()], apart: None })
    }

    /// The messages of a round.
    pub fn sent(&self, round: usize) -> &[Message] {
        &self.tape[round - 1]
    }

    /// These parties take the reply to a round that shown gives for each. It gives the first refusal.
    pub fn some(
        &mut self,
        round: usize,
        who: &[usize],
        shown: impl Fn(usize) -> Vec<Message> + Sync,
    ) -> Result<(), Stop> {
        if self.tape.len() == round {
            self.tape.push(vec![Message::default(); self.plan.n()]);
        }
        let runs: Vec<Run> = who.iter().map(|&i| self.runs[i].take().expect("a run that waits")).collect();
        assert!(runs.iter().all(|run| run.round == round));
        let (plan, apart) = (self.plan, self.apart);
        let step = |run: Run| {
            let (i, reply) = (run.i, reply(&shown(run.i), run.i));
            as_thread(apart.filter(|a| a.0 == i).map_or("run", |a| a.1), || plan.step(run, &reply))
        };
        let mut first = Ok(());
        for (&i, made) in who.iter().zip(side_by_side(runs, step)) {
            match made {
                Ok(Step::Sent(run, message)) => (self.runs[i], self.tape[round][i]) = (Some(run), message),
                Ok(Step::Signed(end)) => {
                    self.tape[round][i].all = end.signature.clone();
                    self.ends[i] = Some(end);
                }
                Err(e) => first = first.and(Err(Stop(round + 1, i, e))),
            }
        }
        first
    }

    /// These parties take the true reply to a round.
    pub fn truly(&mut self, round: usize, who: &[usize]) -> Result<(), Stop> {
        let sent = self.tape[round - 1].clone();
        self.some(round, who, |_| sent.clone())
    }

    /// All parties take true replies until they have sent the messages of this round.
    pub fn until(&mut self, round: usize) -> Result<&mut Ring<'a>, Stop> {
        let all: Vec<usize> = (0..self.plan.n()).collect();
        while self.tape.len() < round {
            self.truly(self.tape.len(), &all)?;
        }
        Ok(self)
    }

    /// sid, salt and rho.
    pub fn names(&self) -> Names {
        self.plan.names(self.sent(1), self.sent(2))
    }

    /// What party i left.
    pub fn end(&self, i: usize) -> &Signed {
        self.ends[i].as_ref().expect("a run that has signed")
    }

    /// The signatures on a record: those of the cheaters, and those that the other runs sent.
    pub fn certificate(&self, record: &[u8], cheaters: &[&Machine]) -> Vec<u8> {
        let line =
            |i| cheaters.iter().find(|m| m.i == i).map_or(self.sent(5)[i].all.clone(), |m| m.certify(record));
        (0..self.plan.n()).flat_map(line).collect()
    }
}

/// The group of a certified record at a plain row, with blocks of this many attempts.
pub fn group(plan: &Plan, record: &[u8], certificate: &[u8], row: u8, per_block: usize) -> Arc<Group> {
    let (public, centre) =
        (plan.verify(record, certificate).expect("a key"), centred(&plan.opened(record).0));
    let centre = plan.centre.map(|_| centre);
    // The crate builds no recentred group on a small row, so there u_0 is set afterwards.
    let given = centre.clone().filter(|_| !plan.lab);
    let made = glaze::dealer::group_listed(row, glaze_proof::Params::level192(), public, given, None);
    let mut group = Arc::into_inner(made.expect("a group")).expect("one holder");
    let parts = group.parts();
    (*parts.centre, *parts.per_block) = (centre, per_block);
    Arc::new(group)
}

/// Keys, for one row and set.
pub fn keys(store: &Store, row: u8, set: &[usize]) -> Result<Key, Abort> {
    Ok(store.keys(&[(row, set)], &Alone)?.take(0).expect("a key"))
}

/// An answered attempt: the pick and the responses.
pub struct Release {
    /// The pick.
    pub pick: Pick,
    /// The responses, by place.
    pub responses: Vec<Vec<u8>>,
}

impl Release {
    /// Whether the responses give a signature on the message that the stock verifiers accept.
    pub fn signs(&self, g: &Group, message: &[u8]) -> bool {
        let made = plain::combine(g, &self.pick, &self.responses);
        made.is_some_and(|sig| harness::stock::verifies(&g.public().pk, b"", message, &sig))
    }

    /// The sum of the responses times the scale of the shares, centred. Masks cancel in it.
    pub fn scaled(&self, scale: i64) -> Vec<Int> {
        let l = self.responses[0].len() / PACKED;
        centred(&self.responses.iter().fold(vec![[0; 256]; l], |sum, z| plus(&sum, scale, &unpack(z))))
    }
}

/// One pool on dealt coins, and the first attempt of each block that passes the joint test, with all proofs. With
/// window set, the coins are moved so that each attempt passes.
pub fn releases(
    g: &Arc<Group>,
    mut signers: Vec<Signer>,
    blocks: usize,
    window: bool,
    message: &[u8],
    seeds: Seeds,
) -> Result<Vec<Release>, glaze::session::Abort> {
    let set = signers[0].key().set.clone();
    let w = World { group: g.clone(), stores: Vec::new(), set, seeds };
    let (id, mut coins) = w.coins(0, blocks);
    if window {
        crate::honest::into_window(&mut coins);
    }
    signers.iter_mut().enumerate().for_each(|(place, s)| s.take_coins(coins.coins(id, &w.set, place)));
    w.pool(&mut signers, &id, blocks, |_| 0)?;
    let block = |b: usize| {
        let scored = w.scored(&mut signers, &id, b, message, |_| b as u64, |_| b as u64).expect("scores");
        let (_, pick, request) = w.first_call(&scored)?;
        Some(Release { pick, responses: plain::release(&mut signers, &request).expect("a release").1 })
    };
    Ok((0..blocks).filter_map(block).collect())
}

/// Whether these keys sign in three short blocks whose attempts all pass the joint test.
pub fn signs(g: &Arc<Group>, keys: Vec<Key>, seeds: Seeds) -> bool {
    let signers = keys.into_iter().map(|k| Signer::new(g.clone(), k)).collect();
    let made = releases(g, signers, 3, true, b"approved", seeds).expect("a pool");
    made.iter().any(|r| r.signs(g, b"approved"))
}

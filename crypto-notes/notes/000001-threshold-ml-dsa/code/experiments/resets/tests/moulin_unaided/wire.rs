//! What the coordinator and corrupt parties can compute of a session: the forms of its rounds, the digest, and the
//! tags and pads under the pair keys that they hold. All follows the specification, and replays test it.
use moulin_core::field::{Fp, Fq};
use moulin_core::hash::{Digest, Stream, draws_into, g, hash, hash_owned, prf, spans_most};
use moulin_core::pack::{Vector, len, write_values};
use moulin_core::shamir::{lagrange, numbers};
use std::ops::Range;

pub const N: usize = 16_384;
pub const PRIMES: [u64; 4] = [1_125_899_906_842_033, 17_179_869_041, 17_179_868_977, 70_368_744_176_561];
pub const Q2: u128 = PRIMES[0] as u128 * PRIMES[1] as u128 * PRIMES[2] as u128;
/// The low bits that the key step drops.
pub const CUT: u32 = 41;
const TAGS: usize = 64;

#[derive(Clone, Copy, PartialEq)]
pub enum Route {
    List,
    Echo,
    Sum,
    Hand,
    Products,
}

/// The pad on a field: none, that of the key step, or one on values mod P under this label.
#[derive(Clone, Copy, PartialEq)]
pub enum Pad {
    Clear,
    Key,
    On(&'static str),
}

/// A field of a round among three parties, with its places in a message and in both parts of a reply.
#[derive(Clone)]
pub struct Field {
    pub name: &'static str,
    pub route: Route,
    pub entry: Vec<Vector>,
    pub pad: Pad,
    pub sent: Range<usize>,
    pub common: Range<usize>,
    pub private: Range<usize>,
}

fn field(name: &'static str, route: Route, entry: Vec<Vector>, pad: Pad) -> Field {
    Field { name, route, entry, pad, sent: 0..0, common: 0..0, private: 0..0 }
}

fn bytes(name: &'static str, route: Route, count: usize) -> Field {
    field(name, route, vec![Vector::bytes(count)], Pad::Clear)
}

/// As many values mod P as these bytes hold.
pub fn values(bytes: usize) -> Vector {
    Vector::values(8 * bytes / 44)
}

fn padded(name: &'static str, label: &'static str, bytes: usize) -> Field {
    field(name, Route::Sum, vec![values(bytes)], Pad::On(label))
}

/// count values modulo each of some primes.
fn residues(name: &'static str, route: Route, primes: Range<usize>, count: usize) -> Field {
    let form = |p: u64| Vector { count, bits: p.ilog2() + 1, modulus: p };
    field(name, route, PRIMES[primes].iter().copied().map(form).collect(), Pad::Clear)
}

fn integers(name: &'static str, route: Route, count: usize, bits: u32, pad: Pad) -> Field {
    field(name, route, vec![Vector::integers(count, bits)], pad)
}

fn escrow(names: [&'static str; 4]) -> Vec<Field> {
    let (routes, counts) = ([Route::List, Route::Sum, Route::Sum, Route::Sum], [6_144, 2 * N, N, 42 * 128]);
    (0..4).map(|i| residues(names[i], routes[i], 1..3, counts[i])).collect()
}

fn claims(name: &'static str) -> Vec<Field> {
    let primes = |c| {
        if c / 4 == 1 {
            0..3
        } else if c / 4 == 2 {
            1..3
        } else {
            0..4
        }
    };
    (0..36).map(|c| residues(name, Route::Sum, primes(c), 128)).collect()
}

/// The engine's fields in a step of this name, which take this many bytes of a message.
fn engine(step: &str, lattice: bool, size: usize) -> Vec<Field> {
    let total = |fields: &[Field]| fields.iter().map(|f| len(&f.entry)).sum::<usize>();
    match (step, lattice) {
        ("upload", false) => vec![field("upload", Route::Sum, vec![values(size)], Pad::Clear)],
        ("products", false) => vec![field("products", Route::Products, vec![values(size)], Pad::Clear)],
        (_, false) => vec![],
        ("upload", _) => {
            let mut tail = escrow(["Ua", "Ub", "Ca", "Cb"]);
            let mut fields = vec![tail.remove(0)];
            tail.splice(0..0, ["Ka", "Kb"].map(|name| residues(name, Route::Sum, 0..3, N)));
            tail.push(residues("Cm", Route::Sum, 0..4, 42 * 128));
            let one = residues("ciphertext", Route::Sum, 1..4, N);
            fields.extend(vec![one.clone(); (size - total(&fields) - total(&tail)) / len(&one.entry)]);
            [fields, tail].concat()
        }
        ("key", _) => vec![integers("key step", Route::Sum, N, 118 - CUT, Pad::Key)],
        ("products", _) => {
            let tail = [67, 22, 23].map(|bits| integers("projection", Route::Sum, 256, bits, Pad::Clear));
            let form = Vector { count: 8 * (size - total(&tail)) / 46, bits: 46, modulus: 1 << 46 };
            [&[field("products", Route::Products, vec![form], Pad::Clear)][..], &tail].concat()
        }
        ("commit", _) => {
            let key = integers("first move of the key step", Route::Sum, N, 71, Pad::Clear);
            [claims("claim"), escrow(["first move"; 4]), vec![key], claims("first move of a claim")].concat()
        }
        _ => vec![
            integers("response", Route::List, 6_144, 14, Pad::Clear),
            integers("response", Route::Sum, N, 14, Pad::Clear),
        ],
    }
}

/// The fields of round r of a batch and its online phase, from the sizes of a message and of the parts of its reply.
pub fn batch(r: usize, lattice: bool, sizes: [usize; 3]) -> Vec<Field> {
    let size = sizes[0];
    let fields = match r {
        0 => vec![bytes("nonce", Route::List, 64)],
        1 => [vec![bytes("commitments", Route::List, 384)], engine("upload", lattice, size - 384)].concat(),
        2 => [vec![bytes("toss-1", Route::Echo, 64)], engine("key", lattice, 0)].concat(),
        3 => engine("products", lattice, size),
        4..12 => vec![padded("program", "u/prep", size)],
        12 => vec![bytes("toss-2", Route::Echo, 64)],
        13 => engine("commit", lattice, 0),
        14 => vec![bytes("toss-3", Route::Echo, 64)],
        15 => engine("respond", lattice, 0),
        16 => vec![bytes("final", Route::Echo, 0)],
        17 => vec![padded("loading", "u/load", size)],
        18 => vec![bytes("load-commit", Route::Echo, 81)],
        19 => vec![bytes("load-open", Route::Echo, 64)],
        READY => return vec![],
        _ => vec![padded(["w", "v", "masked check", "z"][r - READY - 1], "u/online", size)],
    };
    placed(fields, sizes)
}

/// The step at which a batch is ready. The request to sign stands in the place of a reply.
pub const READY: usize = 20;

impl Field {
    /// The vectors of the field in the common part.
    pub fn shown(&self) -> Vec<Vector> {
        let wider = |v: &Vector| Vector { bits: v.bits + if v.modulus == 0 { 2 } else { 0 }, ..*v };
        match self.route {
            Route::List | Route::Echo => self.entry.repeat(3),
            Route::Sum => self.entry.iter().map(wider).collect(),
            Route::Hand => vec![],
            Route::Products => vec![values(self.common.len())],
        }
    }

    /// The listed entry of a place in the common part.
    pub fn listed(&self, place: usize) -> Range<usize> {
        let size = len(&self.entry);
        self.common.start + size * place..self.common.start + size * (place + 1)
    }
}

/// Lays the fields out. Products take what the other fields leave of a reply.
fn placed(mut fields: Vec<Field>, [sent, common, private]: [usize; 3]) -> Vec<Field> {
    let own = |f: &Field| match f.route {
        Route::Echo => TAGS,
        Route::Hand => 2 * len(&f.entry),
        _ => 0,
    };
    let (shown, held): (usize, usize) =
        (fields.iter().map(|f| len(&f.shown())).sum(), fields.iter().map(own).sum());
    let mut at = [0; 3];
    for f in &mut fields {
        let products = f.route == Route::Products;
        let entry = len(&f.entry) * if f.route == Route::Hand { 2 } else { 1 };
        let sizes = if products { [common - shown, private - held] } else { [len(&f.shown()), own(f)] };
        (f.sent, f.common, f.private) =
            (at[0]..at[0] + entry, at[1]..at[1] + sizes[0], at[2]..at[2] + sizes[1]);
        at = [f.sent.end + if f.route == Route::Echo { TAGS } else { 0 }, f.common.end, f.private.end];
    }
    assert!(at[0] == sent && (common == 0 || at[1..] == [common, private]), "the forms fit the run");
    fields
}

pub fn read(forms: &[Vector], bytes: &[u8]) -> Vec<u128> {
    let (mut out, mut at) = (Vec::new(), 0);
    for v in forms {
        let part = &bytes[at..at + v.len()];
        if v.bits > 64 {
            out.extend(v.read_wide(part));
        } else {
            out.extend(v.read_words(part).into_iter().map(u128::from));
        }
        at += v.len();
    }
    out
}

pub fn write(forms: &[Vector], mut numbers: &[u128]) -> Vec<u8> {
    let mut out = Vec::new();
    for v in forms {
        let (part, rest) = numbers.split_at(v.count);
        if v.bits > 64 {
            v.write_wide(&mut out, part);
        } else {
            v.write_words(&mut out, &Vec::from_iter(part.iter().map(|&x| x as u64)));
        }
        numbers = rest;
    }
    out
}

/// N uniform residues of prime number k.
pub fn draw(stream: &mut Stream, k: usize) -> Vec<u64> {
    let (p, bits) = (PRIMES[k], PRIMES[k].ilog2() + 1);
    (0..N).map(|_| if bits > 40 { stream.draw::<7>(p, bits) } else { stream.draw::<5>(p, bits) }).collect()
}

/// a b mod p.
pub fn times(a: u64, b: u64, p: u64) -> u64 {
    (a as u128 * b as u128 % p as u128) as u64
}

/// 1/a mod p.
pub fn over(a: u64, p: u64) -> u64 {
    (0..64).rev().fold(1, |x, k| times(times(x, x, p), if (p - 2) >> k & 1 == 1 { a % p } else { 1 }, p))
}

/// The number below the product of the first primes that has these residues.
pub fn joined(residues: &[u64], inverses: &[u64]) -> u128 {
    let (mut x, mut base) = (residues[0] as u128, PRIMES[0] as u128);
    for k in 1..residues.len() {
        let p = PRIMES[k];
        x += base * times((residues[k] + p - (x % p as u128) as u64) % p, inverses[k], p) as u128;
        base *= p as u128;
    }
    x
}

/// For each prime, the inverse of the product of the primes before it.
pub fn inverses() -> [u64; 3] {
    [0, over(PRIMES[0], PRIMES[1]), over(times(PRIMES[0], PRIMES[1], PRIMES[2]), PRIMES[2])]
}

/// The view of the party at place me, with its pair keys by place. Its number is me + 1.
#[derive(Clone)]
pub struct View {
    pub me: usize,
    pub keys: Vec<Vec<u8>>,
    pub sid: Digest,
    pub digest: Digest,
}

fn number(place: usize) -> [u8; 2] {
    [place as u8 + 1, 0]
}

impl View {
    pub fn open(&mut self, task: &[u8], nonces: &[u8]) {
        let parts = spans_most(task, 8).unwrap().into_iter().map(|span| span.of(task));
        self.sid = hash_owned("u/sid", &Vec::from_iter(parts.chain(nonces.chunks(64)).map(<[u8]>::to_vec)));
        self.digest = self.sid;
    }

    pub fn take(&mut self, common: &[u8]) {
        self.digest = hash("u/view", &[&self.digest, common]);
    }

    /// The tag of another party to this one.
    pub fn tag(&self, from: usize, name: &str, entry: &[u8]) -> [u8; 32] {
        let parts: [&[u8]; 5] = [name.as_bytes(), &number(from), &number(self.me), &self.digest, entry];
        prf(&self.keys[from], "u/echo", &parts).bytes()
    }

    /// The commitment of a place to a value, or the value under a commitment, each after the fingerprint.
    pub fn commit(&self, place: usize, name: &str, opening: &[u8], value: &[u8]) -> Vec<u8> {
        let mut out = vec![0; 64 + value.len()];
        g("u/commit", &[&self.sid, &number(place), name.as_bytes(), opening]).fill(&mut out);
        out[64..].iter_mut().zip(value).for_each(|(x, y)| *x ^= y);
        out
    }

    /// The stream of the pad with another party under a label, for the message of round r.
    pub fn stream(&self, other: usize, label: &str, r: usize) -> Stream {
        let (low, high, d) = (number(self.me.min(other)), number(self.me.max(other)), &self.digest);
        let on = |parts: &[&[u8]]| prf(&self.keys[other], label, &[&[&low[..], &high], parts].concat());
        match label {
            "u/prep" => on(&[&(r as u16).to_le_bytes(), d]),
            "u/online" => on(&[&[(r - READY) as u8], d]),
            "u/load" | "u/share" => {
                let p = write_values(&lagrange(&numbers::<Fp>(&[1, 2, 3]), Fp::ZERO));
                let q = write_values(&lagrange(&numbers::<Fq>(&[1, 2, 3]), Fq::ZERO));
                on(&[d, &hash("u/lagrange", &[&p, &q])])
            }
            _ => on(&[d]),
        }
    }

    /// The values of round r less the pads that the party shares with these others.
    pub fn strip(&self, pad: Pad, r: usize, others: &[usize], x: &mut [u128]) {
        for &other in others {
            if let Pad::On(label) = pad {
                let mut y = Vec::from_iter(x.iter().map(|&x| Fp::reduce(x as u64)));
                draws_into(vec![self.stream(other, label, r)], x.len(), &mut y, &[0], &[other < self.me]);
                x.iter_mut().zip(y).for_each(|(x, y)| *x = y.value().into());
            } else if pad == Pad::Key {
                let (mut stream, inverses) = (self.stream(other, "u/prep", r), inverses());
                let rows = [0, 1, 2].map(|k| draw(&mut stream, k));
                for (i, x) in x.iter_mut().enumerate() {
                    let pad = joined(&[rows[0][i], rows[1][i], rows[2][i]], &inverses);
                    *x = (*x + if other < self.me { pad } else { Q2 - pad }) % Q2;
                }
            }
        }
    }
}

//! This file builds key generation a second time, from sections 3, 4, 12 and 14 of the specification and on the
//! crates mldsa and kem alone. It forms each request, reply, disk and stored key of the run in the test vectors, and
//! of requests that a run in calm does not send, and compares them with the bytes of this crate.
mod common;

use common::Ends;
use common::{first_coordinator, keygen_parties, restarting};
use harness::seed::Seeds;
use kem::Set::MlKem1024;
use mldsa::Set::MlDsa65;
use mldsa::ring::{add, mul, sub};
use mldsa::{Poly, Q, Stream, Xof};
use nunatak_stateless::keygen::Party;
use nunatak_stateless::keygen::coordinator::Status;
use std::array::from_fn;

type Bytes = Vec<u8>;
type Values = Vec<u32>;
/// An element of the extension of degree 16 lists its lowest coefficient first.
type Element = [u32; 16];
/// A party holds, for each verifier, a set of key tags or none from the lower giver and from the higher one.
type Sets = Vec<[Option<Bytes>; 2]>;

const RULES: usize = 1;
const PRODUCTS: usize = 5635;
const KEY: usize = 2816;
/// The coordinator lists these dealers in the run of the test vectors.
const DEALERS: [usize; 2] = [0, 1];
/// It shows the accepts and commits of these parties there.
const QUORUM: [usize; 3] = [0, 1, 2];

macro_rules! join {
    ($($x:expr),*) => { [$(&$x[..]),*].concat() };
}

fn n32(n: usize) -> [u8; 4] {
    (n as u32).to_le_bytes()
}

fn str4(x: &[u8]) -> Bytes {
    join![n32(x.len()), x]
}

fn str8(x: &[u8]) -> Bytes {
    join![(x.len() as u64).to_le_bytes(), x]
}

/// Joins one string for each number.
fn each(numbers: impl IntoIterator<Item = usize>, f: impl FnMut(usize) -> Bytes) -> Bytes {
    numbers.into_iter().flat_map(f).collect()
}

/// Writes the count in one byte, then one string for each number.
fn counted(numbers: &[usize], f: impl FnMut(usize) -> Bytes) -> Bytes {
    join![[numbers.len() as u8], each(numbers.iter().copied(), f)]
}

/// Forms one value for each party.
fn four<T>(f: impl FnMut(usize) -> T) -> Vec<T> {
    (0..4).map(f).collect()
}

/// Lists the other parties in increasing order.
fn others(skip: &[usize]) -> Vec<usize> {
    (0..4).filter(|x| !skip.contains(x)).collect()
}

fn three(v: &[u32]) -> Bytes {
    v.iter().flat_map(|x| x.to_le_bytes()[..3].to_vec()).collect()
}

/// Writes the field "values" of Table 15.
fn values(v: &[u32]) -> Bytes {
    join![n32(v.len()), three(v)]
}

/// Writes a vector as the oracle calls of Table 14 read it.
fn wide(v: &[u32]) -> Bytes {
    join![n32(v.len()), each(0..v.len(), |i| v[i].to_le_bytes().to_vec())]
}

/// Writes the field "signatures" of Table 15 for the listed signers.
fn signatures(all: &[Bytes], signers: &[usize]) -> Bytes {
    counted(signers, |i| join![[i as u8], all[i]])
}

fn first(mut stream: Stream, n: usize) -> Bytes {
    let mut out = vec![0; n];
    stream.squeeze(&mut out);
    out
}

fn framed(mut x: Xof, purpose: &str, input: &[u8]) -> Xof {
    x.absorb(&n32(RULES));
    x.absorb_string(purpose.as_bytes());
    x.absorb_string(input);
    x
}

fn prf(key: &[u8], purpose: &str, input: &[u8]) -> Stream {
    framed(Xof::kmac256(key, b"nunatak-stateless/prf"), purpose, input).finish_kmac_xof()
}

fn derive(key: &[u8], purpose: &str, input: &[u8]) -> Bytes {
    first(prf(key, purpose, input), 32)
}

fn hash(purpose: &str, input: &[u8]) -> Bytes {
    first(framed(Xof::cshake256(b"", b"nunatak-stateless/view"), purpose, input).finish(), 64)
}

fn mac(key: &[u8], purpose: &str, input: &[u8]) -> Bytes {
    first(framed(Xof::kmac256(key, b"nunatak-stateless/mac"), purpose, input).finish_kmac_xof(), 32)
}

/// Appends the digest of the bytes.
fn sealed(purpose: &str, bytes: Bytes) -> Bytes {
    join![bytes, hash(purpose, &bytes)]
}

fn masked(body: &[u8], mut pad: Stream) -> Bytes {
    body.iter().map(|b| b ^ pad.byte()).collect()
}

fn below_q(stream: &mut Stream, n: usize) -> Values {
    let mut out = Vec::new();
    while out.len() < n {
        let x = u32::from_le_bytes([stream.byte(), stream.byte(), stream.byte() & 127, 0]);
        if x < Q {
            out.push(x);
        }
    }
    out
}

fn coin(h: &[u8]) -> Element {
    let v = below_q(&mut Xof::cshake256(b"", b"nunatak-stateless/coin").with(h).finish(), 16);
    from_fn(|i| v[i])
}

fn shake(x: &[u8], n: usize) -> Bytes {
    first(Xof::shake256().with(x).finish(), n)
}

/// Forms the seed of section 12 for one kind and party.
fn seed(kind: &str, i: usize) -> [u8; 32] {
    let label = format!("nunatak-stateless/vectors/{kind}/{i}");
    Xof::shake256().with(b"harness/seed").with(&[0; 8]).with(label.as_bytes()).digest32()
}

fn identity(seed: &[u8; 32]) -> (Bytes, Bytes) {
    let (mut key, mut secret) = (vec![0; 1952], vec![0; 4032]);
    assert!(mldsa::keygen(MlDsa65, seed, &mut key, &mut secret));
    (key, seed.to_vec())
}

fn power(x: u32, e: u32) -> u32 {
    (0..32).rev().fold(1, |y, bit| if e >> bit & 1 == 1 { mul(mul(y, y), x) } else { mul(y, y) })
}

fn inverse(x: u32) -> u32 {
    power(x, Q - 2)
}

fn point(i: usize) -> u32 {
    i as u32 + 1
}

fn phi(l: usize, j: usize) -> u32 {
    mul(sub(point(l), point(j)), inverse(point(l)))
}

/// Gives the Lagrange weight at 0 of party h among these parties.
fn weight(h: usize, among: &[usize]) -> u32 {
    let rest = among.iter().filter(|&&m| m != h);
    rest.fold(1, |w, &m| mul(w, mul(point(m), inverse(sub(point(m), point(h))))))
}

fn sum(a: &[u32], b: &[u32]) -> Values {
    (0..a.len()).map(|s| add(a[s], b[s])).collect()
}

fn scaled(a: &[u32], by: u32) -> Values {
    a.iter().map(|&x| mul(x, by)).collect()
}

/// Gives the value at 0 of the line through the vectors of parties 0 and 1.
fn opened(v: &[Values]) -> Values {
    sum(&scaled(&v[0], weight(0, &[0, 1])), &scaled(&v[1], weight(1, &[0, 1])))
}

fn plus(a: Element, b: Element) -> Element {
    from_fn(|i| add(a[i], b[i]))
}

fn minus(a: Element, b: Element) -> Element {
    from_fn(|i| sub(a[i], b[i]))
}

fn by(a: Element, x: u32) -> Element {
    a.map(|y| mul(x, y))
}

fn constant(x: u32) -> Element {
    from_fn(|i| if i == 0 { x } else { 0 })
}

fn times(a: Element, b: Element) -> Element {
    let mut w = [0u64; 32];
    for i in 0..16 {
        for j in 0..16 {
            w[i + j] += a[i] as u64 * b[j] as u64;
        }
    }
    from_fn(|i| ((w[i] + 10 * w[i + 16]) % Q as u64) as u32)
}

/// Gives the value at r of the line with a at 0 and b at 1.
fn along(a: Element, b: Element, r: Element) -> Element {
    plus(a, times(r, minus(b, a)))
}

fn quad(g0: Element, g1: Element, g2: Element, r: Element) -> Element {
    let bend = by(plus(minus(g2, by(g1, 2)), g0), inverse(2));
    plus(along(g0, g1, r), times(times(r, minus(r, constant(1))), bend))
}

/// A party holds these shares of the claims of one prover (Algorithm 26).
struct Claims {
    x: Vec<Element>,
    y: Vec<Element>,
    lin: Element,
    m: Vec<Element>,
}

/// A proof is kept with the challenges of its chain.
struct Proof {
    nu: Element,
    p: Vec<Element>,
    r: Vec<Element>,
}

impl Claims {
    fn fold(&mut self, r: Element) {
        for v in [&mut self.x, &mut self.y] {
            let n = v.len() / 2;
            *v = (0..n).map(|i| along(v[i], v[i + n], r)).collect();
        }
    }

    fn prove(mut self, ctx: &[u8], h: usize) -> Proof {
        let total = |n: usize, f: &dyn Fn(usize) -> Element| (0..n).map(f).fold([0; 16], plus);
        let beyond = |low: Element, high: Element| minus(by(high, 2), low);
        let c = self.m.len() / 2 - 2;
        let nu = plus(self.lin, total(self.x.len(), &|i| times(self.x[i], self.y[i])));
        let mut link = hash("proof-start", &join![ctx, n32(h), three(&nu)]);
        let (mut p, mut r) = (Vec::new(), Vec::new());
        for k in 0..=c {
            let (x, y, n) = (&self.x, &self.y, self.x.len() / 2);
            let (at_0, at_2) = if k < c {
                let high = |i: usize| times(beyond(x[i], x[i + n]), beyond(y[i], y[i + n]));
                (total(n, &|i| times(x[i], y[i])), total(n, &high))
            } else {
                let (a, b) = (self.m[2 * c + 2], self.m[2 * c + 3]);
                (times(a, b), times(beyond(a, x[0]), beyond(b, y[0])))
            };
            p.extend([minus(at_0, self.m[2 * k]), minus(at_2, self.m[2 * k + 1])]);
            link = hash("proof-level", &join![link, three(&p[2 * k]), three(&p[2 * k + 1])]);
            r.push(coin(&link));
            if k < c {
                self.fold(r[k]);
            }
        }
        Proof { nu, p, r }
    }

    fn ends(mut self, proof: &Proof) -> Values {
        let c = self.m.len() / 2 - 2;
        let g: Vec<Element> = (0..2 * c + 2).map(|k| plus(self.m[k], proof.p[k])).collect();
        let mut s = minus(proof.nu, self.lin);
        for k in 0..c {
            s = quad(g[2 * k], minus(s, g[2 * k]), g[2 * k + 1], proof.r[k]);
            self.fold(proof.r[k]);
        }
        let r = proof.r[c];
        let (a, b) = (self.m[2 * c + 2], self.m[2 * c + 3]);
        [along(a, self.x[0], r), along(b, self.y[0], r), quad(g[2 * c], s, g[2 * c + 1], r)].concat()
    }
}

/// A window names its round, its first product, the product after its last one, and its parties.
type Window = (usize, usize, usize, [usize; 3]);

/// Cuts the windows of one round as the coordinator does in the run of the test vectors.
fn cut(round: usize) -> Vec<Window> {
    four(|w| (round, PRODUCTS * w / 4, PRODUCTS * (w + 1) / 4, [w, (w + 1) % 4, (w + 2) % 4]))
}

fn windows(list: &[Window]) -> Bytes {
    let one = |w: &Window| join![[w.0 as u8], n32(w.1), n32(w.2), w.3.map(|p| p as u8)];
    join![n32(list.len()), each(0..list.len(), |k| one(&list[k]))]
}

/// A round of products has the shares x, y, the mask and the zero, each for all four parties.
struct Round([Vec<Values>; 4]);

impl Round {
    fn point(&self, h: usize, s: usize) -> u32 {
        let [x, y, m, z] = &self.0;
        add(sub(mul(x[h][s], y[h][s]), m[h][s]), mul(point(h), z[h][s]))
    }

    fn points(&self, h: usize, list: &[Window]) -> Bytes {
        let own: Vec<usize> = (0..list.len()).filter(|&k| list[k].3.contains(&h)).collect();
        counted(&own, |k| values(&(list[k].1..list[k].2).map(|s| self.point(h, s)).collect::<Values>()))
    }

    fn replies(&self, list: &[Window]) -> Values {
        let mut out = Vec::new();
        for &(_, lo, hi, parties) in list {
            let l = parties.map(|h| weight(h, &parties));
            out.extend((lo..hi).map(|s| (0..3).fold(0, |o, k| add(o, mul(l[k], self.point(parties[k], s))))));
        }
        out
    }
}

/// A check has proofs and ends, with MACs that are indexed by sender and then by receiver.
struct Check {
    ctx: Bytes,
    provers: Vec<usize>,
    proofs: Vec<Bytes>,
    proof_macs: Vec<Vec<Bytes>>,
    ends: Vec<Values>,
    ends_macs: Vec<Vec<Bytes>>,
}

impl Check {
    /// Writes the request Ends for party j.
    fn shown(&self, j: usize) -> Bytes {
        join![[6], counted(&self.provers, |h| join![[h as u8], self.proofs[h], self.proof_macs[h][j], [0]])]
    }

    /// Writes the ends of the other parties for the request Cubes to party j.
    fn ends_for(&self, j: usize) -> Bytes {
        counted(&others(&[j]), |i| join![[i as u8], values(&self.ends[i]), self.ends_macs[i][j]])
    }

    fn proof_reply(&self, j: usize) -> Bytes {
        join![[7], self.proofs[j], self.proof_macs[j].concat()]
    }

    fn ends_reply(&self, j: usize) -> Bytes {
        join![[10], values(&self.ends[j]), self.ends_macs[j].concat()]
    }
}

/// Forms the shares of the four parties of n values of Rand under a label.
fn rand(seeds: &[Bytes], name: &str, view: &[u8], number: usize, n: usize) -> Vec<Values> {
    let streams = four(|l| stream(&seeds[l], name, view, number, n));
    four(|j| others(&[j]).iter().fold(vec![0; n], |v, &l| sum(&v, &scaled(&streams[l], phi(l, j)))))
}

fn stream(seed: &[u8], name: &str, view: &[u8], number: usize, n: usize) -> Values {
    below_q(&mut prf(seed, "rand", &join![str8(name.as_bytes()), view, n32(number)]), n)
}

/// Forms round 0 on the first view.
fn squares(seeds: &[Bytes], u0: &[u8]) -> Round {
    Round(["trit", "trit", "square-mask", "square-zero"].map(|name| rand(seeds, name, u0, 0, PRODUCTS)))
}

/// The digest of the purpose is kept with the identity secrets of the parties and, at place 4, of the coordinator.
struct Purpose {
    pi: Bytes,
    secrets: Vec<Bytes>,
}

impl Purpose {
    fn sign(&self, i: usize, kind: &str, body: &[u8]) -> Bytes {
        let covered = hash("signed", &join![self.pi, n32(i), str8(kind.as_bytes()), str8(body)]);
        let mut out = vec![0; 3309];
        let context = b"nunatak-stateless/keygen";
        let (mut key, mut secret) = (vec![0; 1952], vec![0; 4032]);
        assert!(mldsa::keygen(MlDsa65, self.secrets[i][..].try_into().unwrap(), &mut key, &mut secret));
        assert!(mldsa::sign(MlDsa65, &secret, context, &covered, &[0; 32], &mut out));
        out
    }

    fn reply(&self, i: usize, request: &[u8], body: &[u8]) -> Bytes {
        join![hash("keygen-answers", &join![self.pi, n32(i), str8(request)]), body]
    }
}

/// These values follow from the purpose seed of party i under the draw number d.
struct Draw<'a> {
    purpose: &'a Purpose,
    i: usize,
    d: usize,
    sigma: Bytes,
    kappa: Bytes,
}

impl<'a> Draw<'a> {
    fn new(purpose: &'a Purpose, i: usize, d: usize, fresh: &[u8]) -> Self {
        let sigma = hash("purpose-seed", &join![str8(&purpose.secrets[i]), purpose.pi, n32(d), fresh]);
        let kappa = hash("own", &sigma)[..32].to_vec();
        Draw { purpose, i, d, sigma, kappa }
    }

    fn kem_seed(&self, peer: usize) -> Bytes {
        first(prf(&self.kappa, "kem", &join![n32(peer), n32(self.d)]), 64)
    }

    fn ek(&self, peer: usize) -> Bytes {
        kem::public_key(MlKem1024, &self.kem_seed(peer).try_into().unwrap())
    }

    fn contribution(&self, l: usize) -> Bytes {
        derive(&self.kappa, "contribution", &n32(l))
    }

    fn part(&self, j: usize) -> Bytes {
        derive(&self.kappa, "part", &n32(j))
    }

    fn hello(&self) -> Bytes {
        let body = join![[self.d as u8], each(others(&[self.i]), |peer| self.ek(peer))];
        join![[self.i as u8], body, self.purpose.sign(self.i, "hello", &body)]
    }

    fn table(&self) -> Bytes {
        let entry = |l| join![self.purpose.pi, n32(self.i), n32(l), self.contribution(l)];
        each(others(&[self.i]), |l| hash("table-entry", &entry(l)))
    }

    fn tau(&self) -> Bytes {
        hash("table", &join![self.purpose.pi, n32(self.i), self.table()])
    }

    /// Forms an item for a peer and its hash. The pad reads the kind and the digest of the table or of the list.
    fn item(&self, to: &Draw, kind: &str, digest: &[u8], body: &[u8]) -> (Bytes, Bytes) {
        let ek = to.ek(self.i);
        let hk = hash("kem-key", &ek);
        let label = join![self.purpose.pi, n32(self.i), n32(to.i), hk];
        let coins = derive(&self.kappa, "coins", &label).try_into().unwrap();
        let (ct, shared) = kem::encapsulate(MlKem1024, &ek, &coins).unwrap();
        let body = masked(body, prf(&shared[..], kind, &join![label, digest]));
        (join![[to.i as u8], hk, ct, str4(&body)], hash("item", &join![n32(to.i), hk, ct, str8(&body)]))
    }

    fn deal_body(&self, j: usize) -> Bytes {
        join![each(others(&[self.i, j]), |l| self.contribution(l)), self.part(j)]
    }

    /// Forms the header and the items of a deal of these bodies to these peers.
    fn deal(&self, to: &[(&Draw, Bytes)]) -> (Bytes, Vec<Bytes>) {
        let items: Vec<_> = to.iter().map(|(j, body)| self.item(j, "deal", &self.tau(), body)).collect();
        let hashes = each(0..items.len(), |k| items[k].1.clone());
        let signature = self.purpose.sign(self.i, "deal", &join![n32(self.d), self.tau(), hashes]);
        let header =
            join![[self.i as u8, self.d as u8], self.table(), [items.len() as u8], hashes, signature];
        (header, items.into_iter().map(|item| item.0).collect())
    }

    /// Forms a forward of this body, with its item and its signature.
    fn forward(&self, to: &Draw, lambda: &[u8], body: &[u8]) -> [Bytes; 3] {
        let (item, named) = self.item(to, "forward", lambda, body);
        let signature = self.purpose.sign(self.i, "forward", &join![lambda, named]);
        [join![[self.i as u8], lambda, item, signature], item, signature]
    }

    fn head(&self, loss: u8) -> Bytes {
        sealed(
            "disk-head",
            join![n32(RULES), self.purpose.pi, [self.i as u8, self.d as u8, loss], self.sigma],
        )
    }
}

/// Forms the key tags of section 4.1 on piece w under the seed of the prover.
fn key_tags(seed: &[u8], kd: &[u8], w: usize, piece: &[u32]) -> Bytes {
    let mut stream = prf(seed, "tag-key", &join![kd, n32(w)]);
    let (chi, masks) = (below_q(&mut stream, 9 * KEY), below_q(&mut stream, 9 * KEY));
    let mut tags = Vec::new();
    for p in 0..11 {
        let s = scaled(&piece[256 * p..256 * p + 256], if p < 5 { 8 } else { Q - 16 });
        let turned = join![scaled(&s, Q - 1), s];
        for k in 0..256 {
            for row in 0..9 {
                let block = &chi[KEY * row + 256 * p..];
                let dot: u64 = (0..256).map(|c| block[c] as u64 * turned[256 + c - k] as u64).sum();
                tags.push(add((dot % Q as u64) as u32, masks[9 * (256 * p + k) + row]));
            }
        }
    }
    three(&tags)
}

/// Fails unless the bytes formed from the text are those of the crate.
#[track_caller]
fn same(name: &str, text: &[u8], code: &[u8]) {
    let at = text.iter().zip(code).take_while(|(a, b)| a == b).count();
    assert!(text == code, "{name}: {} and {} bytes differ from byte {at} on", text.len(), code.len());
}

#[test]
fn the_text_gives_the_bytes_of_key_generation() {
    // Section 12 gives the keys and the task.
    let coordinators = four(|k| identity(&[200 + k as u8; 32]));
    let names = four(|k| shake(&coordinators[k].0, 64));
    let (ids, mut secrets): (Vec<_>, Vec<_>) = (0..4).map(|i| identity(&seed("identity", i))).unzip();
    secrets.push(coordinators[0].1.clone());
    let task = str8(b"a key for the stateless signer");
    let pi = hash("purpose", &join![task, n32(4), n32(1), each(0..4, |i| str8(&ids[i]))]);
    let purpose = Purpose { pi: pi.clone(), secrets };
    let all = [0, 1, 2, 3];

    // Part A gives the list, the seeds of the sets and the pair keys.
    let draws = four(|i| Draw::new(&purpose, i, 0, &seed("purpose", i)));
    let hellos = four(|i| draws[i].hello());
    let b = four(|i| four(|l| draws[i].contribution(l)));
    let parts = four(|i| four(|j| draws[i].part(j)));
    let bodies =
        |i: usize| others(&[i]).into_iter().map(|j| (&draws[j], draws[i].deal_body(j))).collect::<Vec<_>>();
    let deals = four(|i| draws[i].deal(&bodies(i)));
    let dealt = |i: usize, j: usize| join![deals[i].0, deals[i].1[if j < i { j } else { j - 1 }]];
    let without =
        |dealers: &[usize], l: usize| dealers.iter().copied().filter(|&i| i != l).collect::<Vec<_>>();
    let on_list = |dealers: &[usize]| {
        let tables = each(dealers.to_vec(), |i| join![n32(i), draws[i].tau()]);
        let lambda = hash("list", &join![pi, n32(dealers.len()), tables]);
        let kd0 = hash("kd0", &join![pi, lambda]);
        let input = |l: usize| join![kd0, n32(l), each(without(dealers, l), |i| join![n32(i), b[i][l]])];
        let seeds = four(|l| hash("set-seed", &input(l))[..32].to_vec());
        let u0 = hash("key-start", &join![kd0, n32(0)]);
        (counted(dealers, |i| deals[i].0.clone()), lambda, kd0, seeds, u0)
    };
    let (list, lambda, kd0, seeds0, u0) = on_list(&DEALERS);
    let both = |i: usize, j: usize| join![kd0, parts[i.min(j)][i.max(j)], parts[i.max(j)][i.min(j)]];
    let pairs0 = four(|i| four(|j| hash("pair-key", &both(i, j))[..32].to_vec()));
    let needed = |j: usize| each(DEALERS, |i| each(others(&[i, j]), |l| b[i][l].clone()));
    let signed = |kind: &str, body: &[u8]| four(|i| purpose.sign(i, kind, body));
    let (accepts, commits) = (signed("accept", &lambda), signed("commit", &lambda));
    let by_coordinator = purpose.sign(4, "certificate", &join![names[0], lambda]);
    let certificate = join![signatures(&accepts, &QUORUM), coordinators[0].0, by_coordinator];

    // Two rounds of products give the squares and the cubes.
    let next = |view: &[u8], o: &[u32]| hash("key-view", &join![view, wide(o)]);
    let cuts = [cut(0), cut(1)];
    let first_round = squares(&seeds0, &u0);
    let [a, _, m, _] = &first_round.0;
    let o1 = first_round.replies(&cuts[0]);
    let u1 = next(&u0, &o1);
    let [m1, z1] = ["cube-mask", "cube-zero"].map(|name| rand(&seeds0, name, &u1, 0, PRODUCTS));
    let square = four(|j| sum(&m[j], &o1));
    let second_round = Round([square.clone(), a.clone(), m1.clone(), z1]);
    let o2 = second_round.replies(&cuts[1]);
    let u2 = next(&u1, &o2);

    // The check runs on a list of windows that covers both rounds.
    let macs = |kind: &str, head: &[u8], tail: &[Bytes]| {
        let one = |i: usize, j: usize| mac(&pairs0[i][j], kind, &join![head, n32(i), n32(j), tail[i]]);
        four(|i| four(|j| if i == j { vec![0; 32] } else { one(i, j) }))
    };
    let digests = |v: &[Values]| four(|i| hash("values", &wide(&v[i])));
    let check = |cut: &[Window]| {
        let ctx = hash("check", &join![u2, windows(cut)]);
        let gamma = coin(&ctx);
        let claims = |h: usize, j: usize| {
            let (mut x, mut y, mut lin, mut g) = (Vec::new(), Vec::new(), [0; 16], constant(1));
            for &(round, lo, hi, parties) in cut {
                let [xs, ys, ms, zs] = &[&first_round, &second_round][round].0;
                let l = weight(h, &parties);
                for s in lo..hi {
                    g = times(g, gamma);
                    if parties.contains(&h) {
                        x.push(by(g, mul(l, xs[j][s])));
                        y.push(constant(ys[j][s]));
                        lin = plus(lin, by(g, mul(l, sub(mul(point(h), zs[j][s]), ms[j][s]))));
                    }
                }
            }
            let c = x.len().next_power_of_two().trailing_zeros().max(1) as usize;
            x.resize(1 << c, [0; 16]);
            y.resize(1 << c, [0; 16]);
            let masks = &rand(&seeds0, "proof", &ctx, h, 16 * (2 * c + 4))[j];
            Claims { x, y, lin, m: masks.chunks(16).map(|e| e.try_into().unwrap()).collect() }
        };
        let provers: Vec<usize> = (0..4).filter(|h| cut.iter().any(|w| w.3.contains(h))).collect();
        let proved = four(|h| claims(h, h).prove(&ctx, h));
        let proofs: Vec<Bytes> =
            proved.iter().map(|p| join![three(&p.nu), [p.p.len() as u8], three(&p.p.concat())]).collect();
        let end = |h: usize, j: usize| {
            let vanish = stream(&seeds0[h], "vanish", &hash("proof", &join![ctx, n32(h), proofs[h]]), h, 48);
            sum(&claims(h, j).ends(&proved[h]), &scaled(&vanish, phi(h, j)))
        };
        let ends = four(|j| provers.iter().flat_map(|&h| end(h, j)).collect());
        let dp = hash("proofs", &join![ctx, each(provers.clone(), |h| join![n32(h), str8(&proofs[h])])]);
        let proof_macs = macs("proof", &ctx, &four(|h| str8(&proofs[h])));
        let ends_macs = macs("ends", &join![ctx, dp], &digests(&ends));
        Check { ctx, provers, proofs, proof_macs, ends, ends_macs }
    };
    let calm = check(&cuts.concat());
    let ctx = &calm.ctx;

    // The first opening gives rho and the factors, and the second gives t.
    let rho_shares = rand(&seeds0, "rho", &u0, 0, 20);
    let third = four(|j| join![sum(&m1[j], &o2), rho_shares[j]]);
    let third_macs = macs("open", &join![kd0, n32(3), u2], &digests(&third));
    let o3 = opened(&third);
    let u3 = next(&u2, &o3);
    let mut rho = [0u8; 32];
    for &v in o3[PRODUCTS..].iter().rev() {
        let mut carry = v as u64;
        for byte in &mut rho {
            carry += *byte as u64 * Q as u64;
            (*byte, carry) = (carry as u8, carry >> 8);
        }
    }
    let places: Vec<usize> = (0..PRODUCTS).filter(|&s| o3[s] != 0).take(2 * KEY).collect();
    let roots: Values = places.iter().map(|&s| inverse(power(o3[s], 1862315))).collect();
    let secret = |a: &[u32], square: &[u32]| -> Values {
        let over = inverse(1898495);
        let trit = |n: usize| {
            let alpha = mul(over, roots[n]);
            sub(mul(alpha, a[places[n]]), mul(mul(alpha, roots[n]), square[places[n]]))
        };
        (0..KEY).map(|n| add(mul(3, trit(n)), trit(KEY + n))).collect()
    };
    let matrix = mldsa::sample::expand_a(MlDsa65, &rho);
    let polys = |v: &[u32]| -> Vec<Poly> { v.chunks(256).map(|p| p.try_into().unwrap()).collect() };
    let t_shares = four(|j| {
        let (s, mut out) = (secret(&a[j], &square[j]), [[0; 256]; 6]);
        matrix.times(&polys(&s[..1280]), &mut out);
        sum(&out.concat(), &s[1280..])
    });
    let t_macs = macs("open", &join![kd0, n32(4), u3], &digests(&t_shares));
    let t = opened(&t_shares);

    // The end derives the keys of the signer and the key tags.
    let kd = hash("kd", &join![kd0, next(&u3, &t)]);
    let hp = hash("public-key", &join![rho, wide(&t)]);
    let finals = signed("final", &join![kd, hp]);
    let (mut pk, mut t0) = (vec![0; 1952], polys(&t));
    mldsa::sign::split_public(MlDsa65, &rho, &mut t0, &mut pk);
    let t0: Bytes = t0.concat().iter().flat_map(|&x| (sub(4096, x) as u16).to_le_bytes()).collect();
    let pieces = four(|l| {
        let [a, mask] = ["trit", "square-mask"].map(|name| stream(&seeds0[l], name, &u0, 0, PRODUCTS));
        secret(&a, &if l == 0 { sum(&mask, &o1) } else { mask })
    });
    let seeds = four(|l| derive(&seeds0[l], "signing-seed", &kd));
    let pairs = four(|i| four(|j| derive(&pairs0[i][j], "signing-pair", &kd)));
    let tags = four(|p| four(|w| if p == w { vec![] } else { key_tags(&seeds[p], &kd, w, &pieces[w]) }));
    let set_hash = |p: usize, w: usize, set: &[u8]| hash("key-tags", &join![kd, n32(p), n32(w), set]);
    let given = |g: usize, p: usize, w: usize, kind: usize, body: &[u8]| {
        let label = join![kd, n32(kind), n32(g), n32(p), n32(w)];
        let blocks: Vec<&[u8]> = body.chunks(6912).collect();
        let pad = |k: usize| prf(&pairs[g][p], "key-tags", &join![label, n32(k)]);
        let bytes = each(0..blocks.len(), |k| masked(blocks[k], pad(k)));
        let tag = mac(&pairs[g][p], "key-tags", &join![label, str8(&bytes)]);
        join![[g as u8, p as u8, w as u8, kind as u8], str4(&join![bytes, tag])]
    };
    let set = |g: usize, p: usize, w: usize| given(g, p, w, 1, &tags[p][w]);
    let in_calm = |g: usize, p: usize, w: usize| {
        let lower = g == others(&[p, w])[0];
        if lower == (p < w) { set(g, p, w) } else { given(g, p, w, 0, &set_hash(p, w, &tags[p][w])) }
    };
    let last_reply = |g: usize, peers: &[usize]| {
        let gives = each(peers.iter().copied(), |p| each(others(&[g, p]), |w| in_calm(g, p, w)));
        join![[12], finals[g], [2 * peers.len() as u8], gives]
    };

    // Tables 7 and 18 give the stored keys and the disk of party i, which holds the parts of the listed peers.
    let stored = |i: usize, peers: &[usize], sets: &Sets| {
        let held = |v: &dyn Fn(usize) -> Bytes, of: &[usize], n: usize| {
            each(0..4, |j| if of.contains(&j) { v(j) } else { vec![0; n] })
        };
        let lacking: u8 = others(&[i]).iter().filter(|j| !peers.contains(j)).map(|j| 1 << j).sum();
        let (mut kept, mut marks) = (Vec::new(), vec![lacking]);
        for pair in sets {
            let form = match pair {
                [Some(low), Some(high)] if low == high => 4,
                [low, high] => low.is_some() as u8 + 2 * high.is_some() as u8,
            };
            marks.push(form);
            kept.extend(pair.iter().take(if form == 4 { 1 } else { 2 }).flatten().flatten());
        }
        let keys =
            join![held(&|j| seeds[j].clone(), &others(&[i]), 32), held(&|j| pairs[i][j].clone(), peers, 32)];
        let cookie = derive(&draws[i].kappa, "cookie", &kd);
        let own = each(others(&[i]), |j| three(&pieces[j]));
        let named = held(&|j| hash("pair-name", &both(i, j)), peers, 64);
        sealed("stored-keys", join![[i as u8], kd, keys, cookie, pk, t0, own, kept, named, marks, n32(RULES)])
    };
    let replies = join![values(&o1), values(&o2), values(&o3), values(&t)];
    let final_state = |i: usize, signers: &[usize], sets: &Sets, end: u8| {
        let entry = |w: usize, set: &Option<Bytes>| match set {
            Some(set) => join![[1], set, set_hash(i, w, set)],
            None => vec![0],
        };
        let mut out = join![[1], replies, signatures(&finals, signers)];
        for (w, [low, high]) in others(&[i]).into_iter().zip(sets) {
            out.extend(entry(w, low));
            out.extend(if high.is_some() && high == low { vec![2] } else { entry(w, high) });
        }
        join![out, [end]]
    };
    let mark = |i: usize| join![[1], list, needed(i), certificate];
    let bound = |i: usize| join![[1], list, needed(i), signatures(&commits, &QUORUM)];
    let named = counted(&all, |k| names[k].clone());
    let disk = |i: usize, peers: &[usize], rest: &[u8]| {
        let part = |j: usize| if peers.contains(&j) { join![[1, 0], parts[j][i]] } else { vec![0] };
        sealed("disk", join![draws[i].head(0), named, each(others(&[i]), part), rest])
    };
    let (none, full) = (vec![[None, None]; 3], |i: usize| -> Sets {
        others(&[i]).iter().map(|&w| [Some(tags[i][w].clone()), Some(tags[i][w].clone())]).collect()
    });
    let own_first = |i: usize| join![[i], others(&[i])];
    let disk_after = |round: usize, i: usize| match round {
        0 | 1 => disk(i, &[], &[0, 0, 0]),
        2 => disk(i, &others(&[i]), &[0, 0, 0]),
        3..=5 => disk(i, &others(&[i]), &join![mark(i), [0, 0]]),
        6 | 7 => disk(i, &others(&[i]), &join![mark(i), bound(i), [0]]),
        8 => disk(i, &others(&[i]), &join![mark(i), bound(i), final_state(i, &[i], &none, 0)]),
        _ => disk(i, &others(&[i]), &join![mark(i), bound(i), final_state(i, &own_first(i), &full(i), 1)]),
    };
    let coordinator_disk = |round: usize, forwards: &[u8]| {
        let kept = each(0..4, |i| if round > 0 { join![[1], hellos[i]] } else { vec![0] });
        let shown = signatures(&commits, if round > 3 { &all } else { &[] });
        let held = if round > 2 { join![[1], list, [1], certificate, shown, forwards] } else { vec![0] };
        let item = |i: usize, j: usize| if round > 1 && i != j { join![[1], dealt(i, j)] } else { vec![0] };
        let body = join![n32(RULES), pi, kept, held, each(0..4, |i| each(0..4, |j| item(i, j)))];
        join![body, hash("coordinator-disk", &join![str8(&coordinators[0].0), body])]
    };

    // Tables 16 and 17 give the request to party j in each round, first with no view in front, and its reply.
    let to = |macs: &[Vec<Bytes>], j: usize| each(0..4, |i| macs[i][j].clone());
    let opening = |kind: u8, j: usize, v: &[Values], macs: &[Vec<Bytes>]| {
        let k = others(&[j])[0];
        join![[kind, k as u8], values(&v[k]), to(macs, j)]
    };
    let listing = |items: &[u8], forwards: &[u8]| join![[2], list, items, forwards, windows(&cuts[0])];
    let items_for = |j: usize, from: &[usize]| counted(from, |i| dealt(i, j));
    let prove = |cut: &[Window]| join![[5], values(&o2), windows(cut)];
    let cubes = |check: &Check, j: usize| join![[8], signatures(&commits, &QUORUM), check.ends_for(j)];
    let step = |round: usize, j: usize| match round {
        0 => vec![0],
        1 => join![[1], counted(&all, |i| hellos[i].clone())],
        2 => listing(&items_for(j, &others(&[j])), &[0]),
        3 => join![[4, 1], certificate, values(&o1), windows(&cuts[1])],
        4 => prove(&cuts.concat()),
        5 => calm.shown(j),
        6 => cubes(&calm, j),
        7 => opening(9, j, &third, &third_macs),
        _ => opening(10, j, &t_shares, &t_macs),
    };
    let at = |view: &[u8], request: &[u8]| join![[15], view, request];
    let views = [&u0, &u1, ctx, ctx, &u2, &u3];
    let request = |round: usize, j: usize| {
        if round < 3 { step(round, j) } else { at(views[round - 3], &step(round, j)) }
    };
    let answer = |round: usize, j: usize| match round {
        0 => join![[0], hellos[j]],
        1 => join![[1], deals[j].0, [3], deals[j].1.concat()],
        2 => join![[2], accepts[j], first_round.points(j, &cuts[0])],
        3 => join![[6, 1], commits[j], second_round.points(j, &cuts[1])],
        4 => calm.proof_reply(j),
        5 => calm.ends_reply(j),
        6 => join![[11], values(&third[j]), third_macs[j].concat()],
        7 => join![[11], values(&t_shares[j]), t_macs[j].concat()],
        _ => last_reply(j, &others(&[j])),
    };
    let delivery = |p: usize| {
        let gives = each(others(&[p]), |g| each(others(&[p, g]), |w| in_calm(g, p, w)));
        join![signatures(&finals, &all), [6], gives, [0]]
    };

    // The crate runs in calm, and each of its messages and writes is compared.
    let fixed = Seeds::Fixed("nunatak-stateless/vectors");
    let (crate_purpose, mut parties) = keygen_parties(fixed);
    let mut coordinator = first_coordinator(&crate_purpose);
    let stamped = |n: usize, message: &[u8]| {
        join![[17], derive(&[100; 32], "keygen-stamp", &join![pi, (n as u64).to_le_bytes()]), message]
    };
    let mut transcript = Xof::shake256();
    let mut note = |reply: u8, round: usize, j: usize, bytes: &[u8]| {
        transcript.absorb(&join![
            [0, reply],
            (round as u64).to_le_bytes(),
            (j as u64).to_le_bytes(),
            str8(bytes)
        ]);
    };
    for round in 0..9 {
        let sent = coordinator.requests();
        same(
            &format!("disk of the coordinator in round {round}"),
            &coordinator_disk(round, &[0; 4]),
            &coordinator.disk(),
        );
        assert_eq!(sent.iter().map(|s| s.0).collect::<Vec<_>>(), all);
        let asked = four(|j| stamped(4 * round + j, &request(round, j)));
        (0..4).for_each(|j| note(0, round, j, &asked[j]));
        for (j, bytes) in sent {
            same(&format!("request {round} to {j}"), &asked[j], &bytes);
            let (reply, text) = (parties[j].answer(&bytes), purpose.reply(j, &asked[j], &answer(round, j)));
            same(&format!("reply {round} of {j}"), &text, reply.as_ref().unwrap());
            same(
                &format!("disk of {j} after round {round}"),
                &disk_after(round, j),
                &parties[j].disk().encode(),
            );
            note(1, round, j, &text);
            coordinator.take(j, reply);
        }
    }
    assert!(coordinator.requests().is_empty() && coordinator.status() == Status::Deliver);
    let sent = four(|j| stamped(36 + j, &delivery(j)));
    (0..4).for_each(|j| note(0, 9, j, &sent[j]));
    for (j, bytes) in coordinator.deliveries() {
        let text = &sent[j];
        same(&format!("delivery to {j}"), text, &bytes);
        note(1, 9, j, &purpose.reply(j, text, &[255]));
        let keys = parties[j].end(&bytes).unwrap();
        same(&format!("keys of {j}"), &stored(j, &others(&[j]), &full(j)), &keys);
        same(&format!("disk of {j} at the end"), &disk_after(9, j), &parties[j].disk().encode());
        let (names, outcome) = parties[j].finish_named(&bytes);
        same(&format!("name of the delivery to {j}"), &purpose.reply(j, text, &[]), &names);
        coordinator.delivered(j, &names, outcome);
    }
    assert_eq!(coordinator.status(), Status::Done);
    let published = |signers: &[usize]| join![kd, rho, values(&t), signatures(&finals, signers)];
    same("published by the coordinator", &published(&all), &coordinator.published().unwrap().encode());
    same("published by a party", &published(&own_first(2)), &parties[2].published().unwrap().encode());

    // The file of test vectors holds digests of the same values.
    let file = harness::vectors::read(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/nunatak-stateless.txt"));
    let vector = |name: &str, value: &[u8]| {
        let line = file.iter().find(|line| line.0 == format!("key generation, {name}")).unwrap();
        same(name, value, &harness::unhex(&line.1));
    };
    vector("pi", &pi);
    vector("key digest", &kd);
    vector("transcript", &transcript.digest32());
    vector("pk", &shake(&pk, 32));
    for i in 0..4 {
        vector(&format!("disk of party {i}"), &shake(&disk_after(9, i), 32));
        vector(&format!("keys of party {i}"), &shake(&stored(i, &others(&[i]), &full(i)), 32));
    }
    vector("disk of the coordinator", &shake(&coordinator_disk(9, &[0; 4]), 32));

    // Finished parties answer further requests.
    let ask = |name: &str, party: &mut Party, request: &[u8], body: &[u8]| {
        same(name, &purpose.reply(party.disk().me, request, body), &party.answer(request).unwrap());
    };
    let marks =
        join![[1], list, certificate, [1], list, signatures(&commits, &QUORUM), [1], list, [4], replies];
    ask("marks", &mut parties[2], &[14], &join![[14], marks, signatures(&finals, &own_first(2))]);
    let forward_on = |dealers: &[usize], h: usize, j: usize| {
        let body = each(others(&[h, j]), |l| each(without(dealers, l), |i| b[i][l].clone()));
        draws[h].forward(&draws[j], &on_list(dealers).1, &body)
    };
    let forward = |h: usize, j: usize| forward_on(&DEALERS, h, j);
    for (h, j) in [(3, 2), (2, 0), (0, 1)] {
        ask("forward", &mut parties[h], &join![[3], list, hellos[j]], &join![[5], forward(h, j)[0]]);
    }
    let with_forward = coordinator_disk(9, &join![[0, 0, 1], forward(3, 2)[0], [0]]);
    let restarted = restarting(&crate_purpose, 0, &with_forward).unwrap();
    same("disk of the coordinator with a forward to party 2", &with_forward, &restarted.disk());
    let on_proof = purpose.sign(0, "proof", &join![ctx, str8(&calm.proofs[0])]);
    ask("signature on a proof", &mut parties[0], &at(ctx, &[7]), &join![[9], on_proof]);
    let unproved = |tail: &[u8]| {
        let rest = each(1..4, |h| join![[h as u8], calm.proofs[h], calm.proof_macs[h][1], [0]]);
        at(ctx, &join![[6, 4, 0], calm.proofs[0], [0; 32], tail, rest])
    };
    ask("complaint of a MAC", &mut parties[1], &unproved(&[0]), &[8, 1, 0]);
    ask("ends on a signature", &mut parties[1], &unproved(&join![[1], on_proof]), &answer(5, 1));
    // Party 3 has no claim on the first windows and three claims on the second.
    for among in [[1, 2, 0], [3, 1, 0]] {
        let cut = [(0, 0, PRODUCTS, [2, 0, 1]), (1, 0, 3, among), (1, 3, PRODUCTS, [0, 1, 2])];
        let other = check(&cut);
        for j in 0..4 {
            ask("proof on other windows", &mut parties[j], &at(&u1, &prove(&cut)), &other.proof_reply(j));
            ask("ends on them", &mut parties[j], &at(&other.ctx, &other.shown(j)), &other.ends_reply(j));
            ask("cubes on them", &mut parties[j], &at(&other.ctx, &cubes(&other, j)), &answer(6, j));
        }
    }
    ask("tags", &mut parties[3], &[11, 0, 1], &join![[13], set(3, 0, 1)]);
    let paired = join![[12], finals[2], [2], set(2, 0, 1), set(2, 0, 3)];
    ask("pairing", &mut parties[2], &join![[13], dealt(0, 2)], &paired);
    let secret_3 = &purpose.secrets[3];
    let lost = Party::after_loss(3, &crate_purpose, secret_3, &disk_after(9, 3)).unwrap();
    same("disk after a loss", &sealed("disk", join![draws[3].head(1), [0; 7]]), &lost.disk().encode());
    let again = Draw::new(&purpose, 3, 1, &[7; 32]);
    let mut redrawn = Party::redraw(3, &crate_purpose, secret_3, 1, &[7; 32]).unwrap();
    same("disk after a new draw", &sealed("disk", join![again.head(1), [0; 7]]), &redrawn.disk().encode());
    ask("hello of a new draw", &mut redrawn, &[0], &join![[0], again.hello()]);
    let (header, items) = draws[0].deal(&[(&again, draws[0].deal_body(3))]);
    ask(
        "deal to a new draw",
        &mut parties[0],
        &join![[1, 1], again.hello()],
        &join![[1], header, [1], items[0]],
    );
    let (header, items) = again.deal(&[(&draws[0], again.deal_body(0))]);
    ask("deal of a new draw", &mut redrawn, &join![[1, 1], hellos[0]], &join![[1], header, [1], items[0]]);

    // The other requests go to parties that have taken no step.
    let fresh = |i: usize| keygen_parties(fixed).1.swap_remove(i);
    let mut dealer = fresh(0);
    ask(
        "part of a new draw",
        &mut dealer,
        &listing(&join![[1], header, items[0]], &[0]),
        &[4, 2, 1, 2, 1, 3],
    );
    let with_part = join![draws[0].head(0), named, [0, 0, 1, 1], again.part(0), [0; 3]];
    same("disk with a part of a new draw", &sealed("disk", with_part), &dealer.disk().encode());
    let lacking = each(DEALERS, |i| each(others(&[i, 2]), |l| vec![i as u8, l as u8]));
    ask("missing bytes", &mut fresh(2), &listing(&[0], &[0]), &join![[4, 4], lacking]);
    let two = join![[2], forward(1, 2)[0], forward(3, 2)[0]];
    ask("accept on forwards", &mut fresh(2), &listing(&[0], &two), &answer(2, 2));
    let (header, items) = draws[0].deal(&[(&draws[2], vec![0; 96])]);
    let complaint = join![[3, 2, 0, 0], header, items[0], draws[2].kem_seed(0)];
    ask("complaint of a deal", &mut fresh(2), &listing(&join![[1], header, items[0]], &[0]), &complaint);
    let [lie, item, signature] = draws[3].forward(&draws[2], &lambda, &[0; 64]);
    let complaint = join![[3, 2, 3, 1], signature, item, draws[2].kem_seed(3)];
    ask("complaint of a forward", &mut fresh(2), &listing(&[0], &join![[1], lie]), &complaint);

    let (longer, lambda_3, _, seeds_3, view_3) = on_list(&[0, 2, 3]);
    let mut holder = fresh(1);
    let accept =
        join![[2], purpose.sign(1, "accept", &lambda_3), squares(&seeds_3, &view_3).points(1, &cuts[0])];
    let three_dealers = join![[2], longer, items_for(1, &[0, 2, 3]), [0], windows(&cuts[0])];
    ask("accept on three dealers", &mut holder, &three_dealers, &accept);
    let forwarded = join![[5], forward_on(&[0, 2, 3], 1, 2)[0]];
    ask("forward on three dealers", &mut holder, &join![[3], longer, hellos[2]], &forwarded);

    // After a whole request, a last delivery leaves the forms 1, 2 and 3 of the marks.
    let mut late = fresh(2);
    ask("whole", &mut late, &join![[16, 7], each(2..9, |round| str4(&step(round, 2)))], &answer(8, 2));
    let zeros = vec![0; 76032];
    let gives = join![set(1, 2, 0), set(3, 2, 1), set(0, 2, 3), given(1, 2, 3, 1, &zeros)];
    let keys = late.end(&join![signatures(&finals, &[0, 1]), [4], gives, [1]]).unwrap();
    let held = |w: usize| Some(tags[2][w].clone());
    let sets = vec![[held(0), None], [None, held(1)], [held(3), Some(zeros)]];
    same("keys with three forms", &stored(2, &[0, 1, 3], &sets), &keys);
    let rest = join![mark(2), bound(2), final_state(2, &[2, 0, 1], &sets, 1)];
    same("disk with three forms", &disk(2, &[0, 1, 3], &rest), &late.disk().encode());

    // A repair brings no part of party 2 and a false final signature in its name, and the last delivery has no set.
    let mut late = fresh(3);
    let proof_of_key =
        join![[3, 2], [0; 3309], signatures(&finals, &[0, 1])[1..], signatures(&commits, &QUORUM)];
    let repair = join![[12], list, items_for(3, &[0, 1]), [0], windows(&[]), [4], replies, proof_of_key];
    ask("repair", &mut late, &repair, &last_reply(3, &[0, 1]));
    let rest = join![[0], bound(3), final_state(3, &[3, 0, 1], &none, 0)];
    same("disk after a repair", &disk(3, &[0, 1], &rest), &late.disk().encode());
    same("keys with no set", &stored(3, &[0, 1], &none), &late.end(&[0, 0, 1]).unwrap());
}

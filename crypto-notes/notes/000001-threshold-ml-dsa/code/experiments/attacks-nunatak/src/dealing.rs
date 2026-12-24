//! The values of a batch (sections 4 and 5 of the specification), as a corrupt party forms them from its pair keys.
use mldsa::{Matrix, Stream};
use nunatak::adder::{self, Dealt, Draw, Part, Planes, Proof, Shares, Side};
use nunatak::engine::Plan;
use nunatak::field::{Field, Gf256};
use nunatak::hash::{self, Key, Sid};
use nunatak::params::{LANES, LEVELS};
use nunatak::pieces::{self, AttemptPiece, NoncePiece};
use nunatak::proof::{Coin, First, Prover, Second, Shape, sent};

/// The sides of a plan with their numbers of items and the words of a plane for one item.
pub fn sides(plan: &Plan) -> Vec<(Side, usize, usize)> {
    let both = [(Side::Nonce, plan.fresh, 20), (Side::Commit, plan.attempts.len(), 24)];
    both.into_iter().filter(|s| s.1 > 0).collect()
}

/// The indices of a piece on the nonce side. Piece C (common) gives r, its index plus one.
pub fn nonce_indices(key: &Key, sid: &Sid, plan: &Plan, common: bool) -> Planes {
    let all = (0..plan.fresh).flat_map(|j| NoncePiece::expand(key, sid, j as u32).indices());
    Planes::slice(&all.map(|x| x + u32::from(common)).collect::<Vec<u32>>(), 19)
}

/// The indices of a piece on the commitment side. Piece C takes the rounding of each nonce of the plan, and gives r.
pub fn commit_indices(key: &Key, sid: &Sid, a: &Matrix, plan: &Plan, g: Option<&[Vec<u8>]>) -> Planes {
    let one = |t: usize| {
        let name = crate::insider::nonce_of(plan, sid, t);
        let attempt = AttemptPiece::expand(key, sid, t as u32);
        let nonce = NoncePiece::expand(key, &name.sid, name.number);
        let w = pieces::commitment(a, &nonce, &attempt, g.map(|g| &g[plan.attempts[t]][..]));
        let nu = g.is_none().then(|| pieces::eta(key, sid, t as u32));
        pieces::commit_indices(&pieces::commit_x(&w, &attempt.dither2, g.is_some()), nu.as_deref())
    };
    let all = (0..plan.attempts.len()).flat_map(one);
    Planes::slice(&all.map(|x| x + u32::from(g.is_some())).collect::<Vec<u32>>(), 18)
}

fn joined(items: &[&Planes]) -> Planes {
    let plane = |p: usize| items.iter().flat_map(move |i| &i.data[p * i.words..(p + 1) * i.words]).copied();
    Planes {
        words: items.iter().map(|i| i.words).sum(),
        data: (0..items[0].count()).flat_map(plane).collect(),
    }
}

fn adder_stream(key: &Key, sid: &Sid, side: Side, item: usize) -> Stream {
    let label: &[u8] = if side == Side::Nonce { b"nunatak/adder-nonce" } else { b"nunatak/adder-commit" };
    hash::stream(key, sid, label, item as u32)
}

/// The halves of E1 on a side, from K_A.
pub fn first_draws(ka: &Key, sid: &Sid, (side, items, words): (Side, usize, usize)) -> Draw {
    let all: Vec<Draw> =
        (0..items).map(|i| Draw::first(side, words, &mut adder_stream(ka, sid, side, i))).collect();
    let of = |field: fn(&Draw) -> &Planes| joined(&all.iter().map(field).collect::<Vec<&Planes>>());
    Draw {
        carry: of(|d| &d.carry),
        product: of(|d| &d.product),
        mask: of(|d| &d.mask),
        masked: of(|d| &d.masked),
    }
}

/// The masks of E2 on a side, from K_B.
pub fn second_masks(kb: &Key, sid: &Sid, (side, items, words): (Side, usize, usize)) -> Planes {
    let all: Vec<Planes> =
        (0..items).map(|i| Draw::second(side, words, &mut adder_stream(kb, sid, side, i))).collect();
    joined(&all.iter().collect::<Vec<&Planes>>())
}

/// The relations of one lane of a proof.
pub fn shape(proof: Proof, plan: &Plan) -> Shape {
    let of = |(side, items, words): (Side, usize, usize)| adder::shape(side, proof).repeat(items * words * 4);
    Shape { products: sides(plan).into_iter().flat_map(of).collect() }
}

/// The factors and the linear parts of one party's view of a proof, lane by lane.
pub fn tables(parts: &[Part]) -> (Vec<u8>, Vec<u8>) {
    let table = |field: fn(&Part) -> &Planes| {
        let mut lanes = vec![Vec::new(); LANES];
        for planes in parts.iter().map(field) {
            for c in 0..64 * planes.words {
                lanes[c % LANES].extend((0..planes.count()).map(|s| bit(planes, s, c)));
            }
        }
        lanes.concat()
    };
    (table(|p| &p.factors), table(|p| &p.linear))
}

/// Bit p of coordinate c.
pub fn bit(planes: &Planes, p: usize, c: usize) -> u8 {
    (planes.get(p, c / 64) >> (c % 64) & 1) as u8
}

/// Flips bit p of coordinate c.
pub fn flip(planes: &mut Planes, p: usize, c: usize) {
    planes.set(p, c / 64, planes.get(p, c / 64) ^ 1 << (c % 64));
}

/// The label of a purpose for E1 (first) or E2.
pub fn label(purpose: &str, first: bool) -> Vec<u8> {
    format!("nunatak/{purpose}-{}", if first { "first" } else { "second" }).into_bytes()
}

/// The coins of a proof: the first coin, and then up to five points.
pub type Coins = Vec<Coin<Gf256>>;

/// The hidden coins of the proof of E1 (first) or E2, from the pair key of its two verifiers.
pub fn hidden(key: &Key, sid: &Sid, first: bool) -> Coins {
    let (mut stream, mut seed) = (hash::stream(key, sid, &label("coins", first), 0), [0; 32]);
    stream.squeeze(&mut seed);
    let points = (0..LEVELS).map(|_| Coin::Point(Gf256::coin(&mut stream)));
    [Coin::Weights(seed)].into_iter().chain(points).collect()
}

/// The coins that follow from one to six digests under Fiat-Shamir.
pub fn chain(sid: &Sid, digests: &[u8]) -> Coins {
    let first: [u8; 64] = digests[..64].try_into().unwrap();
    let (mut coins, mut input) = (vec![Coin::Oracle(*sid, first)], first.to_vec());
    input.extend(hash::coin_head(sid, &first));
    for digest in digests[64..].chunks(64) {
        input.extend(digest);
        let point = Gf256::point(sid, &input);
        input.extend(bytes(&[point]));
        coins.push(Coin::Point(point));
    }
    coins
}

/// The point of a coin.
pub fn point(coin: Coin<Gf256>) -> Gf256 {
    if let Coin::Point(p) = coin { p } else { panic!("a point") }
}

/// Field elements as bytes.
pub fn bytes(values: &[Gf256]) -> Vec<u8> {
    values.iter().flat_map(|v| v.0.iter().flat_map(|w| w.to_le_bytes())).collect()
}

/// Bytes as field elements.
pub fn elements(bytes: &[u8]) -> Vec<Gf256> {
    bytes.chunks(32).map(|b| Gf256::from_bytes(b).unwrap()).collect()
}

/// The final pair of V1 on six coins.
pub fn first_pair(
    shape: &Shape,
    (u, l1): (&[u8], &[u8]),
    coins: &Coins,
    mut with_p: Stream,
) -> (Gf256, Gf256) {
    let mut v1 = First::new(shape, u, l1).unwrap();
    coins[..LEVELS].iter().for_each(|&coin| v1.level(coin, &mut with_p).unwrap());
    v1.finish(point(coins[LEVELS])).unwrap()
}

/// The final pair of V2 on six coins and the five messages of the prover.
pub fn second_pair(
    shape: &Shape,
    (v, l2): (&[u8], &[u8]),
    coins: &Coins,
    levels: &[Vec<u8>],
    mut with_p: Stream,
) -> (Gf256, Gf256) {
    let mut v2 = Second::new(shape, v, l2).unwrap();
    (0..LEVELS).for_each(|i| v2.level(coins[i], &levels[i], &mut with_p).unwrap());
    v2.finish(point(coins[LEVELS])).unwrap()
}

/// The messages of the prover on the first five coins.
pub fn levels(shape: &Shape, u: &[u8], v: &[u8], coins: &Coins, mut with: [Stream; 2]) -> Vec<Vec<u8>> {
    let (mut prover, [one, two]) = (Prover::<Gf256>::new(shape, u, v).unwrap(), &mut with);
    coins[..LEVELS].iter().map(|&coin| prover.level(coin, one, two).unwrap()).collect()
}

/// The bytes of each level of a proof.
pub fn level_bytes(shape: &Shape) -> Vec<usize> {
    sent(shape.slots()).iter().map(|n| 32 * n).collect()
}

/// Adds the stream F(key; name, label, number) to the bytes.
pub fn pad(key: &Key, name: &Sid, label: &[u8], number: u32, bytes: &mut [u8]) {
    let mut pad = vec![0; bytes.len()];
    hash::stream(key, name, label, number).squeeze(&mut pad);
    bytes.iter_mut().zip(pad).for_each(|(b, p)| *b ^= p);
}

fn subkey(key: &Key, sid: &Sid, label: &[u8]) -> Key {
    let mut out = [0; 32];
    hash::stream(key, sid, label, 0).squeeze(&mut out);
    out
}

/// Digest i of the dealer's proof, on the bytes x.
pub fn digest(kb: &Key, sid: &Sid, i: usize, x: &[u8]) -> [u8; 64] {
    hash::digest(&subkey(kb, sid, b"nunatak/salt"), &[sid, &[i as u8][..], x].concat())
}

/// A part of the dealer's message with its pad and MAC.
pub fn seal(key: &Key, sid: &Sid, plain: &[u8]) -> Vec<u8> {
    let mut out = plain.to_vec();
    pad(key, sid, b"nunatak/dealer", 0, &mut out);
    let mac = hash::mac(&subkey(key, sid, b"nunatak/link-mac"), b"nunatak/dealer", &out);
    [&out[..], &mac].concat()
}

/// The plain bytes of a part.
pub fn unseal(key: &Key, sid: &Sid, part: &[u8]) -> Vec<u8> {
    let mut out = part[..part.len() - 32].to_vec();
    pad(key, sid, b"nunatak/dealer", 0, &mut out);
    out
}

/// The two parts of the dealer's message.
pub fn parts(message: &[u8]) -> (&[u8], &[u8]) {
    message[4..].split_at(u32::from_le_bytes(message[..4].try_into().unwrap()) as usize)
}

/// The dealer's message from its two parts.
pub fn message(one: &[u8], two: &[u8]) -> Vec<u8> {
    [&(one.len() as u32).to_le_bytes(), one, two].concat()
}

/// One side as the dealer knows it.
pub struct Dealing {
    /// The side.
    pub side: Side,
    /// The indices of piece A.
    pub ia: Planes,
    /// The indices of piece B.
    pub ib: Planes,
    /// The halves of E1.
    pub draw: Draw,
    /// The masks of E2.
    pub mask2: Planes,
    /// The dealt halves of E2.
    pub dealt: Dealt,
}

impl Dealing {
    /// The halves of E1 (first) or E2.
    pub fn shares(&self, first: bool) -> Shares {
        match first {
            true => Shares::first(self.side, &self.ia, &self.draw),
            false => Shares::second(self.side, &self.ib, &self.dealt, &self.mask2),
        }
    }
}

/// A batch as the dealer knows it, which a corrupt dealer may change.
pub struct Dealer {
    /// The name of the batch.
    pub sid: Sid,
    /// The plan.
    pub plan: Plan,
    /// K_A and K_B.
    pub keys: [Key; 2],
    /// The sides.
    pub sides: Vec<Dealing>,
}

impl Dealer {
    /// The honest dealing.
    pub fn new(keys: [Key; 2], a: &Matrix, sid: Sid, plan: &Plan) -> Dealer {
        let one = |s: (Side, usize, usize)| {
            let [ia, ib] = keys.map(|key| match s.0 {
                Side::Nonce => nonce_indices(&key, &sid, plan, false),
                _ => commit_indices(&key, &sid, a, plan, None),
            });
            let (draw, mask2) = (first_draws(&keys[0], &sid, s), second_masks(&keys[1], &sid, s));
            Dealing { side: s.0, dealt: adder::deal(s.0, &ia, &ib, &draw, &mask2), ia, ib, draw, mask2 }
        };
        Dealer { sid, plan: plan.clone(), keys, sides: sides(plan).into_iter().map(one).collect() }
    }

    /// The dealt bytes.
    pub fn dealt(&self) -> Vec<u8> {
        let mut out = Vec::new();
        self.sides.iter().for_each(|s| s.dealt.encode(s.side, &mut out));
        out
    }

    /// The view of E1 (first) or E2 as a verifier of the dealer's proof.
    pub fn view(&self, first: bool) -> (Vec<u8>, Vec<u8>) {
        let one = |s: &Dealing| match first {
            true => adder::dealer_part(s.side, &s.ia, &s.draw.carry, &s.shares(true), false),
            false => adder::dealer_part(s.side, &s.ib, &s.dealt.carry, &s.shares(false), true),
        };
        tables(&self.sides.iter().map(one).collect::<Vec<Part>>())
    }

    /// The stream of its proof with E1 (first) or E2.
    pub fn stream(&self, first: bool) -> Stream {
        hash::stream(&self.keys[usize::from(!first)], &self.sid, b"nunatak/proof-dealer", 0)
    }

    /// Digest i of its proof, on the bytes x.
    pub fn digest(&self, i: usize, x: &[u8]) -> [u8; 64] {
        digest(&self.keys[1], &self.sid, i, x)
    }

    /// Its proof by the steps of section 5 on what it holds: the six digests and the five levels.
    pub fn prove(&self) -> (Vec<u8>, Vec<u8>) {
        let mut prover =
            Prover::<Gf256>::new(&shape(Proof::Dealer, &self.plan), &self.view(true).0, &self.view(false).0)
                .unwrap();
        let (mut one, mut two) = (self.stream(true), self.stream(false));
        let (mut digests, mut levels) = (self.digest(0, &self.dealt()).to_vec(), Vec::new());
        for i in 0..LEVELS {
            let level = prover.level(chain(&self.sid, &digests)[i], &mut one, &mut two).unwrap();
            digests.extend(self.digest(i + 1, &level));
            levels.extend(level);
        }
        (digests, levels)
    }

    /// Its view as V1 of the proof of E1 (first) or E2.
    pub fn signer_view(&self, first: bool) -> (Vec<u8>, Vec<u8>) {
        let one = |s: &Dealing| adder::signer_dealer(s.side, &s.shares(first));
        tables(&self.sides.iter().map(one).collect::<Vec<Part>>())
    }

    /// The hidden coins of the proof of E1 (first) or E2.
    pub fn coins(&self, first: bool) -> Coins {
        hidden(&self.keys[usize::from(first)], &self.sid, first)
    }

    /// Its final pair as V1 of the proof of E1 (first) or E2.
    pub fn pair(&self, first: bool) -> (Gf256, Gf256) {
        let (u, l1) = self.signer_view(first);
        let stream = hash::stream(&self.keys[usize::from(!first)], &self.sid, &label("proof", first), 0);
        first_pair(&shape(Proof::First, &self.plan), (&u, &l1), &self.coins(first), stream)
    }

    /// Its message with the dealt bits that it holds, these digests for E1, these levels for E2 and its pairs of
    /// the proofs of E1 and E2. What follows the pairs comes from the plain parts of the honest message.
    pub fn write(
        &self,
        honest: [&[u8]; 2],
        digests: &[u8],
        levels: &[u8],
        pairs: [(Gf256, Gf256); 2],
    ) -> Vec<u8> {
        let (dealt, [one, two]) = (self.dealt(), pairs.map(|p| bytes(&[p.0, p.1])));
        let first = [digests, &two, &honest[0][digests.len() + 64..]].concat();
        let second = [&dealt, levels, &one, &honest[1][dealt.len() + levels.len() + 64..]].concat();
        message(&seal(&self.keys[0], &self.sid, &first), &seal(&self.keys[1], &self.sid, &second))
    }
}

/// A plain body of the exchange.
#[derive(Clone, Default)]
pub struct Body {
    /// The last point and the final pair of the dealer's proof.
    pub swap: Option<Vec<u8>>,
    /// Halves of openings.
    pub halves: Vec<Vec<u8>>,
    /// A coin with its tag.
    pub coin: Option<Vec<u8>>,
    /// A level.
    pub level: Option<Vec<u8>>,
}

/// The link between the signers as a holder of K_C sees it: it takes pads off and puts pads and MACs on.
pub struct Link {
    common: Key,
    sid: Sid,
    plan: Plan,
    transcript: Vec<u8>,
    bodies: [u32; 2],
    halves: [usize; 2],
    levels: [usize; 2],
}

impl Link {
    /// The link before the first body, with the digests of the dealer's proof.
    pub fn new(common: Key, sid: Sid, plan: &Plan, digests: &[u8]) -> Link {
        let (plan, transcript) = (plan.clone(), digests.to_vec());
        Link { common, sid, plan, transcript, bodies: [0; 2], halves: [0; 2], levels: [0; 2] }
    }

    /// The body in a message of E1 (first) or E2.
    pub fn read(&mut self, first: bool, message: &[u8]) -> Body {
        let (from, mut plain) = (usize::from(!first), message.to_vec());
        let name = hash::pad_name(&self.sid, &self.transcript);
        pad(&self.common, &name, &label("pad", first), self.bodies[from], &mut plain);
        self.transcript.extend(&plain[..plain.len() - 32]);
        self.bodies[from] += 1;
        let mut at = 0;
        let mut next = |n: usize| {
            at += n;
            plain[at - n..at].to_vec()
        };
        let swap = (next(1)[0] == 1).then(|| next(96));
        let halves: Vec<Vec<u8>> =
            (0..next(1)[0] as usize).map(|j| next(half_bytes(&self.plan, self.halves[from] + j))).collect();
        let coin = (next(1)[0] == 1).then(|| next(64));
        let sizes = level_bytes(&shape(Proof::First, &self.plan));
        let level = (next(1)[0] == 1).then(|| next(sizes[self.levels[from]]));
        self.halves[from] += halves.len();
        self.levels[from] += usize::from(level.is_some());
        Body { swap, halves, coin, level }
    }

    /// The message of E1 (first) or E2 with this body and no end.
    pub fn write(&mut self, first: bool, body: &Body) -> Vec<u8> {
        let field = |f: &Option<Vec<u8>>| f.as_ref().map_or(vec![0], |b| [&[1], &b[..]].concat());
        let halves = [vec![body.halves.len() as u8], body.halves.concat()].concat();
        let mut out = [field(&body.swap), halves, field(&body.coin), field(&body.level), vec![0]].concat();
        let (name, from) = (hash::pad_name(&self.sid, &self.transcript), usize::from(!first));
        self.transcript.extend(&out);
        let key = subkey(&self.common, &self.sid, b"nunatak/exchange-mac");
        out.extend(hash::mac(&key, &label("body", first), &self.transcript));
        pad(&self.common, &name, &label("pad", first), self.bodies[from], &mut out);
        self.bodies[from] += 1;
        self.halves[from] += body.halves.len();
        out
    }
}

/// The bytes of a half of an opening, counted over both sides.
pub fn half_bytes(plan: &Plan, opening: usize) -> usize {
    if plan.fresh > 0 && opening < 16 { 160 * plan.fresh } else { 192 * plan.attempts.len() }
}

/// Halves as planes.
pub fn planes(halves: &[Vec<u8>]) -> Planes {
    let words = |half: &Vec<u8>| {
        half.chunks(8).map(|w| u64::from_le_bytes(w.try_into().unwrap())).collect::<Vec<u64>>()
    };
    Planes { words: halves[0].len() / 8, data: halves.iter().flat_map(words).collect() }
}

/// The Lagrange basis at z for the nodes lo to hi.
pub fn basis(lo: u32, hi: u32, z: Gf256) -> Vec<Gf256> {
    let one = |k: u32| {
        let (mut top, mut bottom) = (Gf256::one(), Gf256::one());
        for m in (lo..=hi).filter(|&m| m != k).map(Gf256::node) {
            (top, bottom) = (top.mul(z.sub(m)), bottom.mul(Gf256::node(k).sub(m)));
        }
        top.mul(bottom.inv())
    };
    (lo..=hi).map(one).collect()
}

/// The sum of the products a_i b_i.
pub fn dot(a: &[Gf256], b: &[Gf256]) -> Gf256 {
    a.iter().zip(b).fold(Gf256::zero(), |sum, (x, y)| sum.add(x.mul(*y)))
}

/// A set of columns whose sum over GF(2) is the target, and the rank of all columns. None if no set has this sum.
pub fn subset(columns: &[Vec<u64>], target: &[u64]) -> Option<(Vec<bool>, usize)> {
    let xor = |a: &mut Vec<u64>, b: &[u64]| a.iter_mut().zip(b).for_each(|(x, y)| *x ^= y);
    let top = |v: &[u64]| v.iter().position(|&w| w != 0).map(|w| 64 * w + v[w].trailing_zeros() as usize);
    let mut basis: Vec<Option<(Vec<u64>, Vec<u64>)>> = vec![None; 64 * target.len()];
    let reduce = |basis: &[Option<(Vec<u64>, Vec<u64>)>], v: &mut Vec<u64>, from: &mut Vec<u64>| {
        while let Some((b, f)) = top(v).and_then(|p| basis[p].as_ref()) {
            xor(v, b);
            xor(from, f);
        }
    };
    for (i, column) in columns.iter().enumerate() {
        let (mut v, mut from) = (column.clone(), vec![0; columns.len().div_ceil(64)]);
        from[i / 64] = 1 << (i % 64);
        reduce(&basis, &mut v, &mut from);
        if let Some(p) = top(&v) {
            basis[p] = Some((v, from));
        }
    }
    let (mut v, mut from) = (target.to_vec(), vec![0; columns.len().div_ceil(64)]);
    reduce(&basis, &mut v, &mut from);
    let chosen = (0..columns.len()).map(|i| from[i / 64] >> (i % 64) & 1 == 1).collect();
    top(&v).is_none().then(|| (chosen, basis.iter().flatten().count()))
}

//! The tree of products: the dealer's list, and the coins and claims that follow from it.
use super::powers::Row;
use super::powers::eq;
use crate::hash;
use crate::hash::Digest;
use crate::k::K;
use crate::k::Wide;
use crate::k::scale_add;
use crate::k::times_each;
use crate::k::times_into;
use zeroize::Zeroize;

/// The chain of the coins of one dealer. At the dealer of a sealed batch, list and coins are secret until the seal opens.
#[derive(Clone)]
pub struct Coins {
    g: Digest,
    owner: usize,
    parts: usize,
    h: Digest,
    /// Whether the parts enter the chain, which only tests turn off.
    read: bool,
    /// The claim of a cheating dealer, and whether it still tries to end its lie at a coin.
    #[cfg(any(test, feature = "lab"))]
    pub lie: Option<(K, bool)>,
}

/// Whether a coin is zero, which has chance 2^-256. The verdict is opened.
fn zero(x: &K) -> bool {
    let any = x.0[0] | x.0[1] | x.0[2] | x.0[3];
    ct::open((any | any.wrapping_neg()) >> 63) == 0
}

impl Coins {
    /// From the digest of the round of the second coin.
    pub fn new(g: &Digest, owner: usize, read: bool) -> Coins {
        Coins {
            g: *g,
            owner,
            parts: 0,
            h: *g,
            read,
            #[cfg(any(test, feature = "lab"))]
            lie: None,
        }
    }

    /// Lists a part under its masks, and gives what was entered and the coin. c is the true claim, and u is missing at
    /// the last part of a layer.
    fn list(&mut self, part: [K; 2], masks: &[K], c: &K, u: Option<&K>) -> ([K; 2], K) {
        #[cfg(any(test, feature = "lab"))]
        let part = self.bent(part, masks, c, u);
        let coin = self.next(&[part[0].plus(&masks[0]), part[1].plus(&masks[1])]);
        #[cfg(any(test, feature = "lab"))]
        self.follow(&part, u, &coin);
        let _ = (c, u);
        (part, coin)
    }

    /// A cheater meets each row A B = c on its own claim, and may fit one part to the coin of the true part.
    #[cfg(any(test, feature = "lab"))]
    fn bent(&self, part: [K; 2], masks: &[K], c: &K, u: Option<&K>) -> [K; 2] {
        let Some((claim, fit)) = self.lie else { return part };
        match u {
            None => [part[0], claim.times(&part[0].inverse())],
            Some(u) if fit => {
                let guess = self.clone().next(&[part[0].plus(&masks[0]), part[1].plus(&masks[1])]);
                [part[0].plus(&claim.plus(c).times(&u.plus(&guess).inverse())), part[1]]
            }
            Some(_) => part,
        }
    }

    #[cfg(any(test, feature = "lab"))]
    fn follow(&mut self, sent: &[K; 2], u: Option<&K>, coin: &K) {
        let Some((claim, fit)) = self.lie else { return };
        self.lie = Some(match u {
            None => (sent[0].plus(&sent[0].plus(&sent[1]).times(coin)), fit),
            Some(u) => (advance(&claim, sent, u, coin), false),
        });
    }

    /// The coin after the next part, as it is listed.
    pub fn next(&mut self, listed: &[K]) -> K {
        let mut part = Vec::with_capacity(64);
        if self.read {
            listed[0].encode(&mut part);
            listed[1].encode(&mut part);
        }
        self.parts += 1;
        let (owner, number) = ([self.owner as u8], (self.parts as u16).to_le_bytes());
        let mut s = hash::oracle("seed-engine/link", &[&self.g, &owner, &number, &self.h, &part]);
        s.squeeze(&mut self.h);
        #[cfg(feature = "sealed")]
        zeroize::Zeroize::zeroize(&mut part);
        K::draw(&mut s)
    }
}

/// Groups that go together.
const RUN: usize = 64;

fn up_to(most: usize, n: usize) -> usize {
    if n < most { n } else { most }
}

/// What takes the leaves of a dealer, word by word in any order.
pub trait Sink {
    /// Takes the leaves from place 64 at on.
    fn word(&mut self, at: usize, leaves: &Row);
}

/// The leaves of a dealer. They are formed three times and never stored, which halves the memory of the tree.
/// They read two further values, which the tree hands on.
pub trait Leaves<A, B> {
    /// Their words.
    fn words(&self, a: &A) -> usize;
    /// Hands each word to the sink once.
    fn pour<S: Sink>(&self, a: &A, b: &B, sink: &mut S);
}

/// The sums of a round over groups of four places, A and B at the bit 0 and then at the bit 1: of eq(u, x) times
/// (A_0 + A_1)(B_0 + B_1), and if side is 0 or 2 of eq(u, x) times one plus the product of the pair from that place on.
struct Sums {
    low: Vec<K>,
    middle: Vec<K>,
    high: Vec<K>,
    side: Option<usize>,
    square: Wide,
    end: Wide,
    left: [K; RUN],
    right: [K; RUN],
}

impl Drop for Sums {
    fn drop(&mut self) {
        self.low.zeroize();
        self.middle.zeroize();
        self.high.zeroize();
        self.square.zeroize();
        self.end.zeroize();
        self.left.zeroize();
        self.right.zeroize();
    }
}

impl Sums {
    /// For runs of 2^bits groups.
    fn new(u: &[K], bits: usize, side: Option<usize>) -> Sums {
        let (one, two) = (up_to(bits, u.len()), up_to(bits + 8, u.len()));
        let (low, middle, high) = (eq(&u[..one]), eq(&u[one..two]), eq(&u[two..]));
        let (square, end) = (Wide::default(), Wide::default());
        Sums { low, middle, high, side, square, end, left: [K::ZERO; RUN], right: [K::ZERO; RUN] }
    }

    /// The round with the coordinate u[0]: it needs t(0), or t(1) if u[0] = 0.
    fn later(u: &[K]) -> Sums {
        Sums::new(&u[1..], RUN.trailing_zeros() as usize, Some(if zero(&u[0]) { 2 } else { 0 }))
    }

    /// Adds the run with this number, of up to RUN groups.
    fn add(&mut self, run: usize, v: &[K]) {
        let (count, a, b) = (v.len() / 4, &mut self.left, &mut self.right);
        let weight = self.middle[run % 256].times(&self.high[run / 256]);
        for x in 0..count {
            (a[x], b[x]) = (v[4 * x].plus(&v[4 * x + 2]), v[4 * x + 1].plus(&v[4 * x + 3]));
        }
        times_each(&mut a[..count], &b[..count]);
        self.square.add_product(&K::dot(&a[..count], &self.low[..count]), &weight);
        if let Some(at) = self.side {
            for x in 0..count {
                (a[x], b[x]) = (v[4 * x + at], v[4 * x + at + 1]);
            }
            times_each(&mut a[..count], &b[..count]);
            for x in 0..count {
                a[x].0[0] ^= 1;
            }
            self.end.add_product(&K::dot(&a[..count], &self.low[..count]), &weight);
        }
    }

    /// t_1 and t_2, where t_1 + t_2 is known in the first round of a layer.
    fn first_part(&self, both: &K) -> [K; 2] {
        [both.plus(&self.square.reduce()), self.square.reduce()]
    }

    /// t_1 and t_2 in a later round, from the claim c = (1 + u) t(0) + u t(1).
    fn later_part(&self, c: &K, u: &K) -> [K; 2] {
        let gap = c.plus(&self.end.reduce()).plus(&K::ONE);
        self.first_part(&if zero(u) { gap } else { gap.times(&u.inverse()) })
    }
}

impl Sink for Sums {
    fn word(&mut self, at: usize, leaves: &Row) {
        self.add(at, leaves);
    }
}

/// out[n] = v[2 n] v[2 n + 1], for up to N places.
fn pairs<const N: usize>(out: &mut [K], v: &[K]) {
    let (mut a, mut b) = ([K::ZERO; N], [K::ZERO; N]);
    for n in 0..out.len() {
        (a[n], b[n]) = (v[2 * n], v[2 * n + 1]);
    }
    times_into(out, &a[..out.len()], &b[..out.len()]);
}

/// Binds the lowest bit of up to N / 2 groups at s.
fn bind<const N: usize>(out: &mut [K], v: &[K], s: &K) {
    let mut d = [K::ZERO; N];
    for x in 0..out.len() / 2 {
        (out[2 * x], out[2 * x + 1]) = (v[4 * x], v[4 * x + 1]);
        (d[2 * x], d[2 * x + 1]) = (v[4 * x].plus(&v[4 * x + 2]), v[4 * x + 1].plus(&v[4 * x + 3]));
    }
    scale_add(out, &d[..out.len()], s);
}

/// A layer, or what the rounds leave of it. Four ones follow its len places, and all later places hold no secret.
struct Layer {
    v: Vec<K>,
    len: usize,
}

impl Drop for Layer {
    fn drop(&mut self) {
        self.v[..self.len].zeroize();
    }
}

impl Layer {
    fn room(len: usize) -> Layer {
        Layer { v: vec![K::ONE; len + 4], len }
    }

    /// The layer above.
    fn above(&self) -> Layer {
        let mut out = Layer::room(self.len.div_ceil(2));
        for run in 0..out.len.div_ceil(RUN) {
            let (first, count) = (RUN * run, up_to(RUN, out.len - RUN * run));
            pairs::<RUN>(&mut out.v[first..first + count], &self.v[2 * first..2 * (first + count)]);
        }
        out
    }

    fn add_to(&self, sums: &mut Sums) {
        let groups = self.len.div_ceil(4);
        for run in 0..groups.div_ceil(RUN) {
            let (first, count) = (RUN * run, up_to(RUN, groups - RUN * run));
            sums.add(run, &self.v[4 * first..4 * (first + count)]);
        }
    }

    /// Binds the lowest bit at s, in place, and adds what is left to the sums of the next round if there is one.
    fn fold(&mut self, s: &K, next: &mut Option<Sums>) {
        let (groups, mut a) = (self.len.div_ceil(4), [K::ONE; 4 * RUN]);
        for run in 0..groups.div_ceil(2 * RUN) {
            let (first, count) = (2 * RUN * run, up_to(2 * RUN, groups - 2 * RUN * run));
            bind::<{ 4 * RUN }>(&mut a[..2 * count], &self.v[4 * first..4 * (first + count)], s);
            if 2 * (first + count) > groups {
                let from = if 2 * first < groups { 2 * groups } else { 4 * first };
                self.v[from..4 * (first + count)].zeroize();
            }
            self.v[2 * first..2 * (first + count)].copy_from_slice(&a[..2 * count]);
            if let Some(sums) = next {
                a[2 * count..].fill(K::ONE);
                sums.add(run, &a[..4 * count.div_ceil(2)]);
            }
        }
        self.len = 2 * groups;
        self.v[self.len..self.len + 4].fill(K::ONE);
    }
}

/// The two layers above the leaves.
struct Build(Layer, Layer);

impl Sink for Build {
    fn word(&mut self, at: usize, leaves: &Row) {
        pairs::<32>(&mut self.0.v[32 * at..32 * (at + 1)], leaves);
        pairs::<16>(&mut self.1.v[16 * at..16 * (at + 1)], &self.0.v[32 * at..32 * (at + 1)]);
    }
}

/// The leaves after the first round on them.
struct Bound(Layer, K);

impl Sink for Bound {
    fn word(&mut self, at: usize, leaves: &Row) {
        bind::<32>(&mut self.0.v[32 * at..32 * (at + 1)], leaves, &self.1);
    }
}

/// The dealer's state between two parts.
struct Prover {
    out: Vec<K>,
    /// The true claim, and the sum of the last pair.
    c: K,
    both: K,
    /// The coins of the last layer and of this one. Both have room for all layers, so no growth leaves a copy.
    u: Vec<K>,
    s: Vec<K>,
}

impl Drop for Prover {
    fn drop(&mut self) {
        self.out.zeroize();
        self.c.zeroize();
        self.both.zeroize();
        self.u.zeroize();
        self.s.zeroize();
    }
}

impl Prover {
    /// Lists the part of round i, and gives its coin.
    fn round(&mut self, i: usize, sums: &Sums, masks: &[K], coins: &mut Coins) -> K {
        let part = if i == 0 { sums.first_part(&self.both) } else { sums.later_part(&self.c, &self.u[i]) };
        let (sent, coin) = coins.list(part, &masks[self.out.len()..], &self.c, Some(&self.u[i]));
        self.out.extend_from_slice(&sent);
        self.c = advance(&self.c, &part, &self.u[i], &coin);
        self.s.push(coin);
        coin
    }

    /// The rounds from number first on, and the last part of the layer.
    fn rest(&mut self, first: usize, sums: Option<Sums>, v: &mut Layer, masks: &[K], coins: &mut Coins) {
        let (k, mut sums) = (self.u.len(), sums);
        for i in first..k {
            if let Some(now) = sums {
                let coin = self.round(i, &now, masks, coins);
                sums = if i + 1 < k { Some(Sums::later(&self.u[i + 1..])) } else { None };
                v.fold(&coin, &mut sums);
            }
        }
        let part = [v.v[0], v.v[1]];
        let (sent, coin) = coins.list(part, &masks[self.out.len()..], &self.c, None);
        self.out.extend_from_slice(&sent);
        self.both = part[0].plus(&part[1]);
        self.c = part[0].plus(&self.both.times(&coin));
        self.s[0] = coin;
        core::mem::swap(&mut self.u, &mut self.s);
        self.s.clear();
        self.s.push(K::ZERO);
    }
}

/// The values of the list, from the leaves and the values of the masks. The depth is 7 or more.
pub fn prove<A, B, L: Leaves<A, B>>(
    leaves: &L,
    a: &A,
    b: &B,
    depth: usize,
    masks: &[K],
    coins: &mut Coins,
) -> Vec<K> {
    let (words, mut layers) = (leaves.words(a), Vec::with_capacity(depth));
    let mut build = Build(Layer::room(32 * words), Layer::room(16 * words));
    leaves.pour(a, b, &mut build);
    layers.push(build.0);
    layers.push(build.1);
    for k in 2..depth {
        let above = layers[k - 1].above();
        layers.push(above);
    }
    let (out, c) = (Vec::with_capacity(depth * (depth + 1)), layers[depth - 1].v[0]);
    let (u, s) = (Vec::with_capacity(depth), Vec::with_capacity(depth));
    let mut p = Prover { out, c, both: K::ZERO, u, s };
    p.s.push(K::ZERO);
    for k in 0..depth - 1 {
        let (v, mut sums) = (&mut layers[depth - 2 - k], None);
        if k > 0 {
            let mut first = Sums::new(&p.u[1..], RUN.trailing_zeros() as usize, None);
            v.add_to(&mut first);
            sums = Some(first);
        }
        p.rest(0, sums, v, masks, coins);
        layers.truncate(if k + 2 < depth { depth - 2 - k } else { 1 });
    }
    // The last layer takes the room of the one above it.
    let mut first = Sums::new(&p.u[1..], 4, None);
    leaves.pour(a, b, &mut first);
    let mut bound = Bound(layers.remove(0), p.round(0, &first, masks, coins));
    bound.0.len = 32 * words;
    bound.0.v[32 * words..].fill(K::ONE);
    leaves.pour(a, b, &mut bound);
    let mut second = Sums::later(&p.u[1..]);
    bound.0.add_to(&mut second);
    p.rest(1, Some(second), &mut bound.0, masks, coins);
    core::mem::take(&mut p.out)
}

/// c + (u + s) t_1 + (u + s^2) t_2.
fn advance(c: &K, part: &[K], u: &K, s: &K) -> K {
    let mut sum = Wide::default();
    sum.add_product(&part[0], &u.plus(s));
    sum.add_product(&part[1], &u.plus(&s.square()));
    c.plus(&sum.reduce())
}

/// A party's points of the rows of one tree, and the last point u.
pub struct Claims {
    /// The left factors, the right factors and the claims of the rows A B = c.
    pub left: Vec<K>,
    pub right: Vec<K>,
    pub claims: Vec<K>,
    /// The last claim.
    pub last: K,
    /// The point at which it speaks of the leaves.
    pub u: Vec<K>,
}

/// From the public root, the list and this party's points of its values.
pub fn follow(root: &K, depth: usize, listed: &[K], points: &[K], coins: &mut Coins) -> Claims {
    let (mut left, mut right) = (Vec::with_capacity(depth), Vec::with_capacity(depth));
    let mut claims = Vec::with_capacity(depth);
    let (mut c, mut u, mut at) = (*root, Vec::<K>::new(), 0);
    for k in 0..depth {
        let mut s = Vec::with_capacity(k + 1);
        s.push(K::ZERO);
        for i in 0..k {
            let coin = coins.next(&listed[at..at + 2]);
            c = advance(&c, &points[at..at + 2], &u[i], &coin);
            s.push(coin);
            at += 2;
        }
        s[0] = coins.next(&listed[at..at + 2]);
        left.push(points[at]);
        right.push(points[at + 1]);
        claims.push(c);
        c = points[at].plus(&points[at].plus(&points[at + 1]).times(&s[0]));
        at += 2;
        u = s;
    }
    Claims { left, right, claims, last: c, u }
}

/// The part of a round on 16 places, at a point whose first coordinate is 0 or 1.
#[cfg(test)]
pub fn round(v: Vec<K>, u: [K; 2]) -> [K; 2] {
    let (layer, u) = (Layer { len: v.len() - 4, v }, [u[0], u[1], u[1].square()]);
    let (mut at, mut sums) = (Sums::new(&u[1..], 6, Some(2 * u[0].0[0] as usize)), Sums::later(&u));
    layer.add_to(&mut at);
    layer.add_to(&mut sums);
    sums.later_part(&at.end.reduce().plus(&K::ONE), &u[0])
}

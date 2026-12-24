//! The public coefficients of the link, for the search in a dead batch.
use super::tree::Coins;
use super::*;

/// The weights of the ties and the powers of the second coin.
pub struct Trace {
    state: State,
    powers: Powers,
}

/// A sum of lanes of wires with a factor for each lane, and a constant.
pub type Spread = (Vec<(Wire, Vec<K>)>, K);

/// The parts of a layer before its last one, from place at of the list on. Writes their factors in the claim, and
/// gives their coins after a place for the coin of the last part.
fn layer(listed: &[K], coins: &mut Coins, u: &[K], at: usize, factors: &mut [K]) -> Vec<K> {
    let mut s = vec![K::ZERO];
    for i in 0..u.len() {
        let coin = coins.next(&listed[at + 2 * i..at + 2 * i + 2]);
        (factors[at + 2 * i], factors[at + 2 * i + 1]) = (u[i].plus(&coin), u[i].plus(&coin.square()));
        s.push(coin);
    }
    s
}

/// The numbers of the wires of bits that lie in a slot and have a weight.
fn in_slot(plan: &Plan, bits: &[(Wire, u32)], chain: &Chain, slot: usize) -> Vec<usize> {
    let mut out = Vec::new();
    for i in 0..bits.len() {
        if plan.nodes[bits[i].0.0].slot == slot && chain.rows[i].is_some() {
            out.push(i);
        }
    }
    out
}

/// Appends the factors of one word of lanes, of which left remain.
fn put(row: &[K; LANES], low: &[K], scale: &K, left: usize, out: &mut Vec<K>) {
    for a in 0..if left < LANES { left } else { LANES } {
        out.push(row[a].times(&low[a]).times(scale));
    }
}

/// The factors of count lanes with these rows.
fn fixed(rows: &[[K; LANES]], count: usize, low: &[K], high: &[K]) -> Vec<K> {
    let mut out = Vec::new();
    for word in 0..count.div_ceil(LANES) {
        put(&rows[word], low, &high[word], count - LANES * word, &mut out);
    }
    out
}

/// These wires, with room for count factors each.
fn room(bits: &[(Wire, u32)], here: &[usize], count: usize) -> Vec<(Wire, Vec<K>)> {
    let mut out = Vec::new();
    for k in 0..here.len() {
        out.push((bits[here[k]].0, Vec::with_capacity(count)));
    }
    out
}

/// Appends the factors of one word for each of these wires, from the rows of the chain.
fn put_all(
    (chain, rows): (&Chain, &[[K; LANES]]),
    here: &[usize],
    (low, high): (&[K], &[K]),
    (count, word): (usize, usize),
    out: &mut [(Wire, Vec<K>)],
) {
    for k in 0..here.len() {
        let (row, scale) = (chain.rows[here[k]].unwrap_or(0), &high[here[k] * count.div_ceil(LANES) + word]);
        put(&rows[row], low, scale, count - LANES * word, &mut out[k].1);
    }
}

impl Trace {
    /// From the public replies, and the digest of the round of the second coin.
    pub fn new(plan: &Plan, rid: &Digest, g: &Digest, store: &Store, without: u64) -> Trace {
        let mut state = State {
            weights: Vec::new(),
            factors: Vec::new(),
            without,
            #[cfg(any(test, feature = "lab"))]
            lie: None,
            powers: None,
        };
        state.weigh(plan, rid, store);
        Trace { state, powers: State::expand(plan, rid, g, store) }
    }

    /// The weights of a vector of ties, sum by sum.
    pub fn weights(&self, tie: usize) -> &[Vec<u32>] {
        &self.state.weights[tie]
    }

    /// The claims of the layers and the last claim, as sums on the list, and the last point.
    fn claims(&self, plan: &Plan, d: &Dealer, store: &Store) -> (Vec<(Vec<K>, K)>, Vec<K>) {
        let (listed, mut coins) = (reply(plan, store, d.list).k(), self.state.coins(&self.powers.g, d.owner));
        let mut c = (vec![K::ZERO; listed.len()], State::root(plan, d, &self.powers, store));
        let (mut out, mut u, mut at) = (Vec::new(), Vec::<K>::new(), 0);
        for _ in 0..d.depth {
            let mut s = layer(listed, &mut coins, &u, at, &mut c.0);
            at += 2 * u.len();
            s[0] = coins.next(&listed[at..at + 2]);
            out.push(c);
            c = (vec![K::ZERO; listed.len()], K::ZERO);
            (c.0[at], c.0[at + 1]) = (s[0].plus(&K::ONE), s[0]);
            at += 2;
            u = s;
        }
        out.push(c);
        (out, u)
    }

    /// A lane of a given wire of the link, or None if the wire is no such.
    pub fn lane(&self, plan: &Plan, store: &Store, w: Wire, lane: usize) -> Option<Spread> {
        let dealers = &link(plan).dealers;
        for p in 0..dealers.len() {
            let (d, list) = (&dealers[p], wires(plan, dealers[p].list).1);
            if w == d.left || w == d.right {
                let mut factors = vec![K::ZERO; plan.count(list)];
                factors[lane * (lane + 1) + 2 * lane + (w == d.right) as usize] = K::ONE;
                return Some((vec![(list, factors)], K::ZERO));
            }
            if w == d.claims {
                let c = self.claims(plan, d, store).0.swap_remove(lane);
                return Some((vec![(list, c.0)], c.1));
            }
            if w == d.last {
                return Some(self.last(plan, d, store, lane));
            }
        }
        None
    }

    /// The wires in a slot of a vector of numbers, with their factors. high starts at the first word of its leaves.
    fn numbers(&self, plan: &Plan, n: &Numbers, slot: usize, low: &[K], high: &[K]) -> Vec<(Wire, Vec<K>)> {
        let (chain, count, tables) = (Chain::new(&weights_of(n)), n.count, &self.powers.tables[n.modulus]);
        let here = in_slot(plan, &n.bits, &chain, slot);
        let (mut rows, mut base, mut out) = (chain.room(), [[K::ZERO; LANES]], room(&n.bits, &here, count));
        for word in 0..if here.is_empty() { 0 } else { count.div_ceil(LANES) } {
            self.state.bases(n, tables, word, &mut base);
            rows[0] = base[0];
            chain.run(&mut rows);
            put_all((&chain, &rows), &here, (low, high), (count, word), &mut out);
        }
        out
    }

    /// The part of the last row in a slot.
    fn last(&self, plan: &Plan, d: &Dealer, store: &Store, slot: usize) -> Spread {
        let ((mut claims, u), at, more) = (self.claims(plan, d, store), starts(plan, d), added(d));
        let (low, high, mut out) = (powers::eq(&u[..6]), powers::eq(&u[6..]), Vec::new());
        for l in 0..d.numbers.len() {
            out.append(&mut self.numbers(plan, &plan.numbers[d.numbers[l]], slot, &low, &high[at[l]..]));
        }
        if slot > 0 {
            return (out, K::ZERO);
        }
        for j in 0..more.len() {
            let (rows, first) = (&self.powers.fixed[more[j].1][more[j].2], at[d.numbers.len() + j]);
            out.push((more[j].0, fixed(rows, plan.count(more[j].0), &low, &high[first..])));
        }
        let c = claims.swap_remove(d.depth);
        out.push((wires(plan, d.list).1, c.0));
        (out, c.1.plus(&K::ONE))
    }
}

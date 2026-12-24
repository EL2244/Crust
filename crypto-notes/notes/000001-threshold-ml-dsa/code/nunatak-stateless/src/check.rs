//! The distributed proofs of a session (specification, section 8).
//!
//! Each of the three parties proves that its messages were true. The relations of a proof are bitsliced planes, one
//! bit a coordinate; coordinate c goes to lane c mod 16, so that every lane has one shape, and nunatak's proof over
//! GF(2^256) runs on the lanes with its five levels. Coins come by Fiat-Shamir from a chain under a salt: h_0 is G'
//! of the salt and the prover's view V_P, and the weights are drawn from V_P and h_0; h_i is G' of the salt, h_(i-1)
//! and the message of level i, and gives the point that follows that level. The salt is held by the prover and its
//! second verifier, so the first verifier, who is sent the coins, cannot test a guess at a message against them.
use crate::Abort;
use crate::adder::Rel;
use crate::code;
use crate::link::read;
use crate::oracle::{Key, View, coin_point, prf, view};
use crate::wiped::Bytes;
use mldsa::Stream;
use nunatak::field::{Field, Gf256};
use nunatak::params::{LANES, LEVELS};
use nunatak::proof::{Coin, First, Prover, Second, Shape, sent};
use zeroize::Zeroize;

/// Bytes of each coin after the first: a point of the field.
pub const COIN_BYTES: usize = 32;
/// Coins of a proof: one for each level and the last point.
pub const COINS: usize = LEVELS + 1;
/// Bytes of the first coin: the digest h_0, whose oracle stream gives the weights.
pub const FIRST_COIN_BYTES: usize = 64;
/// Bytes of all coins of a proof: h_0, then a point for each later level and the last point.
pub const COINS_LEN: usize = FIRST_COIN_BYTES + (COINS - 1) * COIN_BYTES;
/// Bytes of a field element.
pub const FIELD_BYTES: usize = 32;
/// Bytes of an input of the chain of coins beside its message: a salt, a view and a length.
const CHAIN_ROOM: usize = 104;

/// The shape of one lane and the bits of one side's factors and linear parts, lane after lane.
pub struct Lanes {
    /// The shape of every lane.
    pub shape: Shape,
    /// The factors, LANES times the slots of a lane.
    pub factors: Vec<u8>,
    /// The linear parts, LANES times the relations of a lane.
    pub linear: Vec<u8>,
}

impl Drop for Lanes {
    fn drop(&mut self) {
        self.factors.zeroize();
        self.linear.zeroize();
    }
}

/// The lanes of one side of a proof on words times 64 coordinates.
pub fn lanes(rel: &Rel, words: usize) -> Lanes {
    let per_lane = 64 * words / LANES;
    let mut products = Vec::with_capacity(per_lane * rel.products.len());
    for _ in 0..per_lane {
        products.extend_from_slice(&rel.products);
    }
    let mut factors = Vec::with_capacity(64 * words * rel.factors.len());
    let mut linear = Vec::with_capacity(64 * words * rel.linear.len());
    for x in 0..LANES {
        for t in 0..per_lane {
            let c = x + LANES * t;
            let (w, b) = (c / 64, c % 64);
            for f in 0..rel.factors.len() {
                factors.push(((rel.factors[f][w] >> b) & 1) as u8);
            }
            for j in 0..rel.linear.len() {
                linear.push(((rel.linear[j][w] >> b) & 1) as u8);
            }
        }
    }
    Lanes { shape: Shape { products }, factors, linear }
}

/// The chain of coins of one proof. Each step reads the salt, which the first verifier lacks, so that it cannot test
/// a guess at a level's message against the coins that it is sent.
struct Chain {
    salt: Key,
    prover_view: View,
    state: View,
}

impl Drop for Chain {
    fn drop(&mut self) {
        self.salt.zeroize();
        self.prover_view.zeroize();
        self.state.zeroize();
    }
}

impl Chain {
    fn new(salt: &Key, prover_view: &View) -> Chain {
        let mut input = Bytes(Vec::with_capacity(CHAIN_ROOM));
        code::fixed(&mut input.0, salt);
        code::fixed(&mut input.0, prover_view);
        let state = view(b"coins-start", &input.0);
        Chain { salt: *salt, prover_view: *prover_view, state }
    }

    /// The coin of level i: at level 0 the digest h_0, whose oracle stream H'(V_P, h_0) gives the weights, and
    /// else a point.
    fn coin(&self, level: usize) -> Coin<Gf256> {
        if level == 0 {
            return Coin::Oracle(self.prover_view, self.state);
        }
        // The oracle gives 32 bytes, which always decode to the point that it drew.
        Coin::Point(Gf256::from_bytes(&coin_point(&self.state)).unwrap_or(Gf256::zero()))
    }

    fn absorb(&mut self, message: &[u8]) {
        let mut input = Bytes(Vec::with_capacity(CHAIN_ROOM + message.len()));
        code::fixed(&mut input.0, &self.salt);
        code::fixed(&mut input.0, &self.state);
        code::string(&mut input.0, message);
        self.state = view(b"coins", &input.0);
    }
}

/// The bytes that the first verifier is sent of a coin: all of h_0, or a point's 32 bytes.
fn coin_bytes(coin: &Coin<Gf256>) -> Bytes {
    let mut out = Bytes(vec![0u8; COIN_BYTES]);
    match coin {
        Coin::Oracle(_, first) => out = Bytes(first.to_vec()),
        Coin::Weights(seed) => out.0.copy_from_slice(seed),
        Coin::Point(p) => p.to_bytes(&mut out.0),
    }
    out
}

/// The coin of level i from its bytes: h_0 at level 0, under the prover's view, and else a point of the field.
fn coin_of(bytes: &[u8], level: usize, prover_view: &View) -> Result<Coin<Gf256>, Abort> {
    if level == 0 {
        if bytes.len() != FIRST_COIN_BYTES {
            return Err(Abort::Malformed);
        }
        let mut first = [0u8; 64];
        first.copy_from_slice(bytes);
        return Ok(Coin::Oracle(*prover_view, first));
    }
    if bytes.len() != COIN_BYTES {
        return Err(Abort::Malformed);
    }
    match Gf256::from_bytes(bytes) {
        Some(p) => Ok(Coin::Point(p)),
        None => Err(Abort::Malformed),
    }
}

/// The place of coin i in the coins' bytes, and its length.
fn coin_place(level: usize) -> (usize, usize) {
    if level == 0 { (0, FIRST_COIN_BYTES) } else { (FIRST_COIN_BYTES + (level - 1) * COIN_BYTES, COIN_BYTES) }
}

/// The stream that the prover shares with a verifier for one proof.
fn shared(key: &Key, verifier: &[u8], prover_view: &View) -> Stream {
    prf(key, verifier, prover_view)
}

/// A proof: the prover's messages of all levels, for the second verifier, and the coins, for the first.
pub struct Proof {
    /// The levels' messages, one after another.
    pub levels: Bytes,
    /// The coins, COINS of them.
    pub coins: Bytes,
}

/// Bytes of the prover's messages for relations of this side.
pub fn levels_bytes(rel: &Rel, words: usize) -> usize {
    let mut slots = 0;
    for j in 0..rel.products.len() {
        slots += rel.products[j] as usize;
    }
    let counts = sent(slots * 64 * words / LANES);
    let mut total = 0;
    for i in 0..counts.len() {
        total += counts[i] * FIELD_BYTES;
    }
    total
}

/// The prover's proof on both sides of its relations. key_v1 is shared with the first verifier, key_v2 with the
/// second; the salt is held by the prover and the second verifier.
pub fn prove(
    v1: &Rel,
    v2: &Rel,
    words: usize,
    key_v1: &Key,
    key_v2: &Key,
    salt: &Key,
    prover_view: &View,
) -> Result<Proof, Abort> {
    let (one, two) = (lanes(v1, words), lanes(v2, words));
    if one.shape != two.shape {
        return Err(Abort::Malformed);
    }
    let mut prover = Prover::<Gf256>::new(&one.shape, &one.factors, &two.factors)?;
    let mut with_v1 = shared(key_v1, b"proof-v1", prover_view);
    let mut with_v2 = shared(key_v2, b"proof-v2", prover_view);
    let mut chain = Chain::new(salt, prover_view);
    let mut levels = Bytes(Vec::with_capacity(levels_bytes(v1, words)));
    let mut coins = Bytes(Vec::with_capacity(COINS_LEN));
    let (mut ok, mut why) = (true, Abort::Malformed);
    for i in 0..LEVELS {
        if ok {
            let step = prove_level(
                &mut prover,
                &mut chain,
                i,
                &mut with_v1,
                &mut with_v2,
                &mut levels.0,
                &mut coins.0,
            );
            if let Err(e) = step {
                ok = false;
                why = e;
            }
        }
    }
    if !ok {
        return Err(why);
    }
    coins.0.extend_from_slice(&coin_bytes(&chain.coin(LEVELS)).0);
    Ok(Proof { levels, coins })
}

/// One level of the prover: its coin, its message, and the chain past that message.
fn prove_level(
    prover: &mut Prover<Gf256>,
    chain: &mut Chain,
    level: usize,
    with_v1: &mut Stream,
    with_v2: &mut Stream,
    levels: &mut Vec<u8>,
    coins: &mut Vec<u8>,
) -> Result<(), Abort> {
    let coin = chain.coin(level);
    coins.extend_from_slice(&coin_bytes(&coin).0);
    let message = Bytes(prover.level(coin, with_v1, with_v2)?);
    chain.absorb(&message.0);
    levels.extend_from_slice(&message.0);
    Ok(())
}

/// The first verifier's pair (u', z1') on the coins that the prover sent.
pub fn first(
    v1: &Rel,
    words: usize,
    key_v1: &Key,
    prover_view: &View,
    coins: &[u8],
) -> Result<(Gf256, Gf256), Abort> {
    if coins.len() != COINS_LEN {
        return Err(Abort::Malformed);
    }
    let one = lanes(v1, words);
    let mut verifier = First::<Gf256>::new(&one.shape, &one.factors, &one.linear)?;
    let mut with_p = shared(key_v1, b"proof-v1", prover_view);
    let (mut ok, mut why) = (true, Abort::Malformed);
    for i in 0..LEVELS {
        if ok {
            let step = first_level(&mut verifier, coins, i, prover_view, &mut with_p);
            if let Err(e) = step {
                ok = false;
                why = e;
            }
        }
    }
    if !ok {
        return Err(why);
    }
    let (at, len) = coin_place(LEVELS);
    match coin_of(&coins[at..at + len], LEVELS, prover_view)? {
        Coin::Point(rho) => Ok(verifier.finish(rho)?),
        _ => Err(Abort::Malformed),
    }
}

/// One level of the first verifier, on the coin that the prover sent for it.
fn first_level(
    verifier: &mut First<Gf256>,
    coins: &[u8],
    level: usize,
    prover_view: &View,
    with_p: &mut Stream,
) -> Result<(), Abort> {
    let (at, len) = coin_place(level);
    let coin = coin_of(&coins[at..at + len], level, prover_view)?;
    verifier.level(coin, with_p)?;
    Ok(())
}

/// The second verifier's pair (v', z2') on the prover's messages, and the coins that it derived from them.
pub fn second(
    v2: &Rel,
    words: usize,
    key_v2: &Key,
    salt: &Key,
    prover_view: &View,
    levels: &[u8],
) -> Result<((Gf256, Gf256), Bytes), Abort> {
    let two = lanes(v2, words);
    let counts = sent(two.shape.slots());
    let mut verifier = Second::<Gf256>::new(&two.shape, &two.factors, &two.linear)?;
    let mut with_p = shared(key_v2, b"proof-v2", prover_view);
    let mut chain = Chain::new(salt, prover_view);
    let mut coins = Bytes(Vec::with_capacity(COINS_LEN));
    let mut at = 0;
    let (mut ok, mut why) = (true, Abort::Malformed);
    for i in 0..LEVELS {
        if ok {
            let len = counts[i] * FIELD_BYTES;
            let step = second_level(&mut verifier, &mut chain, i, levels, &mut at, len, &mut with_p);
            match step {
                Ok(coin) => coins.0.extend_from_slice(&coin.0),
                Err(e) => {
                    ok = false;
                    why = e;
                }
            }
        }
    }
    if !ok {
        return Err(why);
    }
    if at != levels.len() {
        return Err(Abort::Malformed);
    }
    let last = chain.coin(LEVELS);
    coins.0.extend_from_slice(&coin_bytes(&last).0);
    match last {
        Coin::Point(rho) => Ok((verifier.finish(rho)?, coins)),
        _ => Err(Abort::Malformed),
    }
}

/// One level of the second verifier, on the next len bytes of the prover's messages. It gives the coin that it used.
fn second_level(
    verifier: &mut Second<Gf256>,
    chain: &mut Chain,
    level: usize,
    levels: &[u8],
    at: &mut usize,
    len: usize,
    with_p: &mut Stream,
) -> Result<Bytes, Abort> {
    let message = read(levels, at, len)?;
    let coin = chain.coin(level);
    let used = coin_bytes(&coin);
    verifier.level(coin, message, with_p)?;
    chain.absorb(message);
    Ok(used)
}

/// The test that ends a proof, u' v' = z1' + z2', as a word that is zero exactly if it holds. The word stays secret:
/// the caller joins it with its other tests and opens one verdict.
pub fn misses(u: Gf256, v: Gf256, z1: Gf256, z2: Gf256) -> u64 {
    #[cfg(test)]
    MADE.set(MADE.get() + 1);
    let rest = u.mul(v).sub(z1).sub(z2).0;
    rest[0] | rest[1] | rest[2] | rest[3]
}

/// The comparison of two hashes of coins, as a word that is zero exactly if they are equal. It stays secret too.
pub fn differs(a: &View, b: &View) -> u64 {
    #[cfg(test)]
    MADE.set(MADE.get() + 1);
    let mut diff = 0u8;
    for i in 0..64 {
        diff |= a[i] ^ b[i];
    }
    diff as u64
}

/// A pair of field elements as 64 bytes.
pub fn pair_bytes(pair: &(Gf256, Gf256)) -> [u8; 2 * FIELD_BYTES] {
    let mut out = [0u8; 2 * FIELD_BYTES];
    pair.0.to_bytes(&mut out[..FIELD_BYTES]);
    pair.1.to_bytes(&mut out[FIELD_BYTES..]);
    out
}

/// A pair of field elements from 64 bytes.
pub fn pair_from(bytes: &[u8]) -> Result<(Gf256, Gf256), Abort> {
    if bytes.len() != 2 * FIELD_BYTES {
        return Err(Abort::Malformed);
    }
    match (Gf256::from_bytes(&bytes[..FIELD_BYTES]), Gf256::from_bytes(&bytes[FIELD_BYTES..])) {
        (Some(a), Some(b)) => Ok((a, b)),
        _ => Err(Abort::Malformed),
    }
}

#[cfg(test)]
pub(crate) use tests::MADE;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::adder::{Adder, COMMIT_GROUPS, DEALER, FIRST, Role, SECOND, plan_of, slice};
    use mldsa::Xof;

    thread_local! {
        /// The calls of [misses] and [differs] on this thread.
        pub(crate) static MADE: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
    }

    fn accepts(u: Gf256, v: Gf256, z1: Gf256, z2: Gf256) -> bool {
        misses(u, v, z1, z2) == 0
    }

    #[test]
    fn each_bit_of_a_hash_and_of_the_rest_of_a_test_counts() {
        let (a, u, v) = ([0x5au8; 64], Gf256([3, 5, 7, 9]), Gf256([2, 4, 6, 8]));
        assert_eq!((differs(&a, &a), misses(u, v, u.mul(v).sub(v), v)), (0, 0));
        for bit in 0..512 {
            let mut b = a;
            b[bit / 8] ^= 1 << (bit % 8);
            assert_ne!(differs(&a, &b), 0, "bit {bit}");
        }
        for bit in 0..256 {
            let mut z = u.mul(v).sub(v);
            z.0[bit / 64] ^= 1 << (bit % 64);
            assert_ne!(misses(u, v, z, v), 0, "bit {bit}");
            assert_ne!(misses(u, v, v, z), 0, "bit {bit}");
            // The same bit in a second word does not cancel the first.
            z.0[(bit / 64 + 1) % 4] ^= 1 << (bit % 64);
            assert_ne!(misses(u, v, z, v), 0, "bit {bit}");
        }
    }

    fn values(label: &str, n: usize, width: usize) -> Vec<u32> {
        let mut s = Xof::shake256().with(label.as_bytes()).finish();
        let mut out = vec![0u32; n];
        let mut b = [0u8; 4];
        for c in 0..n {
            s.squeeze(&mut b);
            out[c] = u32::from_le_bytes(b) & ((1u32 << width) - 1);
        }
        out
    }

    fn v(i: usize) -> View {
        view(b"test", &(i as u32).to_le_bytes())
    }

    /// An honest run of the adder, with an optional flip of one of E2's messages at an exchange.
    fn adders(which: usize, words: usize, flip_at: usize) -> [Adder; 3] {
        let plan = plan_of(which);
        let width = plan.width();
        let n = 64 * words;
        let (ia, ib, r) = (values("a", n, width), values("b", n, width), values("r", n, width));
        let (ka, kb) = ([1u8; 32], [2u8; 32]);
        let mut d =
            Adder::new(which, Role::Dealer, words, ka, kb, slice(&ia, width), slice(&ib, width), Vec::new());
        let mut e1 = Adder::new(
            which,
            Role::First,
            words,
            ka,
            [0; 32],
            slice(&ia, width),
            Vec::new(),
            slice(&r, width),
        );
        let mut e2 = Adder::new(
            which,
            Role::Second,
            words,
            [0; 32],
            kb,
            Vec::new(),
            slice(&ib, width),
            slice(&r, width),
        );
        d.deal_round(&v(0));
        e1.deal_round(&v(0));
        e2.receive(d.dealt());
        e2.deal_round(&v(0));
        for e in 1..=plan.exchanges() {
            d.open(e, &v(e));
            let m1 = e1.open(e, &v(e));
            let mut m2 = e2.open(e, &v(e));
            if e == flip_at {
                m2[0] ^= 1 << 5;
            }
            d.deal_products(e);
            e1.deal_products(e);
            e2.receive(d.dealt());
            e2.deal_products(e);
            d.hear(e, &[]);
            e1.hear(e, &m2);
            e2.hear(e, &m1);
        }
        let last = plan.exchanges() + 1;
        d.top(&v(last));
        let t1 = e1.top(&v(last));
        let t2 = e2.top(&v(last));
        e1.hear_top(&t2);
        e2.hear_top(&t1);
        [d, e1, e2]
    }

    /// Runs one proof and gives the verdict of each verifier's test.
    fn verdict(prover: &Adder, v1: &Adder, v2: &Adder, which: usize, words: usize) -> bool {
        let (k1, k2, salt, pv) = ([3u8; 32], [4u8; 32], [5u8; 32], v(99));
        let proof = prove(&prover.rel[which][0], &prover.rel[which][1], words, &k1, &k2, &salt, &pv).unwrap();
        assert_eq!(proof.levels.0.len(), levels_bytes(&prover.rel[which][0], words));
        let one = first(&v1.rel[which][0], words, &k1, &pv, &proof.coins.0).unwrap();
        let (two, coins) = second(&v2.rel[which][1], words, &k2, &salt, &pv, &proof.levels.0).unwrap();
        assert_eq!(coins.0, proof.coins.0);
        accepts(one.0, two.0, one.1, two.1)
    }

    #[test]
    fn true_statements_pass_and_a_false_message_fails_its_provers_proof() {
        let words = 2;
        let [d, e1, e2] = adders(COMMIT_GROUPS, words, 0);
        assert!(verdict(&d, &e1, &e2, DEALER, words));
        assert!(verdict(&e1, &d, &e2, FIRST, words));
        assert!(verdict(&e2, &d, &e1, SECOND, words));
        // E2 flips a bit of its message at exchange 2 but keeps its record: E1's copy of the relation shows the lie.
        let [d, e1, e2] = adders(COMMIT_GROUPS, words, 2);
        assert!(verdict(&d, &e1, &e2, DEALER, words));
        assert!(!verdict(&e2, &d, &e1, SECOND, words));
    }

    /// The state of a chain after one step from the given salt and state.
    fn step(salt: Key, state: View, message: &[u8]) -> View {
        let mut chain = Chain { salt, prover_view: v(1), state };
        chain.absorb(message);
        chain.state
    }

    #[test]
    fn the_chain_reads_its_salt_its_state_and_every_byte_of_a_message() {
        let start = Chain::new(&[1; 32], &v(1)).state;
        assert_eq!(Chain::new(&[1; 32], &v(1)).state, start);
        assert_ne!(Chain::new(&[2; 32], &v(1)).state, start);
        assert_ne!(Chain::new(&[1; 32], &v(2)).state, start);
        let message = [7u8; 96];
        let next = step([1; 32], start, &message);
        assert_eq!(step([1; 32], start, &message), next);
        assert_ne!(step([2; 32], start, &message), next);
        assert_ne!(step([1; 32], v(3), &message), next);
        for at in 0..message.len() {
            let mut other = message;
            other[at] ^= 1;
            assert_ne!(step([1; 32], start, &other), next, "byte {at}");
        }
    }

    #[test]
    fn each_element_of_a_level_moves_the_coins_after_it_and_no_others() {
        // A prover that knew a point before it fixed the levels below it could meet the last test on a false
        // statement, so each point must follow every earlier message.
        let words = 1;
        let [_, e1, e2] = adders(COMMIT_GROUPS, words, 0);
        let (k1, k2, salt, pv) = ([3u8; 32], [4u8; 32], [5u8; 32], v(8));
        let proof = prove(&e1.rel[FIRST][0], &e1.rel[FIRST][1], words, &k1, &k2, &salt, &pv).unwrap();
        let (_, coins) = second(&e2.rel[FIRST][1], words, &k2, &salt, &pv, &proof.levels.0).unwrap();
        assert_eq!(coins.0, proof.coins.0);
        let counts = sent(lanes(&e2.rel[FIRST][1], words).shape.slots());
        let mut start = 0;
        for level in 0..LEVELS {
            // One byte of each element, and the first and the last byte of the level.
            let mut places = vec![0, FIELD_BYTES * counts[level] - 1];
            for element in 0..counts[level] {
                places.push(FIELD_BYTES * element + (7 * element + level) % FIELD_BYTES);
            }
            for place in places {
                let mut bad = proof.levels.0.clone();
                bad[start + place] ^= 0x10;
                let (_, moved) = second(&e2.rel[FIRST][1], words, &k2, &salt, &pv, &bad).unwrap();
                for coin in 0..COINS {
                    let (at, len) = coin_place(coin);
                    let same = moved.0[at..at + len] == coins.0[at..at + len];
                    assert_eq!(same, coin <= level, "level {level}, byte {place}, coin {coin}");
                }
            }
            start += FIELD_BYTES * counts[level];
        }
        assert_eq!(start, proof.levels.0.len());
    }

    #[test]
    fn the_streams_of_a_proof_read_the_provers_view_and_the_verifier() {
        let first_bytes = |verifier: &[u8], view: &View| {
            let mut out = [0u8; 32];
            shared(&[3; 32], verifier, view).squeeze(&mut out);
            out
        };
        let one = first_bytes(b"proof-v1", &v(1));
        assert_eq!(first_bytes(b"proof-v1", &v(1)), one);
        assert_ne!(first_bytes(b"proof-v1", &v(2)), one);
        assert_ne!(first_bytes(b"proof-v2", &v(1)), one);
    }

    #[test]
    fn a_changed_level_or_coin_is_refused() {
        let words = 1;
        let [d, e1, e2] = adders(COMMIT_GROUPS, words, 0);
        let (k1, k2, salt, pv) = ([3u8; 32], [4u8; 32], [5u8; 32], v(7));
        let proof = prove(&e1.rel[FIRST][0], &e1.rel[FIRST][1], words, &k1, &k2, &salt, &pv).unwrap();
        let one = first(&d.rel[FIRST][0], words, &k1, &pv, &proof.coins.0).unwrap();
        let mut bad = proof.levels.0.clone();
        bad[40] ^= 1;
        let (two, _) = second(&e2.rel[FIRST][1], words, &k2, &salt, &pv, &bad).unwrap();
        assert!(!accepts(one.0, two.0, one.1, two.1));
        // A changed h_0, and a changed point of a later level, each fail the test.
        for place in [3, FIRST_COIN_BYTES + 3, FIRST_COIN_BYTES + 2 * COIN_BYTES + 5] {
            let mut coins = proof.coins.0.clone();
            coins[place] ^= 1;
            let one = first(&d.rel[FIRST][0], words, &k1, &pv, &coins).unwrap();
            let (two, _) = second(&e2.rel[FIRST][1], words, &k2, &salt, &pv, &proof.levels.0).unwrap();
            assert!(!accepts(one.0, two.0, one.1, two.1), "byte {place}");
        }
        assert!(second(&e2.rel[FIRST][1], words, &k2, &salt, &pv, &proof.levels.0[1..]).is_err());
    }

    #[test]
    fn a_first_coin_has_64_bytes() {
        for n in [0, 32, 63, 64, 65] {
            assert_eq!(coin_of(&vec![1; n], 0, &[2; 64]).is_ok(), n == 64, "{n} bytes");
        }
    }

    #[test]
    fn two_like_faults_of_a_hash_do_not_cancel() {
        let mut b = [0; 64];
        b[..2].fill(1);
        assert_ne!(differs(&[0; 64], &b), 0);
    }
}

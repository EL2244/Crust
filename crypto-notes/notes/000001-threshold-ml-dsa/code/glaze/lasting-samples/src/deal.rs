//! For tests alone: a dealer of stores, as Lemma X8 describes the store.
use crate::member::Member;
use crate::params::{COLUMNS, DEGREE, Form};
use crate::samples::{On, Toward, digit_q};
use crate::store::Store;
use crate::zq::{Sum, Zq};
use mldsa::keccak::{Stream, Xof};
use moulin_core::secret::Secret;

fn stream(seed: &[u8; 32], name: &str, a: usize, b: usize) -> Stream {
    Xof::turbo_shake256(1).with(seed).with(&[a as u8, b as u8]).with(name.as_bytes()).finish()
}

/// Uniform residues up to a distance that tests do not see, with no branch on them.
fn residues(s: &mut Stream, count: usize) -> Vec<Zq> {
    let mut bytes = vec![0u8; 17 * count];
    s.squeeze(&mut bytes);
    let low = |b: &[u8]| u128::from_le_bytes(b[..16].try_into().expect("16 bytes"));
    bytes.chunks(17).map(|b| Zq::from_words(low(b), b[16] as u64 & 15)).collect()
}

/// A quick generator for the long lists of a deal. It is not secure.
struct Quick(u64);

impl Quick {
    fn on(mut s: Stream) -> Quick {
        let mut b = [0u8; 8];
        s.squeeze(&mut b);
        Quick(u64::from_le_bytes(b))
    }

    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let x = (self.0 ^ self.0 >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let x = (x ^ x >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        x ^ x >> 31
    }

    /// Sums of four uniform values, scaled to a deviation of so many tenths.
    fn spread(&mut self, tenths: i64, count: usize) -> Vec<i32> {
        let mut one = |_| {
            let x = self.next();
            let sum = (x & 0xffff) + (x >> 16 & 0xffff) + (x >> 32 & 0xffff) + (x >> 48);
            ((sum as i64).wrapping_sub(131_070).wrapping_mul((tenths * 11_351) >> 12).wrapping_add(1 << 19)
                >> 20) as i32
        };
        (0..count).map(&mut one).collect()
    }

    fn residues(&mut self, count: usize) -> Vec<Zq> {
        let mut one = |_| Zq::from_words(self.next() as u128 | (self.next() as u128) << 64, self.next() & 15);
        (0..count).map(&mut one).collect()
    }
}

/// Ten times the deviation of an entry of a long tag.
fn tenths(form: &Form) -> i64 {
    let [deep, low] = form.depths().map(|d| 1i64 << d);
    let squares = |from: i64, to: i64| (from..to).map(|x| x * x).sum::<i64>();
    (1327 * 1327 * (low * low * squares(-deep / 2, deep / 2) + squares(0, low))).isqrt()
}

/// sk and then its products, as integers.
fn key(form: &Form, seed: &[u8; 32]) -> Vec<i64> {
    let mut bytes = vec![0u8; form.keyed()];
    stream(seed, "key", 0, 0).squeeze(&mut bytes);
    let mut v: Vec<i64> = bytes.iter().map(|&b| (b & 1) as i64 - (b >> 1 & 1) as i64).collect();
    for a in 0..form.rank() {
        for b in a..form.rank() {
            let mut wide = [0i64; 2 * DEGREE];
            for i in 0..DEGREE {
                for j in 0..DEGREE {
                    wide[i + j] = wide[i + j].wrapping_add(v[DEGREE * a + i].wrapping_mul(v[DEGREE * b + j]));
                }
            }
            v.extend((0..DEGREE).map(|i| wide[i].wrapping_sub(wide[DEGREE + i])));
        }
    }
    v
}

/// The stores of all N members, and sk.
pub fn stores(form: Form, members: &[Member], seed: &[u8; 32]) -> (Vec<Store>, Vec<i64>) {
    let (n, t, mut v) = (members.len(), members[0].threshold(), key(&form, seed));
    let (mut name, mut sid) = ([0u8; 64], [0u8; 64]);
    stream(seed, "name", 0, 0).squeeze(&mut name);
    stream(seed, "sid", 0, 0).squeeze(&mut sid);
    (name, sid) = (ct::open(name), ct::open(sid));
    let powers = |j: usize| {
        (0..t).map(move |e| Zq::from_u64(j as u64 + 1).pow(moulin_mpc::ring::I192::from_i64(e as i64)))
    };
    let powers: Vec<Vec<Zq>> = (0..n).map(|j| powers(j).collect()).collect();
    let (mut shares, mut s) = (vec![vec![Zq::ZERO; v.len()]; n], stream(seed, "shares", 0, 0));
    for x in 0..v.len() {
        let mut poly = residues(&mut s, t);
        poly[0] = Zq::from_i64(v[x]);
        for j in 0..n {
            let mut sum = Sum::ZERO;
            (0..t).for_each(|e| sum.add_product(&poly[e], &powers[j][e]));
            shares[j][x] = sum.reduce();
        }
    }
    let store = |(m, share): (&Member, Vec<Zq>)| Store {
        form,
        key: *m.key(),
        party: m.party(),
        threshold: t,
        name,
        sid,
        share: Secret::new(share),
        own: Secret::new(Quick::on(stream(seed, "own", m.party(), 0)).spread(132, form.long())),
        provers: Vec::new(),
        verifiers: Vec::new(),
        own_key: Box::new(zeroize::Zeroizing::new(*m.pair(m.party()))),
    };
    let mut out: Vec<Store> = members.iter().zip(shares).map(store).collect();
    let (long, bits) = (form.long(), form.digit());
    for j in 0..n {
        for h in (0..n).filter(|&h| h != j) {
            let mut s = Quick::on(stream(seed, "pair", j, h));
            let digit = |_| ((s.next() >> (64 - bits)) as i32).wrapping_sub(1 << (bits - 1));
            let digits: Vec<i32> = (0..COLUMNS).map(digit).collect();
            let (tags, joined) = (s.spread(tenths(&form), COLUMNS * long), s.residues(form.keyed()));
            let (own, share, whole) = (&out[j].own, &out[j].share, digit_q(&digits));
            let key = |x: usize| digits[x / long].wrapping_mul(own[x % long]).wrapping_sub(tags[x]);
            let keys = Secret::new((0..tags.len()).map(key).collect());
            let sums = Secret::new((0..joined.len()).map(|x| joined[x] + whole * share[x]).collect());
            out[j].provers.push(Toward { long: Secret::new(tags), joined: Secret::new(joined) });
            out[h].verifiers.push(On { digits: Secret::new(digits), long: keys, joined: sums });
        }
    }
    v.truncate(form.keyed());
    (out, v)
}

/// N members with no signing key.
pub fn members(threshold: usize, parties: usize, seed: &[u8; 32]) -> Vec<Member> {
    let pair = |i: usize, j: usize| {
        let mut key = [0u8; 32];
        stream(seed, "pair key", i.min(j), i.max(j)).squeeze(&mut key);
        key
    };
    let keys = |i| (0..parties).map(|j| pair(i, j)).collect::<Vec<_>>();
    (0..parties).map(|i| Member::made([7; 64], i, threshold, &keys(i)).expect("a member")).collect()
}

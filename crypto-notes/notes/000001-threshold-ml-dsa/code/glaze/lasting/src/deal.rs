//! For tests alone: a dealer of stores, as Lemma T describes the store.
use crate::code::{self, Table};
use crate::columns::{Prover, Verifier};
use crate::member::Member;
use crate::params::{COLUMNS, DEGREE, Form};
use crate::store::Store;
use crate::trees::{self, Names, Punctured};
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
        provers: Vec::new(),
        verifiers: Vec::new(),
        own: Box::new(zeroize::Zeroizing::new(*m.pair(m.party()))),
    };
    let mut out: Vec<Store> = members.iter().zip(shares).map(store).collect();
    let depth = form.digit();
    for j in 0..n {
        let rows = code::encode(&out[j].share[..form.keyed()]);
        for h in (0..n).filter(|&h| h != j) {
            let (names, mut s) = (Names::new(&sid, j, h, 0), stream(seed, "pair", j, h));
            let (mut roots, mut digits, mut paths) = (vec![0u8; 32 * COLUMNS], Vec::new(), Vec::new());
            s.squeeze(&mut roots);
            let (tags, mut keys) = (residues(&mut s, rows.data.len()), Table::zero(rows.rows));
            for c in 0..COLUMNS {
                let digit = ct::open((s.byte() as u16 | (s.byte() as u16) << 8) & ((1 << depth) - 1));
                let root = roots[32 * c..32 * (c + 1)].try_into().expect("a node");
                paths.extend(trees::path(&names, depth, c, root, digit));
                digits.push(ct::secret(digit));
                for at in c * rows.rows..(c + 1) * rows.rows {
                    keys.data[at] = Zq::from_u64(digit as u64) * rows.data[at] - tags[at];
                }
            }
            let tags = Table { rows: rows.rows, data: Secret::new(tags) };
            out[j].provers.push(Prover { names, depth, roots: Secret::new(roots), tags });
            let held = Punctured { digits: Secret::new(digits), paths: Secret::new(paths) };
            out[h].verifiers.push(Verifier { names: Names::new(&sid, j, h, 0), depth, held, keys });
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

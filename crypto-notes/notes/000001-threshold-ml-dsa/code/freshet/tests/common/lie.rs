//! What cheaters do to votes, and arithmetic that tests do beside the crate.
use super::{Committee, Final, Session};
use freshet::decode::nearest;
use freshet::holding::carry;
use freshet::lock::value_at;
use freshet::members::head;
use freshet::notarization::statement;
use freshet::setting::{LOCKS, SPICE_LEN, TAG_LEN};
use freshet::table::extension;
use freshet::{Digest, FINAL_LEN, Holding, Opened, Rows, SALT_LEN, Setting, Shares, Table, label};
use mldsa::Q;
use mldsa::ring::{add, mul, sub};
use quorum_lock::field::{BYTES, Elem, ZERO, decode, encode, mul_add, scale_add};
use range_keys::share::{blend, lagrange, sub_values};
use range_keys::wire::{get_values, put_values};

pub type Votes = Vec<(usize, Vec<u8>)>;

pub fn first_votes(s: &mut Session, m: &[u8], voters: &[usize]) -> Votes {
    voters.iter().map(|&i| (i, s.holdings[i - 1].notarize(&s.table, m).unwrap())).collect()
}

pub fn second_votes(s: &mut Session, m: &[u8], opened: &Opened, voters: &[usize]) -> Votes {
    voters.iter().map(|&i| (i, s.holdings[i - 1].finalize(&s.table, m, opened).unwrap())).collect()
}

pub fn order(votes: &Votes) -> Vec<usize> {
    votes.iter().map(|v| v.0).collect()
}

/// Reads votes until the first lock opens. It gives the rows, the notarization and the number of votes read.
pub fn gather_first(
    c: &Committee,
    tab: &Digest,
    m: &[u8],
    votes: &Votes,
) -> (Rows, Option<(Vec<u8>, usize)>) {
    let mut rows = Rows::new(&c.setting, tab, m);
    for (read, (i, vote)) in votes.iter().enumerate() {
        rows.add(&c.setting, *i, vote).unwrap();
        if let Some((mut out, who)) = rows.open(&c.setting, &order(votes)) {
            let check = |i| &votes.iter().find(|v| v.0 == i).unwrap().1[..32];
            out.extend(c.list(&who, |i| statement(tab, check(i), m)));
            return (rows, Some((out, read + 1)));
        }
    }
    (rows, None)
}

/// Reads votes until the signature forms.
pub fn gather_second(
    table: &Table,
    m: &[u8],
    opened: &Opened,
    votes: &Votes,
    coins: u8,
) -> (Shares, Option<Final>) {
    let mut shares = Shares::new(&table.setting, &table.tab, m);
    for (read, (i, vote)) in votes.iter().enumerate() {
        shares.add(&table.setting, *i, vote).unwrap();
        if let Some((bytes, missed)) = shares.assemble(table, opened, &[coins; 32], &order(votes)) {
            let decodings = shares.decodings;
            return (shares, Some(Final { bytes, read: read + 1, missed, decodings }));
        }
    }
    (shares, None)
}

pub fn element(seed: u32) -> Elem {
    std::array::from_fn(|k| mul(seed + 3, 1_000_003 * (k as u32 + 1) % Q))
}

pub fn encoded(elements: &[Elem]) -> Vec<u8> {
    let mut out = Vec::new();
    elements.iter().for_each(|a| encode(a, &mut out));
    out
}

/// The place of the row in a vote of this lock.
pub fn row_at(lock: u8) -> usize {
    SPICE_LEN + if lock == 0 { 32 } else { 24 }
}

pub fn row_of(s: &Setting, lock: u8, vote: &[u8]) -> Vec<Elem> {
    decode(vote, row_at(lock), s.f + 1).unwrap()
}

/// The polynomial plus shift times the product of Y - x over these points, which are as many as its degree.
pub fn bent(poly: &[Elem], points: &[usize], shift: &Elem) -> Vec<Elem> {
    let mut z = vec![1];
    for &x in points {
        z.push(0);
        for k in (0..z.len()).rev() {
            z[k] = sub(if k > 0 { z[k - 1] } else { 0 }, mul(x as u32, z[k]));
        }
    }
    poly.iter().zip(z).map(|(a, w)| scale_add(shift, w, a)).collect()
}

/// The liars send rows that are true at the fooled points alone, and tags that fit each other's rows.
pub fn false_rows(s: &Setting, dig: &Digest, lock: u8, votes: &mut Votes, liars: &[usize], fooled: &[usize]) {
    let at = row_at(lock);
    for (i, vote) in votes.iter_mut().filter(|v| liars.contains(&v.0)) {
        let row = bent(&row_of(s, lock, vote), fooled, &element(*i as u32));
        vote[at..at + s.row_len()].copy_from_slice(&encoded(&row));
    }
    let rows: Vec<_> =
        votes.iter().filter(|v| liars.contains(&v.0)).map(|v| (v.0, row_of(s, lock, &v.1))).collect();
    for (i, vote) in votes.iter_mut().filter(|v| liars.contains(&v.0)) {
        for (j, row) in &rows {
            let tag =
                label::tag(dig, lock, &vote[at - SPICE_LEN..at], *i as u8, *j as u8, &value_at(row, *i));
            let place = at + s.row_len() + TAG_LEN * (j - 1);
            vote[place..place + TAG_LEN].copy_from_slice(&tag);
        }
    }
}

pub fn padded(s: &Setting, vote: &[u8]) -> Vec<u32> {
    get_values(&vote[vote.len() - s.share_len()..], 256 * s.groups).unwrap()
}

/// The liars move their shares to a rival polynomial, which meets the true one at the fooled points.
pub fn false_shares(s: &Setting, votes: &mut Votes, liars: &[usize], fooled: &[usize]) {
    for (i, vote) in votes.iter_mut().filter(|v| liars.contains(&v.0)) {
        let z = fooled.iter().fold(1, |z, &x| mul(z, sub(*i as u32, x as u32)));
        let moved = |(k, v): (usize, &u32)| add(*v, mul(z, mul(k as u32 + 1, 7_654_321)));
        let values: Vec<u32> = padded(s, vote).iter().enumerate().map(moved).collect();
        vote.truncate(vote.len() - s.share_len());
        put_values(vote, &values);
    }
}

/// The shares without their pads, for one who knows the opened polynomial.
pub fn in_clear(s: &Setting, dig: &Digest, keys: &[Elem], votes: &Votes) -> Vec<Vec<u32>> {
    let clear = |(i, vote): &(usize, Vec<u8>)| {
        let mut values = padded(s, vote);
        sub_values(&mut values, &label::pad(dig, *i as u8, &value_at(keys, *i), 256 * s.groups));
        values
    };
    votes.iter().map(clear).collect()
}

/// The finalization that e + 1 shares in clear give, if the hints can be set. The salt is left to the caller.
pub fn sign_from(table: &Table, opened: &Opened, points: &[u32], shares: &[Vec<u32>]) -> Option<Vec<u8>> {
    let s = &table.setting;
    let ch = opened.challenge(table).unwrap();
    let mut z = [[0; 256]; 5];
    for r in 0..5 {
        let weights = lagrange(points, Q - 1 - (r % s.slots) as u32);
        z[r].copy_from_slice(&blend(shares, &weights, 256 * (r / s.slots), 256));
    }
    let (a, b) = (ch.entry.shift as usize % 512, ch.entry.shift as usize / 512);
    z[0][a % 256] = if a >= 256 { sub(z[0][a % 256], 1) } else { add(z[0][a % 256], 1) };
    z[1][b] = add(z[1][b], 1);
    let mut out = vec![0; FINAL_LEN];
    let key = &table.keys[ch.place / table.terms.span];
    key.assemble(&ch.c_tilde, &z, &ch.entry.w1, &mut out[SALT_LEN..]).then_some(out)
}

/// The place of the record of a view in a holding.
pub fn record_at(table: &Table, place: usize) -> usize {
    97 + table.setting.share_len() * table.keys.len() + table.setting.record_len() * place
}

/// The place of column k in a record.
pub fn column_at(s: &Setting, k: usize) -> usize {
    LOCKS * s.row_len() + BYTES * s.t * k
}

/// The value at X = 0 of a party's column of the first lock.
pub fn first_key(table: &Table, holding: &Holding, place: usize, dig: &Digest) -> Elem {
    let s = &table.setting;
    let parts = decode(holding.bytes(), record_at(table, place) + column_at(s, 0), 3 * s.t).unwrap();
    let alpha = label::multipliers(dig);
    let mix =
        |b: usize| mul_add(&parts[2 * s.t + b], &alpha[1], &mul_add(&parts[s.t + b], &alpha[0], &parts[b]));
    carry(&(0..s.t).map(mix).collect::<Vec<_>>(), &extension(s, &table.base)[0])
}

/// The polynomial of degree f through f + 1 values.
pub fn through(s: &Setting, points: &[usize], values: &[Elem]) -> Vec<Elem> {
    let x: Vec<u32> = points.iter().map(|&i| i as u32).collect();
    let mut out = vec![ZERO; s.f + 1];
    for k in 0..9 {
        let y: Vec<u32> = values.iter().map(|a| a[k]).collect();
        nearest(s, &x, &y, s.f).unwrap().iter().enumerate().for_each(|(e, &v)| out[e][k] = v);
    }
    out
}

/// A notarization on any polynomial. Honest signers sign their own check, and the liars the check that fits.
pub fn forged(
    c: &Committee,
    tab: &Digest,
    m: &[u8],
    poly: &[Elem],
    honest: &Votes,
    liars: &[usize],
) -> Vec<u8> {
    let dig = label::digest(tab, m);
    let mut who: Vec<usize> = order(honest).into_iter().chain(liars.iter().copied()).collect();
    who.sort();
    let check = |i: usize| match honest.iter().find(|v| v.0 == i) {
        Some(vote) => vote.1[..32].to_vec(),
        None => label::check(&dig, 0, i as u8, &value_at(poly, i)),
    };
    assert_eq!(head(&c.setting, &who).len(), c.setting.list_len(0));
    [&tab[..], &encoded(poly), &c.list(&who, |i| statement(tab, &check(i), m))].concat()
}

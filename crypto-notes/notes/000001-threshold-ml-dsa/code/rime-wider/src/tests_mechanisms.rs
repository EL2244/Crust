//! Tests of refusals on which the proof rests, each beside a control, and of mechanisms that hide a value.
//! tests.rs and tests/ test a state's owner and the specification's (V1), (V3) and (V8) to (V11), with the
//! own digest at (V8) alone. A test that recomputes a value follows the specification with its own hash call.
use crate::Abort;
use crate::Group;
use crate::KeyGen;
use crate::Next;
use crate::Parties;
use crate::Party;
use crate::Signer;
use crate::accept;
use crate::coordinator::Session;
use crate::ext;
use crate::ext::KEM;
use crate::family;
use crate::keycheck;
use crate::keygen::IDENTITY;
use crate::keygen::SIGNATURE;
use crate::pack;
use crate::padded;
use crate::params::Estimates;
use crate::params::FILTER;
use crate::params::K;
use crate::params::L;
use crate::params::RESPONSE;
use crate::params::Row;
use crate::params::TAU;
use crate::params::Test;
use crate::params::WEIGHT;
use crate::parts;
use crate::piece;
use crate::piece::Long;
use crate::piece::Vector;
use crate::sets;
use crate::share;
use crate::steer;
use mldsa::Poly;
use mldsa::Q;
use mldsa::Set::MlDsa65;
use mldsa::Xof;
use mldsa::ring;
use num_bigint::BigInt;

/// H of the specification: cSHAKE256 under "rime-wider/" and the label, on the parts one after the other.
fn h(label: &str, parts: &[&[u8]], len: usize) -> Vec<u8> {
    let mut x = Xof::cshake256(b"", format!("rime-wider/{label}").as_bytes());
    for part in parts {
        x.absorb(part);
    }
    let mut out = vec![0; len];
    x.finish().squeeze(&mut out);
    out
}

/// Sample of the specification, on the stream H(label, parts).
fn sample(shape: &gauss::Shape, label: &str, parts: &[&[u8]]) -> Vector {
    let bytes = h(label, parts, 136 * shape.blocks());
    let blocks: Vec<gauss::Block> = bytes.chunks(136).map(|b| b.try_into().unwrap()).collect();
    let (x, good) = piece::draw(shape, &blocks);
    assert!(good);
    x.0.to_vec()
}

fn ramp() -> Row {
    Row::find(7, 10, 0).unwrap()
}

fn groups() -> Row {
    Row::find_form(2, 3, 10, 0, false).unwrap()
}

fn ramp_rows() -> Vec<Row> {
    let sizes = [(7, 10, 0), (9, 13, 0), (13, 19, 0), (17, 25, 0), (17, 25, 30_000)];
    sizes.iter().map(|&(t, n, family)| Row::find(t, n, family).unwrap()).collect()
}

/// The bound b, its denominator d, the cells of a unit and the table of a row on a matched table.
fn matched(row: &Row) -> (u64, u64, u64, Vec<u64>) {
    let Test::Matched { bound, over, cells, table } = &row.test else { panic!("a matched table") };
    (*bound, *over, *cells, table.clone())
}

/// The seeds of n parties and their enrolments.
fn enrolled(n: usize, label: u8) -> (Vec<[u8; 64]>, Vec<Vec<u8>>) {
    let seeds: Vec<[u8; 64]> =
        (0..n).map(|i| harness::seed::fixed("mechanisms", 256 * u64::from(label) + i as u64)).collect();
    let keys = seeds.iter().map(crate::enrol).collect();
    (seeds, keys)
}

/// The seed of a party's ML-KEM key.
fn kem_seed(seed: &[u8; 64]) -> [u8; 64] {
    h("sub-seed-64", &[seed, b"kem"], 64).try_into().unwrap()
}

/// A dealer's key.
struct Dealt {
    row: Row,
    seeds: Vec<[u8; 64]>,
    keys: Vec<Vec<u8>>,
    record: Vec<u8>,
    parcels: Vec<Vec<u8>>,
}

impl Dealt {
    /// The key that a dealer makes from the bytes run for the parties of a label.
    fn new(row: &Row, label: u8, run: u8) -> Dealt {
        let (seeds, keys) = enrolled(row.parties(), label);
        let (record, parcels) = crate::deal(row, &keys, &[run; 64]).unwrap();
        Dealt { row: row.clone(), seeds, keys, record, parcels }
    }
    fn group(&self) -> Group {
        Group::read_row(&self.record, self.row.clone()).unwrap()
    }
    /// The seeds in the parcel of party i.
    fn held(&self, i: Party) -> Vec<u8> {
        let parcel = &self.parcels[usize::from(i) - 1];
        let shared = ext::decaps(&kem_seed(&self.seeds[usize::from(i) - 1]), &parcel[..KEM]);
        let pad = h("parcel-pad", &[&shared.0[..]], parcel.len() - KEM);
        parcel[KEM..parcel.len() - 64 - 32].iter().zip(pad).map(|(a, b)| a ^ b).collect()
    }
    /// Party i on these seeds, before the key check.
    fn on(&self, i: Party, held: &[u8]) -> Signer {
        Signer::unchecked(self.group(), i, held).unwrap()
    }
    fn parties(&self) -> Vec<Signer> {
        (1..=self.row.n).map(|i| Signer::assemble(self.group(), i, &self.held(i)).unwrap()).collect()
    }
    /// A parcel for party i with no seal, which anyone can make from public values: these seeds, with a tag that names
    /// this head and this party.
    fn parcel(&self, i: Party, held: &[u8], head: &crate::Digest, named: Party) -> Vec<u8> {
        let (mut out, shared) = ext::encaps(&self.keys[usize::from(i) - 1][IDENTITY..], &[9; 32]);
        let plain = [held, &crate::hash::seeds_tag(head, named, held)].concat();
        let pad = h("parcel-pad", &[&shared.0[..]], plain.len());
        out.extend(plain.iter().zip(pad).map(|(a, b)| a ^ b));
        out
    }
    /// The record, with the digest of this parcel at the place of party i.
    fn listing(&self, i: Party, parcel: &[u8]) -> Vec<u8> {
        let mut record = self.record.clone();
        let at = record.len() - 64 * usize::from(self.row.n - i + 1);
        record[at..at + 64].copy_from_slice(&h("parcel", &[parcel], 64));
        record
    }
    /// The parcel with the seal that names this record and this party, under the key that party i decapsulates.
    fn sealed(&self, i: Party, parcel: &[u8], record: &[u8], named: Party) -> Vec<u8> {
        let shared = ext::decaps(&kem_seed(&self.seeds[usize::from(i) - 1]), &parcel[..KEM]);
        let gid = h("group", &[record], 64);
        [parcel, &h("record-tag", &[&shared.0[..], &named.to_le_bytes(), &gid], 32)].concat()
    }
    /// The four loads of a parcel with no seal, once the record lists it and the seal fits.
    fn loads_listed(&self, i: Party, parcel: &[u8]) -> [Option<Abort>; 4] {
        let record = self.listing(i, parcel);
        self.loads(i, &record, &self.keys, &self.sealed(i, parcel, &record, i))
    }
    /// The refusals, or None, of the four ways in which party i loads a parcel: Signer::load, parts::load, and
    /// parts::load_checking on one signer set and on two.
    fn loads(&self, i: Party, record: &[u8], keys: &[Vec<u8>], parcel: &[u8]) -> [Option<Abort>; 4] {
        let seed = &self.seeds[usize::from(i) - 1];
        let all = sets::all(self.row.n, self.row.t);
        let mine: Vec<Parties> = all.into_iter().filter(|&s| sets::has(s, i)).collect();
        [
            Signer::load(&self.row, seed, i, record, keys, parcel).err(),
            parts::load(&self.row, seed, i, record, keys, parcel).err(),
            parts::load_checking(&self.row, seed, i, record, keys, parcel, &mine[..1]).err(),
            parts::load_checking(&self.row, seed, i, record, keys, parcel, &mine[..2]).err(),
        ]
    }
}

#[test]
fn a_parcel_loads_only_under_its_digest_in_the_record() {
    // Anyone can seal seeds of its own to party 2 under a tag that verifies. The digest in the record alone refuses it.
    let d = Dealt::new(&ramp(), 1, 1);
    let chosen = h("test", &[b"chosen seeds"], d.held(2).len());
    let forged = d.parcel(2, &chosen, &d.group().head, 2);
    let sealed = d.sealed(2, &forged, &d.record, 2);
    assert_eq!(d.loads(2, &d.record, &d.keys, &sealed), [Some(Abort::Coordinator); 4]);
    // Controls: the dealer's parcel loads, and the forged one loads under a record that lists its digest.
    assert_eq!(d.loads(2, &d.record, &d.keys, &d.parcels[1]), [None; 4]);
    assert_eq!(d.loads_listed(2, &forged), [None; 4]);
}

#[test]
fn a_parcel_loads_only_under_the_record_that_its_seal_names() {
    // A carrier changes the digest of another party's parcel, which neither the own digest nor the tag reads.
    let d = Dealt::new(&ramp(), 1, 2);
    let (parcel, end) = (&d.parcels[1], d.parcels[1].len() - 32);
    for j in [1, 3, 10] {
        let copy = d.listing(j, b"another parcel");
        assert_eq!(d.loads(2, &copy, &d.keys, parcel), [Some(Abort::Coordinator); 4], "party {j}");
        // Control: the holder of the shared key can seal the parcel to the copy.
        assert_eq!(d.loads(2, &copy, &d.keys, &d.sealed(2, &parcel[..end], &copy, 2)), [None; 4]);
    }
    // A changed first or last byte of the seal, a seal for another party, and none.
    for at in [end, end + 31] {
        let mut changed = parcel.clone();
        changed[at] ^= 1;
        assert_eq!(d.loads(2, &d.record, &d.keys, &changed), [Some(Abort::Coordinator); 4]);
    }
    let moved = d.sealed(2, &parcel[..end], &d.record, 3);
    assert_eq!(d.loads(2, &d.record, &d.keys, &moved), [Some(Abort::Coordinator); 4]);
    assert_eq!(d.loads(2, &d.record, &d.keys, &parcel[..end]), [Some(Abort::Malformed); 4]);
    assert!(d.sealed(2, &parcel[..end], &d.record, 2) == *parcel);
}

#[test]
fn a_record_loads_only_for_the_row_and_the_count_that_the_party_trusts() {
    // A deal on the other row for ten parties, with the true enrolments and a parcel that opens.
    let (mut d, other) = (Dealt::new(&ramp(), 5, 1), Dealt::new(&groups(), 5, 1));
    assert_eq!(d.loads(2, &other.record, &d.keys, &other.parcels[1]), [Some(Abort::Malformed); 4]);
    assert_eq!(other.loads(2, &other.record, &d.keys, &other.parcels[1]), [None; 4]);
    // A record of the row that names a list of another count, with the tag and the seal made to fit.
    let (held, at) = (d.held(2), d.record.len() - 64 * 11);
    for count in [9, 11, 10] {
        d.keys.resize(count, crate::enrol(&[7; 64]));
        d.record[at..at + 64].copy_from_slice(&h("enrolments", &[&d.keys.concat()], 64));
        let want = if count == 10 { None } else { Some(Abort::Refused) };
        assert_eq!(d.loads_listed(2, &d.parcel(2, &held, &d.group().head, 2)), [want; 4], "{count}");
    }
    // A row with no key check loads by parts::load alone.
    let bare = Row::groups(5, 7, [20 * 256, 2 * 256], &[(1, 0, [200 * 256, 20 * 256])]).unwrap();
    let d = Dealt::new(&bare, 5, 1);
    let no = Some(Abort::Refused);
    assert_eq!(d.loads(2, &d.record, &d.keys, &d.parcels[1]), [no, None, no, no]);
}

#[test]
fn a_parcel_loads_only_under_its_tag() {
    let d = Dealt::new(&ramp(), 2, 1);
    let (held, head) = (d.held(2), d.group().head);
    let under_listing = |parcel: &[u8]| d.loads_listed(2, parcel);
    let end = KEM + held.len() + 64;
    // One bit of a seed or of the tag changed under the pad, with the record's digest and the seal made to fit.
    for at in [KEM, KEM + held.len() - 1, KEM + held.len(), KEM + held.len() + 63] {
        let mut changed = d.parcels[1][..end].to_vec();
        changed[at] ^= 1;
        assert_eq!(under_listing(&changed), [Some(Abort::Nobody); 4], "byte {at}");
    }
    // The party's parcel of another key for the same enrolments, and a tag that names another party.
    let other = Dealt::new(&ramp(), 2, 2);
    assert_eq!(under_listing(&other.parcels[1][..end]), [Some(Abort::Nobody); 4]);
    assert_eq!(under_listing(&d.parcel(2, &held, &head, 3)), [Some(Abort::Nobody); 4]);
    // Controls: the same seeds under the tag of this head and this party, and the other key's parcel under its record.
    assert_eq!(under_listing(&d.parcel(2, &held, &head, 2)), [None; 4]);
    assert_eq!(d.loads(2, &other.record, &d.keys, &other.parcels[1]), [None; 4]);
}

#[test]
fn a_record_loads_only_for_the_enrolments_that_the_party_trusts() {
    // The network puts its own enrolment at place 5 on the way to the dealer. Party 2's parcel opens all the same.
    let mut d = Dealt::new(&ramp(), 3, 1);
    let trusted = d.keys.clone();
    d.keys[4] = crate::enrol(&[7; 64]);
    (d.record, d.parcels) = crate::deal(&d.row, &d.keys, &[1; 64]).unwrap();
    assert_eq!(d.loads(2, &d.record, &trusted, &d.parcels[1]), [Some(Abort::Refused); 4]);
    // Control: a party that trusts the list that the dealer served loads.
    assert_eq!(d.loads(2, &d.record, &d.keys, &d.parcels[1]), [None; 4]);
}

#[test]
fn a_record_loads_only_under_the_numbers_of_its_row() {
    // A build whose row has another number under the same five bytes.
    let mut other = ramp();
    other.hidden += 1;
    let d = Dealt::new(&other, 4, 1);
    assert_eq!(other.name(), ramp().name());
    assert_eq!(Group::read(&d.record).err(), Some(Abort::Malformed));
    assert_eq!(Group::read_row(&d.record, ramp()).err(), Some(Abort::Malformed));
    // A record that carries the row's digest under another name.
    let mut renamed = d.record.clone();
    renamed[4] ^= 1;
    assert_eq!(Group::read_row(&renamed, other.clone()).err(), Some(Abort::Malformed));
    // Controls: the record reads under its own row, and with the digest of the built-in row it reads under that.
    assert!(Group::read_row(&d.record, other).is_ok());
    let mut fitted = d.record.clone();
    fitted[5..69].copy_from_slice(&ramp().digest());
    assert!(Group::read(&fitted).is_ok());
}

#[test]
fn the_digest_of_a_row_follows_each_of_its_numbers() {
    type Change = fn(&mut Row);
    let both: [Change; 13] = [
        |r| r.t += 1,
        |r| r.f += 1,
        |r| r.family += 1,
        |r| r.grid += 1,
        |r| r.variance += 1,
        |r| r.bits += 1,
        |r| r.hidden += 1,
        |r| r.attempts += 1,
        |r| r.piece[0].0 += 1,
        |r| r.piece[1].1 += 1,
        |r| r.noise[0].1 += 1,
        |r| r.noise[1].0 += 1,
        |r| r.test = Test::None,
    ];
    let mut changed = Vec::new();
    // The third row has a family, so that a change of its size keeps the five bytes of its name.
    for row in [ramp(), groups(), Row::find(17, 25, 30_000).unwrap()] {
        for change in both {
            let mut r = row.clone();
            change(&mut r);
            changed.push(r);
        }
        changed.push(row);
    }
    let (Estimates::Every { size, beta }, (b, d, m, table)) = (ramp().estimates, matched(&ramp())) else {
        panic!()
    };
    for a in 0..4 {
        let mut moved = [i64::from(size), beta[0], beta[1], beta[2]];
        moved[a] += 1;
        let estimates = Estimates::Every { size: moved[0] as u16, beta: [moved[1], moved[2], moved[3]] };
        changed.push(Row { estimates, ..ramp() });
    }
    for a in 0..5 {
        let (mut numbers, mut entries) = ([b, d, m], table.to_vec());
        match a {
            0..3 => numbers[a] += 1,
            3 => entries[0] ^= 1,
            _ => *entries.last_mut().unwrap() ^= 1,
        }
        let test = Test::Matched { bound: numbers[0], over: numbers[1], cells: numbers[2], table: entries };
        changed.push(Row { test, ..ramp() });
    }
    for a in 0..5 {
        let mut r = groups();
        let Estimates::Family { sizes, fixed } = &mut r.estimates else { panic!() };
        match a {
            0 => *fixed += 1,
            1 => sizes[0].size += 1,
            2 => sizes[0].count += 1,
            3 => sizes[0].noise[0].0 += 1,
            _ => sizes[0].noise[1].1 += 1,
        }
        changed.push(r);
        let mut r = groups();
        let Test::Own { ln_mz, nom, tilt, off, nb } = &mut r.test else { panic!() };
        match a {
            0 => *ln_mz += 1,
            1 => *nom += 1,
            2 => *tilt += 1,
            3 => *off += 1,
            _ => *nb += 1,
        }
        changed.push(r);
    }
    let digests: std::collections::BTreeSet<_> = changed.iter().map(Row::digest).collect();
    assert_eq!(digests.len(), changed.len());
    // Control: a copy of a row has its digest.
    assert_eq!(ramp().clone().digest(), ramp().digest());
}

/// a_0 and a_1^2 + .. + a_127^2 of KeyCheck, from the products of each coefficient with each other.
fn correlations(r: &Long) -> (BigInt, BigInt) {
    let mut a = [0i128; 128];
    for l in 0..L + K {
        let weight = if l < 5 { 1 } else { 32 };
        let support: Vec<usize> = (0..256).filter(|&j| r[l][j] != 0).collect();
        for &j in &support {
            for d in 0..128 {
                let turned = if j + d < 256 { r[l][j + d] } else { -r[l][j + d - 256] };
                a[d] += weight * i128::from(r[l][j]) * i128::from(turned);
            }
        }
    }
    (BigInt::from(a[0]), a[1..].iter().map(|&x| BigInt::from(x) * x).sum())
}

/// Steps 3 and 4 of KeyCheck at the variance v, with the numbers that the specification prints.
fn fits(row: &Row, v: u64, a: &(BigInt, BigInt)) -> bool {
    let (b, d, _, _) = matched(row);
    let (d2, scale) = (BigInt::from(d * d), BigInt::from(share::scale(row)));
    let room: BigInt = BigInt::from(32 * b * b) * (v - 2 * 1183 * 1183) * &scale * &scale - 49 * &d2 * &a.0;
    room >= BigInt::from(0) && &room * &room >= 4 * 1250 * &d2 * &d2 * &a.1
}

/// The largest x below 2^40 for which a test holds, if it holds at 0 and up to some x alone.
fn largest(holds: impl Fn(u64) -> bool) -> u64 {
    (0..40).rev().fold(0, |x, bit| if holds(x | 1 << bit) { x | 1 << bit } else { x })
}

/// The vector with the value x times the sign at each listed polynomial and place.
fn spikes(x: i64, at: &[(usize, usize, i64)]) -> Long {
    let mut r = vec![[0i64; 256]; L + K];
    for &(l, j, sign) in at {
        r[l][j] = sign * x;
    }
    r
}

/// The largest x at which the spikes pass the specification's check.
fn edge(row: &Row, at: &[(usize, usize, i64)]) -> i64 {
    largest(|x| fits(row, row.variance, &correlations(&spikes(x as i64, at)))) as i64
}

#[test]
fn each_term_of_the_matched_key_check_decides_at_its_edge() {
    let shapes: [&[(usize, usize, i64)]; 9] = [
        // One coefficient has no other lag: in the first part, and in the second, which weighs 32 times as much.
        &[(0, 0, 1)],
        &[(L - 1, 255, -1)],
        &[(L, 0, 1)],
        &[(L + K - 1, 255, -1)],
        // Two meet at the lags 1 and 127, which count, and at 128, which cancels.
        &[(0, 0, 1), (0, 1, 1)],
        &[(L, 3, 1), (L, 130, -1)],
        &[(1, 0, 1), (1, 128, 1)],
        // A pair across the wrap cancels a pair before it, and so does a pair of another polynomial.
        &[(2, 0, 1), (2, 1, 1), (2, 255, 1)],
        &[(2, 0, 1), (2, 1, 1), (3, 0, 1), (3, 1, -1)],
    ];
    for row in ramp_rows() {
        let edges = shapes.map(|at| edge(&row, at));
        for (at, x) in shapes.iter().zip(edges) {
            assert!(keycheck::passes(&row, &spikes(x, at)), "{at:?} at {x}");
            assert!(!keycheck::passes(&row, &spikes(x + 1, at)), "{at:?} past {x}");
        }
        // The edges lie where each term puts them: 49 x^2, 32 times that, and 98 x^2 with and without sqrt(5000) x^2.
        let ratio = |a: usize| (edges[0] as f64 / edges[a] as f64).powi(2);
        let lagged = 2.0 + 5000f64.sqrt() / 49.0;
        let expected = [1.0, 1.0, 32.0, 32.0, lagged, 32.0 * lagged, 2.0, lagged + 1.0, 4.0];
        for a in 0..shapes.len() {
            assert!((ratio(a) / expected[a] - 1.0).abs() < 1e-4, "shape {a}: {}", ratio(a));
        }
    }
}

#[test]
fn the_matched_key_check_refuses_a_coefficient_out_of_range() {
    // On the rows as built a coefficient of 2^30 is already too long, so the range shows only on wider nonces.
    let mut row = Row::find(17, 25, 0).unwrap();
    assert!(!keycheck::passes(&row, &spikes(1 << 30, &[(0, 0, 1)])));
    row.variance *= 256;
    for (l, j) in [(0, 0), (L - 1, 255), (L, 0), (L + K - 1, 255)] {
        for sign in [1, -1] {
            let at = [(l, j, sign)];
            assert!(edge(&row, &at) > (1 << 30) + 1);
            assert!(keycheck::passes(&row, &spikes(1 << 30, &at)));
            assert!(!keycheck::passes(&row, &spikes((1 << 30) + 1, &at)));
            assert!(!keycheck::passes(&row, &spikes(1 << 40, &at)));
        }
    }
}

#[test]
fn a_coefficient_at_the_end_of_the_range_keeps_its_sign() {
    let mut row = Row::find(17, 25, 0).unwrap();
    row.variance *= 512;
    // Two pairs at lag 1, each of a coefficient of size 2^30 and of y: they add up under equal signs, and else cancel.
    let pairs = |signs: [i64; 2], y: u64| {
        let mut r = spikes(1 << 30, &[(L, 0, signs[0]), (L + 1, 0, signs[1])]);
        (r[L][1], r[L + 1][1]) = (y as i64, y as i64);
        r
    };
    let y = largest(|y| fits(&row, row.variance, &correlations(&pairs([1, 1], y))));
    assert!(0 < y && y < 1 << 30, "{y}");
    for signs in [[1, 1], [-1, -1], [1, -1], [-1, 1]] {
        assert!(keycheck::passes(&row, &pairs(signs, y)), "{signs:?}");
        assert_eq!(keycheck::passes(&row, &pairs(signs, y + 1)), signs[0] != signs[1], "{signs:?}");
    }
}

#[test]
fn the_key_check_reads_the_weight_and_the_bound_that_steering_enforces() {
    let (mut at_bound, mut past_bound) = (false, false);
    for n in 0..40_000u32 {
        let c = mldsa::sample::challenge(MlDsa65, &h("test", &[&n.to_le_bytes()], 48));
        assert_eq!(c.iter().filter(|&&x| x != 0).count() as i128, TAU);
        let mut r = vec![[0i64; 256]; L + K];
        r[0] = c.map(|x| i64::from(ring::centre(x)));
        let spread = correlations(&r).1;
        assert_eq!(all_live::parts::admissible(&c), spread <= BigInt::from(FILTER), "challenge {n}");
        at_bound |= spread == BigInt::from(FILTER);
        past_bound |= spread == BigInt::from(FILTER + 1);
        if at_bound && past_bound {
            return;
        }
    }
    panic!("no challenge met the bound from both sides");
}

#[test]
fn rime_s_own_key_check_refuses_a_long_rest() {
    let d = Dealt::new(&groups(), 5, 1);
    let p = d.on(1, &d.held(1));
    let rest = p.share(0b111).1.0.to_vec();
    // Control: the rest of an honest key passes.
    assert!(keycheck::passes(&d.row, &rest));
    // A quarter longer it fails, though each coefficient stays in the range that the row's nb sets.
    let longer: Long = rest.iter().map(|x| x.map(|v| v * 5 / 4)).collect();
    let Test::Own { nb, .. } = d.row.test else { panic!("Rime's test") };
    assert!((0..L + K).all(|l| longer[l].iter().all(|v| v.abs() * if l < L { 1 } else { 4 } < 1 << nb)));
    assert!(!keycheck::passes(&d.row, &longer));
    // Either part alone can make it fail.
    for part in [0..L, L..L + K] {
        let mut one = rest.clone();
        part.for_each(|l| one[l] = rest[l].map(|v| v * 3 / 2));
        assert!(!keycheck::passes(&d.row, &one));
    }
    // A coefficient that would wrap to a short one in 32 bits.
    for (l, step) in [(0, 1i64 << 32), (0, -1 << 32), (L, 1 << 32), (L + K - 1, -1 << 32)] {
        let mut wrapped = rest.clone();
        wrapped[l][7] += step;
        assert!(!keycheck::passes(&d.row, &wrapped));
    }
}

#[test]
fn load_refuses_a_rest_that_fails_in_one_signer_set_alone() {
    // A rest does not depend on V. For a party, the least V at which all its rests pass is set by one signer set, and
    // one step below it that set alone fails. The sets go in blocks of 24, and each block takes its turn.
    let mut met = [false; 4];
    for run in 0..20 {
        let d = Dealt::new(&ramp(), 6, run);
        for i in 1..=10 {
            let held = d.held(i);
            let p = d.on(i, &held);
            let least = |s: &Parties| {
                let a = correlations(&p.share(*s).1.0);
                2 * 1183 * 1183 + 1 + largest(|v| !fits(&d.row, 2 * 1183 * 1183 + v, &a))
            };
            let need: Vec<u64> = p.sets().iter().map(least).collect();
            assert_eq!(need.len(), 84);
            let top = *need.iter().max().unwrap();
            let place = need.iter().position(|&v| v == top).unwrap();
            if !met[place / 24] && need.iter().filter(|&&v| v == top).count() == 1 {
                met[place / 24] = true;
                let at = |v: u64| {
                    let mut g = d.group();
                    g.row.variance = v;
                    Signer::assemble(g, i, &held).err()
                };
                assert_eq!(at(top - 1), Some(Abort::Check), "party {i}, set {place}");
                assert_eq!(at(top), None, "party {i}, set {place}");
            }
            if met == [true; 4] {
                return;
            }
        }
    }
    panic!("a block never held the longest rest");
}

#[test]
fn load_runs_rime_s_own_key_check() {
    let d = Dealt::new(&groups(), 7, 1);
    let mut g = d.group();
    let Test::Own { nom, .. } = &mut g.row.test else { panic!("Rime's test") };
    *nom = *nom * 4 / 5;
    assert_eq!(Signer::assemble(g, 1, &d.held(1)).err(), Some(Abort::Check));
    assert_eq!(Signer::assemble(d.group(), 1, &d.held(1)).err(), None);
}

/// Seeds for the pieces of party 1 that make its rest in the set of parties 1 to T long. Whoever knows the salt before
/// it picks the seeds, which the order of key generation prevents, can take for each piece in turn the best of some
/// seeds, by what the piece and the noises that it settles add to the sum of one polynomial of the rest.
fn long_seeds(g: &Group) -> Vec<u8> {
    let (row, s) = (&g.row, (1u64 << g.row.t) - 1);
    let Estimates::Every { beta, .. } = &row.estimates else { panic!("a ramp") };
    let places = sets::holding(&g.holders, 1);
    let held: Vec<Parties> = places.iter().map(|&m| g.holders[m]).collect();
    let all = family::groups(row);
    let (of_piece, of_noise) = (piece::piece_shape(row), piece::noise_shape(row));
    let sum = |x: Vector| x[L].iter().map(|&v| i64::from(v)).sum::<i64>();
    let mut seeds = vec![0u8; 32 * held.len()];
    for m in 0..held.len() {
        let k = sets::size(held[m] & s) as i64;
        let weight = (1 << WEIGHT) / k - share::piece_weight(row, k);
        let settles = |a: &usize| sets::has(all[*a], 1) && sets::holding(&held, all[*a]).last() == Some(&m);
        let settled: Vec<usize> = (0..all.len()).filter(settles).collect();
        let mut score = |try_: u8| {
            seeds[32 * m..32 * m + 2].copy_from_slice(&[m as u8, try_]);
            let place = (places[m] as u64).to_le_bytes();
            let mut out =
                weight * sum(sample(&of_piece, "piece", &[&seeds[32 * m..32 * m + 32], &g.salt, &place]));
            for &a in &settled {
                let key = h("group-key", &[&all[a].to_le_bytes(), &common(&held, &seeds, all[a])], 32);
                let noise = sample(&of_noise, "noise", &[&key, &g.salt, &(a as u64).to_le_bytes()]);
                out -= beta[sets::size(all[a] & s) - 1] * sum(noise);
            }
            out
        };
        let best = (0..32).max_by_key(|&t| score(t)).unwrap();
        seeds[32 * m + 1] = best;
    }
    seeds
}

/// Common(G): the seeds of the held pieces whose holder sets contain the group.
fn common(held: &[Parties], seeds: &[u8], group: Parties) -> Vec<u8> {
    let places = (0..held.len()).filter(|&m| held[m] & group == group);
    places.flat_map(|m| seeds[32 * m..32 * m + 32].to_vec()).collect()
}

#[test]
fn a_dealt_share_that_fails_the_key_check_does_not_load() {
    let d = Dealt::new(&ramp(), 8, 1);
    let g = d.group();
    let load = |held: &[u8]| d.loads_listed(1, &d.parcel(1, held, &g.head, 1));
    assert_eq!(load(&long_seeds(&g)), [Some(Abort::Check); 4]);
    // Control: the dealer's own seeds in the same kind of parcel.
    assert_eq!(load(&d.held(1)), [None; 4]);
}

#[test]
fn a_party_signs_only_in_signer_sets_on_which_its_check_ran() {
    let d = Dealt::new(&ramp(), 9, 1);
    let all = sets::all(10, 7);
    let reveals = |p: &Signer, s: Parties| {
        let (committed, sent) = p.commit(&[1; 48]).unwrap();
        let request = [&s.to_le_bytes(), &sent[..64], &[0; 64 * 6], &sent[64..]].concat();
        p.reveal(committed, &request, b"", b"").err()
    };
    for count in [1, 2] {
        let p =
            parts::load_checking(&d.row, &d.seeds[0], 1, &d.record, &d.keys, &d.parcels[0], &all[..count])
                .unwrap();
        assert_eq!(reveals(&p, all[count]), Some(Abort::Refused));
        assert_eq!(reveals(&p, all[count - 1]), None);
    }
    // A list with a set of another size, or one that lacks the party, fails the check. Control: the party's own sets.
    let p = d.on(1, &d.held(1));
    assert!([0b11_1111, 0b1111_1111, 0b1111_1110].iter().all(|&s| !p.checked_in(&[all[0], s])));
    assert!(p.checked_in(&all[..2]));
    // A row with no key check has no sessions.
    let bare = Row::groups(5, 7, [20 * 256, 2 * 256], &[(1, 0, [200 * 256, 20 * 256])]).unwrap();
    let d = Dealt::new(&bare, 9, 1);
    assert_eq!(d.on(1, &d.held(1)).commit(&[1; 48]).err(), Some(Abort::Refused));
}

#[test]
fn a_dealer_s_bytes_give_another_key_for_another_row_or_list() {
    let d = Dealt::new(&ramp(), 9, 1);
    let mut other = ramp();
    other.hidden += 1;
    let rho = |record: &[u8]| record[69..101].to_vec();
    assert!(rho(&d.record) != rho(&Dealt::new(&other, 9, 1).record));
    assert!(rho(&d.record) != rho(&Dealt::new(&ramp(), 8, 1).record));
    assert!(rho(&d.record) != rho(&Dealt::new(&ramp(), 9, 2).record));
    // Control: the same bytes, row and list.
    assert!(d.record == Dealt::new(&ramp(), 9, 1).record);
}

/// The body of an entry, without its signature.
fn body(entry: &[u8]) -> Vec<u8> {
    entry[..entry.len() - SIGNATURE].to_vec()
}

/// A run of key generation among all parties, which a test takes round by round.
struct Run {
    seeds: Vec<[u8; 64]>,
    description: Vec<u8>,
    states: Vec<KeyGen>,
    /// The entries of the round that is due, and that round.
    entries: Vec<Vec<u8>>,
    round: usize,
    /// The entries of each round before it.
    past: Vec<Vec<Vec<u8>>>,
    /// The record and the certificate, once the key stands.
    key: Option<(Vec<u8>, Vec<u8>)>,
}

impl Run {
    fn start(row: &Row, label: u8, fresh: u8) -> Run {
        let (seeds, keys) = enrolled(row.parties(), label);
        let description = crate::describe(row, &keys).unwrap();
        let start = |i: usize| KeyGen::start(&seeds[i], i as Party + 1, &description, &[fresh; 32]).unwrap();
        let (states, entries) = (0..seeds.len()).map(start).unzip();
        Run { seeds, description, states, entries, round: 1, past: Vec::new(), key: None }
    }
    /// Gives each party its reply, and lists the parties that refuse.
    fn deliver(&mut self, replies: &[Vec<u8>]) -> Vec<(Party, Abort)> {
        self.past.push(std::mem::take(&mut self.entries));
        self.round += 1;
        let mut refusals = Vec::new();
        for (j, k) in std::mem::take(&mut self.states).into_iter().enumerate() {
            match k.reply(&replies[j]) {
                Ok(Next::Send(k, entry)) => {
                    self.states.push(*k);
                    self.entries.push(entry);
                }
                Ok(Next::Done(_, record, certificate)) => self.key = Some((record, certificate)),
                Err(e) => refusals.push((j as Party + 1, e)),
            }
        }
        refusals
    }
    /// Relays all entries to all parties.
    fn step(&mut self) -> Vec<(Party, Abort)> {
        self.deliver(&vec![self.entries.concat(); self.seeds.len()])
    }
    /// Goes on, with no refusal, until the entries of this round are due; past round 8 the key stands.
    fn until(&mut self, round: usize) {
        while self.round < round {
            assert_eq!(self.step(), [], "round {}", self.round - 1);
        }
    }
}

/// The values in a body of round 5, less the pad of a seed.
fn unpadded(did: &[u8], view: &[u8], j: Party, body: &[u8], sd: &[u8]) -> Vec<u8> {
    let pad = h("contribution-pad", &[did, view, &j.to_le_bytes(), sd], body.len() - 64);
    body[64..].iter().zip(pad).map(|(a, b)| a ^ b).collect()
}

/// The refusals of all ten parties, each with the same reason.
fn all_refuse(e: Abort) -> Vec<(Party, Abort)> {
    (1..=10).map(|i| (i, e)).collect()
}

/// What an honest run at 7 of 10 on the fresh bytes 1 leaves.
struct Honest {
    seeds: Vec<[u8; 64]>,
    description: Vec<u8>,
    rounds: Vec<Vec<Vec<u8>>>,
    /// The key of the pair i, j as party i derives it.
    pairs: Vec<Vec<[u8; 32]>>,
    record: Vec<u8>,
    certificate: Vec<u8>,
}

fn honest() -> Honest {
    let mut run = Run::start(&ramp(), 10, 1);
    run.until(2);
    let pairs = run.states.iter().map(|k| (1..=10).map(|j| k.pair_key(j)).collect()).collect();
    run.until(9);
    let (record, certificate) = run.key.unwrap();
    Honest { seeds: run.seeds, description: run.description, rounds: run.past, pairs, record, certificate }
}

impl Honest {
    fn did(&self) -> Vec<u8> {
        h("description-for-pads", &[&self.description], 64)
    }
    /// view_r of the specification.
    fn view(&self, r: usize) -> Vec<u8> {
        (1..=r).fold(self.did(), |view, a| h("view", &[&view, &[a as u8], &self.rounds[a - 1].concat()], 64))
    }
    /// The body of party j's entry of round r.
    fn body(&self, r: usize, j: Party) -> Vec<u8> {
        body(&self.rounds[r - 1][usize::from(j) - 1])
    }
    /// The opening of party j: its values of round 5 less the pad of the seed that it sent in round 7, then this seed.
    fn opening(&self, j: Party) -> Vec<u8> {
        let sd = self.body(7, j);
        [unpadded(&self.did(), &self.view(4), j, &self.body(5, j), &sd), sd].concat()
    }
    /// The seed that party i draws for the piece at a place.
    fn seed(&self, i: Party, place: usize) -> Vec<u8> {
        let run = h("run", &[&self.seeds[usize::from(i) - 1], &self.did(), &[1; 32]], 64);
        h("draw", &[&run, b"seed", &(place as u64).to_le_bytes()], 32)
    }
    /// The certificate that all parties would give a record if they signed it unseen.
    fn certify(&self, record: &[u8]) -> Vec<u8> {
        let (did, first) = (self.did(), self.view(1));
        let kid = h("key-identifier", &[&did, &first, &record[69..101], &h("group", &[record], 64)], 64);
        let mut out = first;
        for j in 1..=10u16 {
            let identity =
                h("sub-seed", &[&self.seeds[usize::from(j) - 1], b"identity"], 32).try_into().unwrap();
            let message = h("entry", &[&did, &kid, &[8], &j.to_le_bytes()], 64);
            out.extend(ext::sign(&identity, b"rime-wider/keygen", &message, &[0; 32]).unwrap());
        }
        out
    }
}

#[test]
fn a_share_that_fails_the_key_check_ends_key_generation_before_the_party_certifies() {
    // Round 1 does not depend on the seeds, so a second run on the same bytes has the first one's salt. Party 1 deals
    // every piece that it holds.
    let g = Group::read(&honest().record).unwrap();
    let mut run = Run::start(&ramp(), 10, 1);
    run.states[0].seeds_mut().copy_from_slice(&long_seeds(&g));
    run.until(7);
    let refusals = run.step();
    assert_eq!(refusals.first(), Some(&(1, Abort::Check)));
    assert!(refusals.iter().all(|r| r.1 == Abort::Check), "{refusals:?}");
    // Control: other seeds, chosen with no aim, give a key.
    let mut run = Run::start(&ramp(), 10, 1);
    run.states[0].seeds_mut().copy_from_slice(&h("test", &[b"seeds"], 32 * 84));
    run.until(9);
}

#[test]
fn a_party_refuses_a_reply_in_which_its_own_body_is_another() {
    // In round 1 the view is the description's hash, so party 4's entry from another run still verifies. The other
    // parties take it, which shows that no signature refuses it.
    let mut run = Run::start(&ramp(), 11, 1);
    run.entries[3] = Run::start(&ramp(), 11, 2).entries[3].clone();
    assert_eq!(run.step(), [(4, Abort::Coordinator)]);
    // In a later round, another body under the party's own signature.
    let mut run = Run::start(&ramp(), 11, 1);
    run.until(5);
    let own = body(&run.entries[3]);
    // The test covers the commitment and the padded values.
    for at in [0, 64, own.len() - 1] {
        let mut run = Run::start(&ramp(), 11, 1);
        run.until(5);
        let mut other = own.clone();
        other[at] ^= 1;
        run.entries[3] = run.states[3].resign(other);
        run.states[3].resign(own.clone());
        assert_eq!(run.step(), [(4, Abort::Coordinator)], "byte {at}");
    }
    // Control: the run with each entry in its place.
    Run::start(&ramp(), 11, 1).until(6);
}

#[test]
fn a_coin_must_open_its_commitment() {
    let opened = |change: fn(&mut Vec<u8>)| {
        let mut run = Run::start(&ramp(), 12, 1);
        run.until(4);
        let mut coin = body(&run.entries[9]);
        change(&mut coin);
        run.entries[9] = run.states[9].resign(coin);
        run.step()
    };
    // Party 10 signs another coin, as it could once it has seen the others. Control: its own coin, signed again.
    assert_eq!(opened(|coin| coin[31] ^= 128), all_refuse(Abort::Party(10)));
    assert_eq!(opened(|_| ()), []);
    // Party 2 copies party 3's commitment, and then its coin.
    let mut run = Run::start(&ramp(), 12, 1);
    let copied = [&run.entries[2][..64], &body(&run.entries[1])[64..]].concat();
    run.entries[1] = run.states[1].resign(copied);
    run.until(4);
    run.entries[1] = run.states[1].resign(body(&run.entries[2]));
    assert_eq!(run.step(), all_refuse(Abort::Party(2)));
}

#[test]
fn an_opening_s_image_must_have_entries_below_q() {
    // Party 2 commits to an opening with a chosen last entry, so the commitment opens and the range alone decides.
    let with_entry = |x: u32| {
        let mut run = Run::start(&ramp(), 13, 1);
        run.until(5);
        let at = ramp().fraction_len();
        run.entries[1] = run.states[1].recommit(|opening| {
            let mut image = pack::take(&opening[at..], 23, K);
            image[K - 1][255] = x;
            pack::put(&image, 23, opening, at);
        });
        run.until(7);
        run.step()
    };
    assert_eq!(with_entry(Q), all_refuse(Abort::Party(2)));
    assert_eq!(with_entry(Q - 1), []);
}

#[test]
fn the_echo_fails_where_one_party_s_view_differs() {
    // Party 2 signs two entries for one round. The coordinator shows the second to party 1 alone, or, as the control,
    // to all parties. The next round's signatures are over the views.
    let next_round = |round: usize, alone: bool| {
        let mut run = Run::start(&ramp(), 14, 1);
        run.until(round);
        let first = body(&run.entries[1]);
        let mut second = first.clone();
        *second.last_mut().unwrap() ^= 1;
        let mut other = run.entries.clone();
        other[1] = run.states[1].resign(second);
        let mut replies = vec![other.concat(); 10];
        if alone {
            run.states[1].resign(first);
            replies[1..].fill(run.entries.concat());
        }
        assert_eq!(run.deliver(&replies), []);
        run.step()
    };
    for round in [1, 5] {
        // Party 1 finds that party 2's echo fails, and all others that party 1's does. After round 5 no party opens.
        let mut expected = all_refuse(Abort::Party(1));
        expected[0].1 = Abort::Party(2);
        assert_eq!(next_round(round, true), expected, "round {round}");
        assert_eq!(next_round(round, false), [], "round {round}");
    }
}

#[test]
fn a_relying_party_refuses_a_record_of_another_origin_row_or_key() {
    let run = honest();
    let check =
        |record: &[u8], certificate: &[u8]| crate::check_record(&run.description, record, certificate).err();
    let origin = |record: &[u8]| record.len() - 64 * 11..record.len() - 64 * 10;
    let with_origin = |mut record: Vec<u8>| {
        let at = origin(&record);
        record[at].copy_from_slice(&run.did());
        record
    };
    // Control: the run's record under its certificate.
    assert_eq!(check(&run.record, &run.certificate), None);
    // The origin copied beside another key, and one bit changed in each part of the record after its row: rho, t1, t0,
    // phi, the salt and the last digest.
    let copied = with_origin(Dealt::new(&ramp(), 10, 1).record);
    assert_eq!(check(&copied, &run.certificate), Some(Abort::Refused));
    for at in [69, 101, 69 + 1952, 69 + 1952 + 2496, origin(&run.record).start - 1, run.record.len() - 1] {
        let mut changed = run.record.clone();
        changed[at] ^= 1;
        assert_eq!(check(&changed, &run.certificate), Some(Abort::Refused), "byte {at}");
    }
    // A certificate that names another run, lacks the last signature, repeats one or runs on.
    let (mut renamed, mut repeated, end) =
        (run.certificate.clone(), run.certificate.clone(), run.certificate.len());
    renamed[0] ^= 1;
    repeated.copy_within(64..64 + SIGNATURE, end - SIGNATURE);
    let longer = [&run.certificate[..], &[0]].concat();
    for certificate in [&renamed[..], &repeated, &longer, &run.certificate[..end - SIGNATURE]] {
        assert_eq!(check(&run.record, certificate), Some(Abort::Refused));
    }
    // A record that names another origin, and one of another row for ten parties, though all parties signed them.
    let mut moved = run.record.clone();
    moved[origin(&run.record).start] ^= 1;
    assert_eq!(check(&moved, &run.certify(&moved)), Some(Abort::Refused));
    let other = with_origin(Dealt::new(&groups(), 10, 1).record);
    assert_eq!(check(&other, &run.certify(&other)), Some(Abort::Malformed));
    // The name or the digest of another row on a record of the right length.
    for at in [0, 4, 5, 68] {
        let mut renamed = run.record.clone();
        renamed[at] ^= 1;
        assert_eq!(check(&renamed, &run.certificate), Some(Abort::Malformed), "byte {at}");
    }
    // Control: a record with this origin and row passes once all parties have signed it.
    assert_eq!(check(&copied, &run.certify(&copied)), None);
}

/// The places, from 0, at which the tests below put a fault: the first, one inside and the last alone, then pairs.
const FAULTS: [&[usize]; 5] = [&[0], &[4], &[9], &[0, 9], &[3, 6]];

#[test]
fn a_description_is_refused_at_its_first_fault() {
    let (_, keys) = enrolled(10, 15);
    let refusal = |keys: &[Vec<u8>]| crate::describe(&ramp(), keys).err();
    assert_eq!(refusal(&keys), None);
    for places in FAULTS {
        let first = Some(Abort::Party(places[0] as Party + 1));
        let (mut short, mut invalid) = (keys.clone(), keys.clone());
        for &j in places {
            short[j].pop();
            invalid[j][IDENTITY..IDENTITY + 2].fill(255);
        }
        assert_eq!(refusal(&short), first);
        assert_eq!(refusal(&invalid), first);
        assert_eq!(crate::deal(&ramp(), &short, &[1; 64]).err(), first);
        assert_eq!(crate::deal(&ramp(), &invalid, &[1; 64]).err(), first);
    }
    // A repeat of either key names nobody at any two places, and the earlier of a repeat and an invalid key decides.
    for (j, k) in [(0, 1), (2, 5), (0, 9), (8, 9)] {
        for part in [0..IDENTITY, IDENTITY..IDENTITY + KEM] {
            let mut repeated = keys.clone();
            repeated[k][part.clone()].copy_from_slice(&keys[j][part]);
            assert_eq!(refusal(&repeated), Some(Abort::Nobody));
            let other = if k == 9 { 6 } else { 7 };
            repeated[other][IDENTITY..IDENTITY + 2].fill(255);
            let expected = if other < k { Abort::Party(other as Party + 1) } else { Abort::Nobody };
            assert_eq!(refusal(&repeated), Some(expected));
        }
    }
}

#[test]
fn key_generation_names_the_first_party_whose_value_fails() {
    for places in FAULTS {
        let first = Abort::Party(places[0] as Party + 1);
        // Signatures in round 1, coins in round 4 and openings in round 7, each from a run that is honest up to there.
        for round in [1, 4, 7] {
            let mut run = Run::start(&ramp(), 16, 1);
            run.until(round);
            for &j in places {
                if round == 1 {
                    *run.entries[j].last_mut().unwrap() ^= 1;
                } else {
                    let mut changed = body(&run.entries[j]);
                    *changed.last_mut().unwrap() ^= 1;
                    run.entries[j] = run.states[j].resign(changed);
                }
            }
            assert_eq!(run.step(), all_refuse(first), "round {round}");
        }
    }
}

#[test]
fn runs_whose_dealers_repeat_their_bytes_give_two_keys_on_the_same_seeds() {
    // Party 10 deals no piece, and it alone draws new bytes for the second run.
    let (seeds, keys) = enrolled(10, 18);
    let description = crate::describe(&ramp(), &keys).unwrap();
    let parties = |last: u8| {
        let fresh = |i: usize| [if i == 9 { last } else { 1 }; 32];
        let start = |i: usize| KeyGen::start(&seeds[i], i as Party + 1, &description, &fresh(i)).unwrap();
        let (mut states, mut entries): (Vec<_>, Vec<_>) = (0..10).map(start).unzip();
        let mut done = Vec::new();
        while done.is_empty() {
            let reply = std::mem::take(&mut entries).concat();
            for k in std::mem::take(&mut states) {
                match k.reply(&reply).unwrap() {
                    Next::Send(k, entry) => (states.push(*k), entries.push(entry)).0,
                    Next::Done(party, ..) => done.push(party),
                }
            }
        }
        done
    };
    let (one, two) = (parties(1), parties(2));
    assert!(one[0].group().public_key() != two[0].group().public_key());
    // Each pair key and own key hashes seeds alone, and each comes back.
    assert!((0..10).all(|i| (0..10).all(|j| one[i].keys[j].0 == two[i].keys[j].0)));
    assert!(one[0].keys[0].0 != one[0].keys[1].0);
}

#[test]
fn the_relay_takes_the_signed_entries_of_the_open_round_alone() {
    let (run, mut again) = (honest(), Run::start(&ramp(), 10, 2));
    again.until(9);
    let mut relay = crate::Relay::new(&run.description).unwrap();
    for (r, entries) in run.rounds.iter().enumerate() {
        for j in [0, 4, 9] {
            let (mut spoiled, mut changed) = (entries[j].clone(), entries[j].clone());
            *spoiled.last_mut().unwrap() ^= 1;
            changed[0] ^= 1;
            let mut false_ones = vec![spoiled, changed, entries[(j + 1) % 10].clone(), Vec::new()];
            // The party's own entries of earlier rounds and, from round 2 on, its entry of another run.
            false_ones.extend(run.rounds[..r].iter().map(|earlier| earlier[j].clone()));
            false_ones.extend(again.past[r].iter().skip(j).take(usize::from(r > 0)).cloned());
            for entry in false_ones {
                assert!(!relay.takes(j as Party + 1, &entry), "round {}, place {j}", r + 1);
                let mut list = entries.clone();
                list[j] = entry;
                assert_eq!(relay.round(&list).err(), Some(Abort::Nobody), "round {}, place {j}", r + 1);
            }
            assert!(relay.takes(j as Party + 1, &entries[j]));
        }
        assert!(!relay.takes(0, &entries[0]) && !relay.takes(11, &entries[9]));
        assert_eq!(relay.round(&entries[1..]).err(), Some(Abort::Refused));
        // The refusals have changed nothing.
        assert!(relay.round(entries).unwrap() == entries.concat());
    }
    assert!(!relay.takes(1, &run.rounds[7][0]));
    assert_eq!(relay.round(&run.rounds[7]).err(), Some(Abort::Refused));
}

#[test]
fn the_relay_names_the_first_party_that_signs_a_false_opening() {
    for places in FAULTS {
        let mut run = Run::start(&ramp(), 16, 1);
        run.until(7);
        let mut relay = crate::Relay::new(&run.description).unwrap();
        run.past.iter().for_each(|entries| drop(relay.round(entries).unwrap()));
        let mut list = run.entries.clone();
        for &j in places {
            let mut changed = body(&list[j]);
            changed[31] ^= 1;
            list[j] = run.states[j].resign(changed);
            assert!(relay.takes(j as Party + 1, &list[j]));
        }
        assert_eq!(relay.round(&list).err(), Some(Abort::Party(places[0] as Party + 1)));
        // Control: the true entries pass after the refusal.
        assert!(relay.round(&run.entries).is_ok());
    }
}

/// A corrupt party alters the body of its entry and signs it, so that the steps behind the signatures read it. The
/// parties get the list also where the relay refuses it.
macro_rules! altered {
    ($form:path, $relay:path, $row:expr, $cheat:expr) => {{
        use $form as form;
        let (seeds, keys) = enrolled(10, 17);
        let description = form::describe(&$row, &keys).unwrap();
        for (round, case) in (1..8).flat_map(|round| (0..5).map(move |case| (round, case))) {
            let start = |i: usize| form::KeyGen::start(&seeds[i], i as Party + 1, &description, &[1; 32]).unwrap();
            let (mut states, mut entries): (Vec<_>, Vec<_>) = (0..10).map(start).unzip();
            let (mut relay, mut named, mut records) = ($relay(&description).unwrap(), Vec::new(), Vec::new());
            for r in 1..9 {
                if r == round {
                    let mut changed = body(&entries[$cheat]);
                    let len = changed.len();
                    match case {
                        _ if len == 0 => break,
                        0 => changed.fill(255),
                        1 => changed.fill(0),
                        2 => changed[len / 2] ^= 128,
                        3 => changed[64.min(len - 1)] ^= 1,
                        _ => changed.reverse(),
                    }
                    entries[$cheat] = states[$cheat].resign(changed);
                }
                named.extend(relay.round(&entries).err());
                let reply = std::mem::take(&mut entries).concat();
                for k in std::mem::take(&mut states) {
                    match k.on_reply(&reply) {
                        Ok(crate::Heard::Done(form::Next::Send(k, entry))) => (states.push(*k), entries.push(entry)).0,
                        Ok(crate::Heard::Done(form::Next::Done(_, record, _))) => records.push(record),
                        Ok(crate::Heard::Back(..)) => panic!("the reply has its lengths and signatures"),
                        Err(e) => named.push(e),
                    }
                }
                if !named.is_empty() {
                    break;
                }
            }
            // A change names its party or nobody. Of the values under the pad only the range of the image is tested,
            // so two changes there, which keep it below q, give all parties one record, and each other change gives none.
            let fair = |e: &Abort| *e == Abort::Party($cheat + 1) || *e == Abort::Nobody;
            assert!(named.iter().all(fair), "round {round}, case {case}: {named:?}");
            let count = if round == 5 && (case == 2 || case == 3) { 10 } else { 0 };
            assert!(records.len() == count && records.iter().all(|r| *r == records[0]), "{round}, {case}");
        }
    }};
}

#[test]
fn bodies_that_a_party_alters_and_signs_cause_no_panic_and_split_no_key() {
    // Party 1 gets no seed, party 2 deals seeds and gets seeds, and party 10 deals none on the ramp.
    altered!(crate, crate::Relay::new, ramp(), 1);
    altered!(crate, crate::Relay::new, groups(), 0);
}

#[test]
fn altered_bodies_cause_no_panic_and_split_no_key_for_bound_sessions() {
    altered!(crate::bound, crate::bound::relay, ramp(), 9);
    altered!(crate::bound, crate::bound::relay, groups(), 1);
}

#[test]
fn two_repeats_do_not_cancel_and_each_listed_set_counts() {
    let (seeds, keys) = enrolled(10, 19);
    let (mut whole, mut pairs) = (keys.clone(), keys.clone());
    whole[9] = keys[0].clone();
    (pairs[1], pairs[3]) = (keys[0].clone(), keys[2].clone());
    assert_eq!(crate::describe(&ramp(), &whole).err(), Some(Abort::Nobody));
    assert_eq!(crate::deal(&ramp(), &pairs, &[1; 64]).err(), Some(Abort::Nobody));
    let (record, parcels) = crate::deal(&ramp(), &keys, &[1; 64]).unwrap();
    let load =
        |list: &[u64]| crate::parts::load_checking(&ramp(), &seeds[0], 1, &record, &keys, &parcels[0], list);
    assert_eq!(load(&[0b11_1111, 0b111_1111]).err(), Some(Abort::Refused));
    // This party keeps the rest of its one set alone.
    let party = load(&[0b111_1111]).unwrap();
    assert!(party.checked_in(&[0b111_1111]) && !party.checked_in(&[0b1011_1111, 0b111_1111]));
}

#[test]
fn the_lengths_of_rounds_2_and_3_read_no_list_of_holders() {
    let run = || Run::start(&ramp(), 17, 1).states.swap_remove(0);
    // Party j deals the C(10 - j, 3) pieces whose least holder it is to three others, and each party holds C(9, 3).
    assert_eq!(run().lengths_alone(2), [84, 56, 35, 20, 10, 4, 1, 0, 0, 0].map(|c| 32 * 3 * c));
    assert_eq!(run().lengths_alone(3), [64 * 84; 10]);
}

#[test]
fn lengths_and_certificates_are_tested_at_every_place() {
    let run = honest();
    let entries = &run.rounds[0];
    let relayed = |entries: &[Vec<u8>]| crate::Relay::new(&run.description).unwrap().round(entries).err();
    assert_eq!(relayed(entries), None);
    for places in FAULTS {
        let (mut short, mut silent, mut certificate) =
            (entries.clone(), entries.clone(), run.certificate.clone());
        for &j in places {
            short[j].pop();
            silent[j].clear();
            certificate[64 + SIGNATURE * j] ^= 1;
        }
        assert_eq!(relayed(&short), Some(Abort::Nobody));
        assert_eq!(relayed(&silent), Some(Abort::Nobody));
        let checked = crate::check_record(&run.description, &run.record, &certificate);
        assert_eq!(checked.err(), Some(Abort::Refused));
    }
    // A reply that ends inside the first, a middle or the last entry, or that runs on. Control: the whole reply.
    let whole = entries.concat();
    let reply = |bytes: &[u8]| {
        let start = KeyGen::start(&run.seeds[0], 1, &run.description, &[1; 32]).unwrap();
        start.0.reply(bytes).err()
    };
    for len in [0, 1, entries[0].len(), whole.len() / 2 + 1, whole.len() - 1] {
        assert_eq!(reply(&whole[..len]), Some(Abort::Malformed));
    }
    assert_eq!(reply(&[&whole[..], &[0]].concat()), Some(Abort::Malformed));
    assert_eq!(reply(&whole), None);
}

#[test]
fn mu_is_that_of_the_standard() {
    let g = Dealt::new(&ramp(), 17, 1).group();
    let tr = mldsa::hash::tr(&g.pk);
    for len in [0, 1, 255, 256] {
        let ctx = vec![7; len];
        assert_eq!(g.mu(&ctx, b"message").ok(), mldsa::hash::mu(&tr, &ctx, b"message"), "{len} bytes");
    }
    assert!(g.mu(&[7; 255], b"message").is_ok() && g.mu(&[7; 256], b"message").is_err());
}

#[test]
fn a_caller_s_row_is_refused_for_a_fault_in_any_size() {
    let good = [(1, 0, [200 * 256, 20 * 256]), (2, 0, [200 * 256, 20 * 256]), (3, 0, [200 * 256, 20 * 256])];
    let made = |sizes: &[(u16, usize, [u64; 2])]| Row::groups(5, 7, [20 * 256, 2 * 256], sizes).is_some();
    assert!(made(&good));
    for a in 0..3 {
        for fault in [(0, 0, good[a].2), (8, 0, good[a].2), (good[a].0, 0, [63, 64]), good[(a + 1) % 3]] {
            let mut sizes = good;
            sizes[a] = fault;
            assert!(!made(&sizes), "place {a}");
        }
    }
}

#[test]
fn the_coordinator_reads_every_place_and_keeps_its_count_on_a_refusal() {
    let parties = signers();
    let g = parties[0].group();
    let (play, request) = (1..)
        .map(|number| Play::new(&parties, number))
        .find_map(|play| play.asked().1.map(|request| (play, request)))
        .unwrap();
    let (_, reveal) = play.session();
    let members = sets::members(play.set());
    let answer =
        |i: Party| parties[usize::from(i) - 1].respond(play.flagged(i, &reveal).0, &request).unwrap();
    let responses: Vec<Vec<u8>> = members.iter().map(|&i| answer(i)).collect();
    for place in [0, 3, 6] {
        let (mut silent, mut wide) = (responses.clone(), responses.clone());
        silent[place].clear();
        wide[place][..3].fill(255);
        let mut session = play.asked().0;
        assert_eq!(session.responded(g, &silent).err(), Some(Abort::Nobody));
        assert_eq!(session.responded(g, &wide).err(), Some(Abort::Party(members[place])));
        assert_eq!(session.tried(), 0);
        // Control: the session then takes the true responses.
        assert!(session.responded(g, &responses).is_ok() && session.tried() > 0);
    }
}

#[test]
fn the_pair_keys_of_a_run_hash_both_shared_keys_and_its_view() {
    let run = honest();
    // The shared key of i's encapsulation to j, which j's key opens.
    let shared = |i: Party, j: Party| {
        let at = 64 + KEM * usize::from(if j < i { j - 1 } else { j - 2 });
        *ext::decaps(&kem_seed(&run.seeds[usize::from(j) - 1]), &run.body(1, i)[at..at + KEM]).0
    };
    let mut again = Run::start(&ramp(), 10, 2);
    again.until(2);
    let mut seen = std::collections::BTreeSet::new();
    for i in 1..=10u16 {
        for j in i + 1..=10 {
            let (low, high) = (i.to_le_bytes(), j.to_le_bytes());
            let key = h("pair", &[&run.did(), &run.view(1), &low, &high, &shared(i, j), &shared(j, i)], 32);
            let (a, b) = (usize::from(i) - 1, usize::from(j) - 1);
            assert!(run.pairs[a][b][..] == key && run.pairs[b][a][..] == key, "pair {i}, {j}");
            seen.extend([run.pairs[a][b], again.states[a].pair_key(j)]);
        }
    }
    // No key repeats between pairs, or between two runs of the same parties.
    assert_eq!(seen.len(), 2 * 45);
    // Each seed travels under the key of its dealer and its holder.
    let holders = family::holders(&ramp());
    for i in 1..=10u16 {
        let mut sealed = Vec::new();
        for l in i + 1..=10 {
            for m in
                (0..holders.len()).filter(|&m| sets::members(holders[m])[0] == i && sets::has(holders[m], l))
            {
                let key = &run.pairs[usize::from(i) - 1][usize::from(l) - 1];
                let pad = h("seal", &[key, &(m as u64).to_le_bytes()], 32);
                sealed.extend(run.seed(i, m).iter().zip(pad).map(|(a, b)| a ^ b));
            }
        }
        assert!(run.body(2, i) == sealed, "party {i}");
    }
}

#[test]
fn each_entry_commitment_and_coin_binds_what_the_specification_lists() {
    let run = honest();
    let (did, g) = (run.did(), Group::read(&run.record).unwrap());
    let kid = h("key-identifier", &[&did, &run.view(1), &g.pk[..32], &h("group", &[&run.record], 64)], 64);
    let coins: Vec<u8> = (1..=10).flat_map(|j| run.body(4, j)).collect();
    assert!(h("salt", &[&did, &run.view(1), &coins], 96) == [&g.salt[..], &g.pk[..32]].concat());
    for j in 1..=10u16 {
        let (party, first) = (j.to_le_bytes(), run.body(1, j));
        assert!(first[..64] == h("coin-commitment", &[&did, &party, &first[64..], &run.body(4, j)], 64));
        let secret = h("run", &[&run.seeds[usize::from(j) - 1], &did, &[1; 32]], 64);
        assert!(run.body(7, j) == h("draw", &[&secret, b"commit-fresh", &run.view(4)], 32));
        assert!(
            run.body(5, j)[..64] == h("contribution", &[&did, &run.view(4), &party, &run.body(7, j)], 64)
        );
        let at = run.record.len() - 64 * usize::from(11 - j);
        assert!(run.record[at..at + 64] == h("opening", &[&run.opening(j)], 64));
        let mut digests = Vec::new();
        for m in sets::holding(&g.holders, sets::one(j)) {
            let seed = run.seed(sets::members(g.holders[m])[0], m);
            digests.extend(h("seed-digest", &[&did, &run.view(1), &(m as u64).to_le_bytes(), &seed], 64));
        }
        assert!(run.body(3, j) == digests);
        let identity = &run.description[69 + (IDENTITY + KEM) * usize::from(j - 1)..][..IDENTITY];
        for r in 1..=8 {
            let entry = &run.rounds[r - 1][usize::from(j) - 1];
            let verifies = |over: &[u8]| {
                let message = h("entry", &[&did, over, &[r as u8], &party, &body(entry)], 64);
                ext::verify(identity, b"rime-wider/keygen", &message, &entry[entry.len() - SIGNATURE..])
            };
            assert!(verifies(&if r == 8 { kid.clone() } else { run.view(r - 1) }), "round {r}, party {j}");
            // Control: the signature fails over the view that follows.
            assert!(!verifies(&run.view(r)));
        }
    }
}

#[test]
fn a_rushing_coalition_cannot_choose_the_key() {
    // Party 1 seeks the values that cancel all other openings, so that fraction and image sum to zero.
    let (seen, at) = (honest(), ramp().fraction_len());
    let (mut phi, mut image) = (vec![[0u32; 256]; L + K], vec![[0u32; 256]; K]);
    for j in 2..=10 {
        let opening = seen.opening(j);
        let (f, y) = (pack::take(&opening, 10, L + K), pack::take(&opening[at..], 23, K));
        (0..share::SIZE).for_each(|c| {
            phi[c / 256][c % 256] = (phi[c / 256][c % 256] + 1024 - f[c / 256][c % 256]) % 1024
        });
        (0..K).for_each(|l| ring::sub_assign(&mut image[l], &y[l]));
    }
    let cancel = |values: &mut [u8]| {
        pack::put(&phi, 10, values, 0);
        pack::put(&image, 23, values, at);
    };
    // In one run it learns them in round 7, when its values are bound. Another seed, another length and a new entry
    // of round 5 in place of the seed are all refused.
    let late = |change: &dyn Fn(&mut Run) -> Vec<u8>| {
        let mut run = Run::start(&ramp(), 10, 1);
        run.until(7);
        run.entries[0] = change(&mut run);
        run.step()
    };
    // The other seed gives an image in range, so that the digest alone refuses it.
    let other = (0..99).map(|x| vec![x; 32]).find(|sd| {
        let values = unpadded(&seen.did(), &seen.view(4), 1, &seen.body(5, 1), sd);
        pack::below_q(&pack::take(&values[at..], 23, K))
    });
    assert_eq!(late(&|run| run.states[0].resign(other.clone().unwrap())), all_refuse(Abort::Party(1)));
    // Nor does a public value give a seed before round 7.
    for j in 2..=10u16 {
        for public in [seen.did(), seen.view(1), seen.view(4), seen.body(5, j)[..64].to_vec()] {
            let guess = h("draw", &[&public, b"commit-fresh", &seen.view(4)], 32);
            assert!(guess != seen.body(7, j));
        }
    }
    let mut values = seen.body(5, 1);
    cancel(&mut values[64..]);
    assert_eq!(late(&|run| run.states[0].resign(values.clone())), all_refuse(Abort::Malformed));
    assert_eq!(late(&|run| run.entries[0].clone()), []);
    // Control: where all honest runs repeat their bytes, it knows them in round 5, and all certify the key zero.
    let mut run = Run::start(&ramp(), 10, 1);
    run.until(5);
    run.entries[0] = run.states[0].recommit(cancel);
    run.until(9);
    let (record, certificate) = run.key.unwrap();
    let pk = crate::check_record(&run.description, &record, &certificate).unwrap().public_key().to_vec();
    assert!(pk[32..].iter().all(|&x| x == 0));
    // With t = 0 anyone signs: the response is the nonce alone.
    let key = mldsa::PublicKey::expand(MlDsa65, &pk).unwrap();
    let mu = mldsa::hash::mu(&key.tr, b"", b"nobody approved this").unwrap();
    let sig = (0..200).find_map(|k| {
        let (mut y, mut w, mut sig) = ([[0; 256]; 5], [[0; 256]; 6], vec![0; 3309]);
        mldsa::sample::expand_mask(MlDsa65, &[9; 64], 5 * k, &mut y);
        key.a.times(&y, &mut w);
        let w1 = w.map(|p| mldsa::round::high_bits(MlDsa65, &p));
        let hash = mldsa::hash::commitment_hash(MlDsa65, &mu, &w1);
        key.assemble(&hash[..48], &y, &w1, &mut sig).then_some(sig)
    });
    assert!(mldsa::verify(MlDsa65, &pk, b"", b"nobody approved this", &sig.unwrap()));
}

/// Two runs in which party 4 repeats its bytes. In the second the other parties take these bytes.
fn repeated(others: u8) -> (Run, Run) {
    let (mut first, mut second) = (Run::start(&ramp(), 17, 1), Run::start(&ramp(), 17, others));
    let (k, entry) = KeyGen::start(&second.seeds[3], 4, &second.description, &[1; 32]).unwrap();
    (second.states[3], second.entries[3]) = (k, entry);
    first.until(8);
    second.until(8);
    (first, second)
}

/// view_r of a run that has passed round r.
fn view_of(run: &Run, r: usize) -> Vec<u8> {
    let did = h("description-for-pads", &[&run.description], 64);
    (1..=r).fold(did, |view, a| h("view", &[&view, &[a as u8], &run.past[a - 1].concat()], 64))
}

#[test]
fn a_seed_that_one_run_has_shown_opens_no_pad_on_another_view() {
    // Whether the seed that party 4 showed in the first run opens its values of round 5 in the second.
    let opens = |others: u8| {
        let (first, second) = repeated(others);
        let (did, view) = (h("description-for-pads", &[&second.description], 64), view_of(&second, 4));
        let read = |run: &Run| unpadded(&did, &view, 4, &body(&second.past[4][3]), &body(&run.past[6][3]));
        read(&first) == read(&second)
    };
    assert!(!opens(2));
    // Control: where all parties repeat their bytes, the view repeats, and the seed with it.
    assert!(opens(1));
}

#[test]
fn a_repeated_run_signs_two_messages_on_two_hedges() {
    let (first, second) = repeated(2);
    let did = h("description-for-pads", &[&first.description], 64);
    let secret = h("run", &[&first.seeds[3], &did, &[1; 32]], 64);
    let identity = h("sub-seed", &[&first.seeds[3], b"identity"], 32).try_into().unwrap();
    for r in 1..8 {
        let mut hedges = Vec::new();
        for run in [&first, &second] {
            let entry = &run.past[r - 1][3];
            let message = h("entry", &[&did, &view_of(run, r - 1), &[r as u8], &[4, 0], &body(entry)], 64);
            let signed = |rnd: &[u8]| {
                ext::sign(&identity, b"rime-wider/keygen", &message, rnd.try_into().unwrap()).unwrap()
                    == entry[entry.len() - SIGNATURE..]
            };
            let hedge = h("draw", &[&secret, b"sig", &message], 32);
            assert!(signed(&hedge), "round {r}");
            // Control: a hedge that reads the round alone, which both runs would share.
            assert!(!signed(&h("draw", &[&secret, b"sig", &(r as u64).to_le_bytes()], 32)));
            hedges.push(hedge);
        }
        // The message of round 1 is the same in both runs.
        assert_eq!(hedges[0] == hedges[1], r == 1, "round {r}");
    }
}

#[test]
fn a_copied_commitment_names_its_copier() {
    // Party 2 copies party 3's entry of round 5, and then its seed. Control: its own entry and seed, signed again.
    for (from, end) in [(2, all_refuse(Abort::Party(2))), (1, Vec::new())] {
        let mut run = Run::start(&ramp(), 18, 1);
        for round in [5, 7] {
            run.until(round);
            run.entries[1] = run.states[1].resign(body(&run.entries[from]));
        }
        assert_eq!(run.step(), end);
    }
}

#[test]
fn the_values_of_round_5_show_only_with_the_seed() {
    let run = honest();
    let (did, view, at) = (run.did(), run.view(4), ramp().fraction_len());
    for j in 1..=10u16 {
        let (sent, opening) = (run.body(5, j), run.opening(j));
        assert_eq!((sent.len(), run.body(7, j).len()), (64 + at + 736 * K, 32));
        // The run itself read this opening, since the record lists its digest.
        let listed = run.record.len() - 64 * usize::from(11 - j);
        assert!(run.record[listed..listed + 64] == h("opening", &[&opening], 64));
        let equal = |a: &[u8]| a.iter().zip(&opening).filter(|(x, y)| x == y).count();
        // A byte agrees by chance at one place in 256. The pad names view, party and seed.
        let other = j % 10 + 1;
        for seen in [
            sent[64..].to_vec(),
            unpadded(&did, &run.view(3), j, &sent, &run.body(7, j)),
            unpadded(&did, &view, other, &sent, &run.body(7, j)),
            unpadded(&did, &view, j, &sent, &run.body(7, other)),
        ] {
            assert!(equal(&seen) < 80, "party {j}");
        }
        assert_eq!(equal(&unpadded(&did, &view, j, &sent, &run.body(7, j))), sent.len() - 64);
    }
}

/// Values of ten bytes each, mod q.
fn tens(bytes: &[u8]) -> Vec<Poly> {
    let value = |b: &[u8]| b.iter().rev().fold(0u128, |x, &v| x << 8 | u128::from(v)) % u128::from(Q);
    let values: Vec<u32> = bytes.chunks(10).map(|b| value(b) as u32).collect();
    values.chunks(256).map(|p| p.try_into().unwrap()).collect()
}

/// The part of all places at which two vectors agree.
fn agree(a: &[Poly], b: &[Poly]) -> f64 {
    let same = a.iter().flatten().zip(b.iter().flatten()).filter(|(x, y)| x == y).count();
    same as f64 / (256 * a.len()) as f64
}

#[test]
fn an_opening_is_the_contribution_under_the_masks_of_the_party_s_pairs() {
    let run = honest();
    let g = Group::read(&run.record).unwrap();
    let (shape, at) = (piece::piece_shape(&g.row), g.row.fraction_len());
    let inverse = crate::group::power(1024, Q - 2);
    let (mut bare_sum, mut open_sum) = (vec![[0; 256]; K], vec![[0; 256]; K]);
    for i in 1..=10u16 {
        // The contribution with no mask, from the seeds that the party deals. Parties 8 to 10 deal nothing.
        let mut sigma = vec![[0i64; 256]; L + K];
        for m in (0..g.holders.len()).filter(|&m| sets::members(g.holders[m])[0] == i) {
            let x = sample(&shape, "piece", &[&run.seed(i, m), &g.salt, &(m as u64).to_le_bytes()]);
            (0..share::SIZE).for_each(|c| sigma[c / 256][c % 256] += i64::from(x[c / 256][c % 256]));
        }
        let fraction: Vec<Poly> = sigma.iter().map(|p| p.map(|v| v.rem_euclid(1024) as u32)).collect();
        let lifted: Vec<Poly> =
            sigma.iter().map(|p| p.map(|v| ring::mul(ring::reduce_signed(v), inverse))).collect();
        let image = piece::image(&g.key.a, &lifted).0.to_vec();
        // The opening agrees with it by chance alone, at one place in 1,024 of the fraction and one in q of the image.
        let opening = run.opening(i);
        let (mut open_fraction, mut open_image) =
            (pack::take(&opening, 10, L + K), pack::take(&opening[at..], 23, K));
        assert!(agree(&open_fraction, &fraction) < 0.01 && agree(&open_image, &image) < 0.01, "party {i}");
        for l in 0..K {
            ring::add_assign(&mut bare_sum[l], &image[l]);
            ring::add_assign(&mut open_sum[l], &open_image[l]);
        }
        // It takes the keys of all of the party's pairs to reach the contribution.
        for j in (1..=10u16).filter(|&j| j != i) {
            assert!(agree(&open_fraction, &fraction) < 0.01 && agree(&open_image, &image) < 0.01);
            let key = &run.pairs[usize::from(i) - 1][usize::from(j) - 1];
            let mask = h("keygen-mask", &[key, &g.salt], 2 * 2816 + 10 * 1536);
            for c in 0..share::SIZE {
                let m = u32::from(u16::from_le_bytes([mask[2 * c], mask[2 * c + 1]])) % 1024;
                let f = &mut open_fraction[c / 256][c % 256];
                *f = (*f + if i < j { 1024 - m } else { m }) % 1024;
            }
            for (y, m) in open_image.iter_mut().zip(tens(&mask[2 * 2816..])) {
                if i < j { ring::sub_assign(y, &m) } else { ring::add_assign(y, &m) }
            }
        }
        assert!(open_fraction == fraction && open_image == image, "party {i}");
    }
    // The masks cancel in the sum.
    assert!(bare_sum == open_sum);
}

/// For two derivations of one party, the groups whose noise differs and the parties whose key with it differs.
fn moved(a: &Signer, b: &Signer) -> (Vec<Parties>, Vec<Party>) {
    let noises = a.noises.iter().zip(&b.noises).filter(|(x, y)| x.1.0 != y.1.0).map(|(x, _)| x.0).collect();
    let keys = (0..a.keys.len()).filter(|&j| a.keys[j].0 != b.keys[j].0).map(|j| j as Party + 1).collect();
    (noises, keys)
}

#[test]
fn a_coalition_derives_no_noise_or_pair_key_of_a_group_that_misses_it() {
    for (row, coalition, i) in [(ramp(), 0b111u64, 4), (groups(), 0b11, 3)] {
        let d = Dealt::new(&row, 20, 1);
        let held = d.held(i);
        let p = d.on(i, &held);
        // The coalition runs party i's derivation on the seeds that its members hold, and a guess for the others.
        let mut known = held.clone();
        for m in (0..p.held.len()).filter(|&m| p.held[m] & coalition == 0) {
            known[32 * m..32 * m + 32].fill(0);
        }
        let (noises, keys) = moved(&p, &d.on(i, &known));
        let missed: Vec<Parties> = p.noises.iter().map(|x| x.0).filter(|g| g & coalition == 0).collect();
        let honest: Vec<Party> = (1..=row.n).filter(|&j| !sets::has(coalition, j)).collect();
        assert!(!missed.is_empty() && missed.len() < p.noises.len());
        // It misses the noise of each group and the key of each pair that has no member in it, and the party's own
        // key. For contrast it finds the others.
        assert_eq!((noises, keys), (missed, honest));
        // Control: all members of a group derive one noise, and both parties of a pair one key.
        for j in (1..=row.n).filter(|&j| j != i) {
            let q = d.on(j, &d.held(j));
            let shared = p.noises.iter().filter(|x| sets::has(x.0, j));
            assert!(shared.clone().count() > 0);
            assert!(shared.clone().all(|x| q.noises.iter().any(|y| x.0 == y.0 && x.1.0 == y.1.0)));
            assert!(p.keys[usize::from(j) - 1].0 == q.keys[usize::from(i) - 1].0);
        }
        // Another key for the same parties shares no noise and no pair key with this one.
        let other = Dealt::new(&row, 20, 2);
        let (noises, keys) = moved(&p, &other.on(i, &other.held(i)));
        assert_eq!((noises.len(), keys.len()), (p.noises.len(), 10));
    }
}

#[test]
fn each_seed_moves_the_noises_and_keys_of_the_groups_that_hold_it() {
    for row in [ramp(), groups()] {
        let d = Dealt::new(&row, 21, 1);
        let held = d.held(5);
        let p = d.on(5, &held);
        for m in (0..p.held.len()).step_by(5) {
            let mut changed = held.clone();
            changed[32 * m + 31] ^= 1;
            let inside = p.noises.iter().map(|x| x.0).filter(|g| g & p.held[m] == *g).collect();
            assert_eq!(moved(&p, &d.on(5, &changed)), (inside, sets::members(p.held[m])), "piece {m}");
        }
        // Control: the same seeds move nothing.
        assert_eq!(moved(&p, &d.on(5, &held)), (vec![], vec![]));
    }
}

#[test]
fn a_party_loaded_for_one_set_derives_the_same_noises_and_keys() {
    let d = Dealt::new(&ramp(), 22, 1);
    let one = Signer::for_set(d.group(), 5, &d.held(5), 0b111_1111).unwrap();
    assert_eq!(moved(&one, &d.on(5, &d.held(5))), (vec![], vec![]));
    assert_eq!((one.noises.len(), one.keys.len()), (36, 10));
}

#[test]
fn pieces_and_noises_follow_the_salt_and_their_place() {
    // Thirty pairs drawn among 21, so the family lists some pair twice.
    let row = Row::groups(5, 7, [20 * 256, 2 * 256], &[(2, 30, [100 * 256, 10 * 256])]).unwrap();
    let all = family::groups(&row);
    let twice = *all.iter().find(|&g| all.iter().filter(|&x| x == g).count() > 1).unwrap();
    let (d, i) = (Dealt::new(&row, 23, 1), sets::members(twice)[0]);
    let held = d.held(i);
    let p = d.on(i, &held);
    let draws: Vec<&Vector> = p.noises.iter().filter(|x| x.0 == twice).map(|x| &*x.1.0).collect();
    assert!(draws.len() > 1 && draws[0] != draws[1]);
    // One seed at every place gives as many pieces.
    let same = d.on(i, &vec![1; held.len()]);
    let pieces: std::collections::BTreeSet<_> = same.pieces.0.chunks(share::SIZE).collect();
    assert_eq!(pieces.len(), p.held.len());
    // Under another salt each piece and each noise is another.
    let mut g = d.group();
    g.salt[63] ^= 1;
    let salted = Signer::unchecked(g, i, &held).unwrap();
    assert_eq!(moved(&p, &salted).0.len(), p.noises.len());
    assert!(p.pieces.0.chunks(share::SIZE).zip(salted.pieces.0.chunks(share::SIZE)).all(|(a, b)| a != b));
    // Each noise is the specification's.
    let Estimates::Family { sizes, .. } = &row.estimates else { panic!("a family") };
    let places = (0..all.len()).filter(|&a| sets::has(all[a], i));
    for (a, x) in places.zip(&p.noises) {
        let key = h("group-key", &[&all[a].to_le_bytes(), &common(&p.held, &held, all[a])], 32);
        let place = (a as u64).to_le_bytes();
        assert!(*x.1.0 == sample(&piece::shape(sizes[0].noise), "noise", &[&key, &p.g.salt, &place]));
    }
}

/// A session of parties 1 to T on fresh bytes of its number, up to the Flag request. The steps repeat on the same
/// bytes, so a test can take a party to any state again.
struct Play<'a> {
    g: &'a Group,
    parties: &'a [Signer],
    number: u64,
    commits: Vec<Vec<u8>>,
    request: Vec<u8>,
    seeds: Vec<u8>,
}

const MESSAGE: &[u8] = b"mechanisms";

impl<'a> Play<'a> {
    fn new(parties: &'a [Signer], number: u64) -> Play<'a> {
        let g = parties[0].group();
        let parties = &parties[..g.row.signers()];
        let mut play = Play { g, parties, number, commits: vec![], request: vec![], seeds: vec![] };
        play.commits = parties.iter().map(|p| p.commit(&play.fresh(p.i)).unwrap().1).collect();
        play.request = play.session().1;
        let seed = |p: &Signer| {
            let committed = p.commit(&play.fresh(p.i)).unwrap().0;
            p.reveal(committed, &play.request, b"", MESSAGE).unwrap().1
        };
        play.seeds = parties.iter().flat_map(seed).collect();
        play
    }
    fn set(&self) -> Parties {
        (1 << self.parties.len()) - 1
    }
    fn fresh(&self, i: Party) -> [u8; 48] {
        harness::seed::fixed("mechanisms/fresh", 100 * self.number + u64::from(i))
    }
    /// The coordinator after its Reveal request, and that request.
    fn session(&self) -> (Session, Vec<u8>) {
        let mut session = Session::committed(self.g, self.set(), &self.commits).unwrap();
        let request = session.reveal(self.g, b"", MESSAGE).unwrap();
        (session, request)
    }
    /// Party i after Flag, on this Reveal request, and its bits.
    fn flagged(&self, i: Party, request: &[u8]) -> (crate::party::Flagged, Vec<u8>) {
        let p = &self.parties[usize::from(i) - 1];
        let (revealed, _) = p.reveal(p.commit(&self.fresh(i)).unwrap().0, request, b"", MESSAGE).unwrap();
        p.flag(revealed, &self.seeds).unwrap()
    }
    /// The coordinator after the bits of all signers on its own request, and its Respond request.
    fn asked(&self) -> (Session, Option<Vec<u8>>) {
        let (mut session, request) = self.session();
        let seeds: Vec<Vec<u8>> = self.seeds.chunks(48).map(<[u8]>::to_vec).collect();
        session.revealed(self.g, &seeds).unwrap();
        let bits: Vec<Vec<u8>> = self.parties.iter().map(|p| self.flagged(p.i, &request).1).collect();
        let wanted = session.flagged(self.g, &bits).unwrap();
        (session, wanted)
    }
    /// The picks that a Reveal request gives, and the label lb.
    fn picks(&self, request: &[u8]) -> (Vec<Option<steer::Pick>>, Vec<u8>) {
        let (g, mu) = (self.g, self.g.mu(b"", MESSAGE).unwrap());
        let sum = &request[8 + 64 * self.parties.len()..];
        let w = padded::open(g, &sets::members(self.set()), sum, &self.seeds, 0, g.row.attempts);
        let picks: Vec<_> = w.chunks(K).map(|w| steer::steer(&g.steer, g.row.hidden, &mu, w)).collect();
        let hashes =
            |p: &Option<steer::Pick>| p.as_ref().map_or(vec![0; 49], |p| [&[1], &p.hash[..]].concat());
        let session = h("session", &[&g.gid, &mu, request], 64);
        let label = h("label", &[&session, &picks.iter().flat_map(hashes).collect::<Vec<u8>>()], 64);
        (picks, label)
    }
    /// The token tk of party i.
    fn token(&self, i: Party) -> Vec<u8> {
        let own = &self.parties[usize::from(i) - 1].keys[usize::from(i) - 1].0[..];
        h("token", &[&self.g.gid, &i.to_le_bytes(), own, &self.fresh(i)], 64)
    }
    fn nonce(&self, i: Party, k: usize) -> Vector {
        sample(&self.g.nonce, "nonce", &[&self.token(i), &(k as u16).to_le_bytes()])
    }
}

/// The ten parties of a dealt ramp key.
fn signers() -> Vec<Signer> {
    Dealt::new(&ramp(), 30, 1).parties()
}

#[test]
fn a_commitment_is_the_cells_under_pads_from_the_party_s_seed() {
    let parties = signers();
    let play = Play::new(&parties, 0);
    let (g, bits) = (play.g, play.g.row.bits);
    for p in play.parties {
        let (sent, party) = (&play.commits[usize::from(p.i) - 1], p.i.to_le_bytes());
        let seed = h("seed", &[&play.token(p.i)], 48);
        assert!(seed == play.seeds[48 * usize::from(p.i - 1)..][..48]);
        assert!(sent[..64] == h("commit", &[&g.gid, &party, &seed], 64));
        for k in 0..g.row.attempts {
            let y: Vec<Poly> = play.nonce(p.i, k).iter().map(ring::lifted).collect();
            let cell = |w: u32| (w + (w >> 10)) >> (23 - bits);
            let cells: Vec<Poly> = piece::image(&g.key.a, &y).0.iter().map(|w| w.map(cell)).collect();
            let mut padded = pack::take(&sent[64 + k * g.row.padded_len()..], bits, K);
            assert!(agree(&padded, &cells) < 0.01);
            let pad =
                h("commit-pad", &[&g.gid, &party, &seed, &(k as u16).to_le_bytes()], g.row.padded_len());
            for (x, m) in padded.iter_mut().flatten().zip(pack::take(&pad, bits, K).iter().flatten()) {
                *x = (*x + (1 << bits) - m) % (1 << bits);
            }
            assert!(padded == cells, "party {}, attempt {k}", p.i);
        }
    }
}

#[test]
fn a_session_whose_signers_hold_different_views_gives_no_signature() {
    // The coordinator shows party 1 a sum with one low bit changed, which leaves each commitment hash as it is. The
    // label names the whole session, so party 1's masks no longer cancel those of the others.
    let hashes =
        |picks: &[Option<steer::Pick>]| picks.iter().map(|p| p.as_ref().map(|p| p.hash)).collect::<Vec<_>>();
    let parties = signers();
    for number in 0..40 {
        let play = Play::new(&parties, number);
        let (mut control, Some(wanted)) = play.asked() else { continue };
        let respond = |p: &Signer, request: &[u8]| p.respond(play.flagged(p.i, request).0, &wanted);
        let mut responses: Vec<Vec<u8>> =
            play.parties.iter().map(|p| respond(p, &play.request).unwrap()).collect();
        let Some(signature) = control.responded(play.g, &responses).unwrap() else { continue };
        harness::stock::assert_verifies(play.g.public_key(), b"", MESSAGE, &signature);
        let mut changed = play.request.clone();
        changed[8 + 64 * 7] ^= 1;
        if hashes(&play.picks(&changed).0) != hashes(&play.picks(&play.request).0) {
            continue;
        }
        let Ok(other) = respond(&play.parties[0], &changed) else { continue };
        responses[0] = other;
        assert_eq!(play.asked().0.responded(play.g, &responses), Ok(None));
        return;
    }
    panic!("no session met the case");
}

#[test]
fn a_response_is_the_answer_under_the_masks_of_the_party_s_pairs() {
    let parties = signers();
    let play =
        (0..40).map(|n| Play::new(&parties, n)).find(|p| p.asked().1.is_some_and(|w| w.len() == 4)).unwrap();
    let (wanted, (picks, label)) = (play.asked().1.unwrap(), play.picks(&play.request));
    let inverse = crate::group::power(share::scale(&play.g.row) as u32, Q - 2);
    for p in play.parties {
        let out = p.respond(play.flagged(p.i, &play.request).0, &wanted).unwrap();
        let x = p.share(play.set()).0;
        for m in 0..2 {
            let k = usize::from(wanted[2 * m]);
            let (c, y) = (&picks[k].as_ref().unwrap().c, play.nonce(p.i, k));
            let mut bare: Vec<Poly> = y[..L].iter().map(ring::lifted).collect();
            for l in 0..L {
                let part = x.0[l].map(|v| ring::mul(ring::reduce_signed(v), inverse));
                ring::add_assign(&mut bare[l], &ring::multiply(c, &part));
            }
            // It takes the keys of all of the party's pairs in the set to reach the nonce plus c times the share.
            let mut z = pack::take(&out[RESPONSE * m..], 23, L);
            for j in (1..=7u16).filter(|&j| j != p.i) {
                assert!(agree(&z, &bare) < 0.01);
                let key = parts::pair_key(p, j).unwrap();
                let mask = tens(&h("mask", &[&key, &label, &(k as u16).to_le_bytes()], 12_800));
                for l in 0..L {
                    if p.i < j {
                        ring::sub_assign(&mut z[l], &mask[l])
                    } else {
                        ring::add_assign(&mut z[l], &mask[l])
                    }
                }
            }
            assert!(z == bare, "party {}, attempt {k}", p.i);
        }
    }
}

/// wt(a, b) of the specification.
fn wt(a: &Long, b: &Long) -> i128 {
    let part = |l: usize| (0..256).map(|j| i128::from(a[l][j]) * i128::from(b[l][j])).sum::<i128>();
    (0..L).map(part).sum::<i128>() + 32 * (L..L + K).map(part).sum::<i128>()
}

/// Steps 2 and 3 of Accept: the number of edges that the score reaches.
fn cell(row: &Row, p: i128, e: i128, pad: i64) -> usize {
    let (b, d, m, _) = matched(row);
    let big = |x: u64| BigInt::from(x);
    let (z, scale) = (big(32 * row.variance), BigInt::from(share::scale(row)));
    let pv = BigInt::from((1u128 << 31) + (1 << 59) + (1 << 87) + (1 << 115));
    let room = big(b * b) * &scale * &scale * &z - big(d * d) * e;
    let left = BigInt::from(pad) * pad.unsigned_abs() * (m * m) * &z * room;
    let reached = |j: &u64| {
        let gap = (big(*j) - 10 * m) * b * &scale * &z - big(m * d) * p;
        left >= &pv * &gap * BigInt::from(gap.magnitude().clone())
    };
    (0..=20 * m).filter(reached).count()
}

fn long(y: &Vector) -> Long {
    y.iter().map(|p| p.map(i64::from)).collect()
}

#[test]
fn the_accept_bits_of_a_session_are_the_specification_s() {
    let (mut ones, mut all) = (0, 0);
    let parties = signers();
    for number in 100..106 {
        let play = Play::new(&parties, number);
        let (picks, label) = play.picks(&play.request);
        for p in play.parties {
            let token = play.token(p.i);
            let g = sample(&play.g.pad, "score-pad", &[&token, &label, &0u16.to_le_bytes()])[0];
            let coins = h("coin", &[&token, &label], 8 * picks.len());
            let (rest, mut bits) = (p.share(play.set()).1, vec![0; picks.len()]);
            for k in 0..picks.len() {
                let Some(pick) = &picks[k] else { continue };
                assert!(all_live::parts::admissible(&pick.c));
                let v = piece::shift(&pick.c, &rest.0);
                let pad = (0..4).map(|a| i64::from(g[4 * k + a]) << (14 * a)).sum();
                let at = cell(&play.g.row, wt(&long(&play.nonce(p.i, k)), &v.0), wt(&v.0, &v.0), pad);
                let coin = u64::from_le_bytes(coins[8 * k..8 * k + 8].try_into().unwrap());
                bits[k] = u8::from(coin < matched(&play.g.row).3[at]);
                (ones, all) = (ones + usize::from(bits[k]), all + 1);
            }
            assert_eq!(
                play.flagged(p.i, &play.request).1,
                pack::put_bits(&bits),
                "session {number}, party {}",
                p.i
            );
        }
    }
    // Both bits occur.
    assert!(0 < ones && ones < all);
}

/// The rate at which a party accepts 600 attempts on a rest, with nonces, pads and coins drawn as in a session.
fn rate(p: &Signer, rest: &Long) -> f64 {
    let accepted = (0..600u32).filter(|n| {
        let n = n.to_le_bytes();
        let c = mldsa::sample::challenge(MlDsa65, &h("test", &[b"c", &n], 48));
        let pad = accept::pad(&sample(&p.g.pad, "test", &[b"pad", &n])[0][..4]);
        p.accepts(&sample(&p.g.nonce, "test", &[b"y", &n]), &c, rest, pad, &h("test", &[b"coin", &n], 512))
            == 1
    });
    accepted.count() as f64 / 600.0
}

/// The nonce t times a shift, cut to the listed polynomials.
fn along(v: &Long, polys: std::ops::Range<usize>, t: f64) -> Vector {
    let mut y = vec![[0i32; 256]; L + K];
    polys.for_each(|l| y[l] = v[l].map(|x| (x as f64 * t).round() as i32));
    y
}

#[test]
fn the_matched_test_rejects_at_its_rate_and_by_the_score() {
    let p = &signers().remove(0);
    let row = &p.g.row;
    let (b, d, m, table) = matched(row);
    let c = mldsa::sample::challenge(MlDsa65, &[3; 48]);
    let coin = |x: f64| ((x * 2f64.powi(64)) as u64).to_le_bytes();
    let chance = |score: f64| table[((score + 10.0) * m as f64) as usize + 1] as f64 / 2f64.powi(64);
    for l in [0, L] {
        // A rest at the edge of the key check. Its rate is the table's 0.7794, within four deviations.
        let rest = spikes(edge(row, &[(l, 0, 1)]), &[(l, 0, 1)]);
        let seen = rate(p, &rest);
        assert!((seen - 0.7794).abs() < 0.068, "part {l}: {seen}");
        // With no pad, a nonce against the shift scores -8, no nonce 0 and one along the shift 8. A coin between the
        // chances of two scores passes the lower score alone.
        let v = piece::shift(&c, &rest);
        let unit = share::scale(row) as f64 * 32.0 * row.variance as f64 * b as f64
            / d as f64
            / wt(&v.0, &v.0) as f64;
        assert!(chance(-8.0) > 0.9 && chance(-0.3) < 0.8 && chance(0.3) > 0.7 && chance(8.0) < 0.6);
        let bit = |t: f64, x: f64| p.accepts(&along(&v.0, l..l + 1, t * unit), &c, &rest, 0, &coin(x));
        assert_eq!(
            (bit(-8.0, 0.85), bit(0.0, 0.85), bit(0.0, 0.65), bit(8.0, 0.65)),
            (1, 0, 1, 0),
            "part {l}"
        );
        // With no nonce, the pad alone scores, with the weight sqrt(V0 / V) = 0.205 that the key check leaves it.
        let pad = |xi: f64| (xi * 2f64.powf(57.5)) as i64;
        let bit = |xi: f64, x: f64| p.accepts(&piece::zero().0, &c, &rest, pad(xi), &coin(x));
        let (low, high) = (chance(-8.0 * 0.205), chance(8.0 * 0.205));
        assert_eq!((bit(-8.0, low - 0.01), bit(-8.0, low + 0.01)), (1, 0), "part {l}");
        assert_eq!((bit(8.0, high - 0.01), bit(8.0, high + 0.01)), (1, 0), "part {l}");
    }
}

#[test]
fn rime_s_own_test_rejects_at_its_rate_and_by_the_exponent() {
    let d = Dealt::new(&groups(), 31, 1);
    let p = d.on(1, &d.held(1));
    let rest = p.share(0b111).1.0.to_vec();
    let Test::Own { ln_mz, .. } = d.row.test else { panic!("Rime's test") };
    let scale = share::scale(&d.row) as f64;
    let z = 64.0 * scale * scale * d.row.variance as f64;
    // The rate is 1 / M = 0.587, within four deviations.
    let seen = rate(&p, &rest);
    assert!((seen - (-(ln_mz as f64) / z).exp()).abs() < 0.08, "{seen}");
    // The exponent is 2 D wt(y, v) + wt(v, v) + Z ln M over Z, for v = c times the rest. A nonce that takes it just
    // below 0 passes on any coins, and one that leaves it just above 0 fails on the highest.
    let c = mldsa::sample::challenge(MlDsa65, &[3; 48]);
    let v = piece::shift(&c, &rest);
    for polys in [0..L, L..L + K] {
        let one = long(&along(&v.0, polys.clone(), 1.0));
        let zero = -(ln_mz as f64 + wt(&v.0, &v.0) as f64) / (2.0 * scale * wt(&one, &v.0) as f64);
        let bit = |t: f64| p.accepts(&along(&v.0, polys.clone(), t * zero), &c, &rest, 0, &[255; 512]);
        assert_eq!((bit(1.0001), bit(0.9999), bit(-1.0)), (1, 0, 0), "{polys:?}");
    }
}

#[test]
fn the_test_counts_an_edge_that_the_score_meets_exactly() {
    // With Z = 2^29, d = 1 and room F = PV / 2^31, the two sides are equal at |gap| = m |pad| / 2, so at
    // P = (j - 10 m) b D Z / m - pad / 2. A table whose entries are their places gives the count of edges.
    let mut row = Row::find(17, 25, 0).unwrap();
    let table: Vec<u64> = (0..202).collect();
    (row.variance, row.test) = (1 << 24, Test::Matched { bound: 128, over: 1, cells: 10, table });
    let step = (128 * i128::from(share::scale(&row))) << 29;
    let e = 128 * i128::from(share::scale(&row)) * step - (1 + (1 << 28) + (1 << 56) + (1 << 84));
    assert!(e > 0);
    for pad in [-(1i64 << 58) - 6, -2, 0, 2, (1 << 58) + 6] {
        for j in 0..=200 {
            let p = (j - 100) * step / 10 - i128::from(pad / 2);
            assert_eq!((cell(&row, p, e, pad), cell(&row, p - 1, e, pad)), (j as usize + 1, j as usize));
            assert_eq!(accept::entry(&row, p, e, pad), j as u64 + 1, "pad {pad}, edge {j}");
            assert_eq!(accept::entry(&row, p - 1, e, pad), j as u64, "pad {pad}, below edge {j}");
        }
    }
}

/// For a table read at the bound b: its pass rate, and for each count h of honest signers up to 25 the logarithm to
/// base 2 of the leading term (256^2 / 2) L^2 of the masked-sum bound at order 256. L is the theorem's main term, in
/// double precision, as code/calc/obstacles/moment_matching_bounds.py computes it. The whole bound is at least this term,
/// so the term is a condition that a certificate needs, and not a certificate.
fn leading_terms(table: &[u64], cells: u64, b: f64) -> (f64, Vec<f64>) {
    const ORDERS: usize = 60;
    let (r, w) = (2.0 * (10f64 / 7.0).sqrt(), 13.0 * 70f64.sqrt());
    let (near, far) = ((5.0 - r).sqrt() / 3.0, (5.0 + r).sqrt() / 3.0);
    let (inner, outer) = ((322.0 + w) / 900.0, (322.0 - w) / 900.0);
    let nodes = [(0.0, 128.0 / 225.0), (near, inner), (-near, inner), (far, outer), (-far, outer)];
    // The Hermite coefficients of W(u - B) and its second moment, by five points of Gauss and Legendre a cell.
    let (m, mut c, mut second) = (cells as i64, [0f64; ORDERS + 1], 0f64);
    for k in -25 * m..25 * m {
        let chance = table[(k + 10 * m + 1).clamp(0, 20 * m + 1) as usize] as f64 / 2f64.powi(64);
        for (x, weight) in nodes {
            let t = (k as f64 + 0.5 + x / 2.0) / m as f64;
            let mass = weight / (2.0 * m as f64) * (-t * t / 2.0).exp() / (2.0 * std::f64::consts::PI).sqrt();
            let (mut before, mut now) = (0.0, 1.0);
            for j in 0..=ORDERS {
                c[j] += chance * mass * now;
                (before, now) = (now, ((t + b) * now - (j as f64).sqrt() * before) / (j as f64 + 1.0).sqrt());
            }
            second += chance * chance * mass * (b * t + b * b / 2.0).exp();
        }
    }
    let p = c[0];
    let squares: Vec<f64> = c.iter().map(|x| (x / p).powi(2)).collect();
    let above = second / (p * p) - squares.iter().sum::<f64>();
    let term = |h: i32| {
        let (mut sum, mut choose) = (0.0, 1.0);
        for r in 1..=h {
            let rho = f64::from(r) / f64::from(h);
            let damped: f64 = (1..=ORDERS).map(|j| rho.powi(j as i32) * squares[j]).sum();
            choose *= f64::from(h - r + 1) / f64::from(r);
            sum += choose * (damped + rho.powi(ORDERS as i32 + 1) * above).sqrt().powi(r);
        }
        (256.0 * 256.0 / 2.0 * sum * sum).log2()
    };
    (p, (0..=25).map(term).collect())
}

#[test]
fn each_row_s_table_serves_its_bound_and_its_honest_signers() {
    use crate::tables::*;
    // B, the first and last counts of honest signers of the certificate, and the pass rate, from Table 2 of the proof
    // and Table 3 of the specification.
    let printed = [
        (&FOUR_7_10[..], (207, 5000), (4, 10), 0.7794),
        (&RAMP_9_13, (83, 2000), (5, 9), 0.7911),
        (&RAMP_13_19, (419, 10_000), (7, 13), 0.8039),
        (&RAMP_17_25, (427, 10_000), (9, 17), 0.8092),
        (&WIDE_17_25, (49, 1000), (9, 17), 0.7818),
    ];
    for row in ramp_rows() {
        let (b, d, cells, table) = matched(&row);
        let (_, bound, (first, last), pass) = *printed.iter().find(|x| x.0 == table).unwrap();
        assert_eq!(
            (b * bound.1, table.len() as u64),
            (d * bound.0, 20 * cells + 2),
            "{} of {}",
            row.t,
            row.n
        );
        assert!(first <= row.t - row.f && row.t <= last, "{} of {}", row.t, row.n);
        assert_eq!(row.cover(), crate::Cover::Theorem);
        // The entries bear the printed numbers out. At the row's B the leading term meets 2^-59 at each count that a
        // signer set can hold, and from the table's first count on.
        let (p, terms) = leading_terms(&table, cells, b as f64 / d as f64);
        assert!((p - pass).abs() < 5e-5, "{p}");
        assert!(
            (row.t - row.f..=row.t).chain(first..=last).all(|h| terms[usize::from(h)] < -59.0),
            "{terms:?}"
        );
        // Controls: it fails at one signer fewer, and at any count if B moves by 10^-9.
        assert!(terms[usize::from(first) - 1] > -59.0, "{terms:?}");
        let (_, off) = leading_terms(&table, cells, b as f64 / d as f64 + 1e-9);
        assert!(off[1..].iter().all(|&x| x > -59.0), "{off:?}");
    }
}

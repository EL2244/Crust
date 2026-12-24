//! Tests of the parts: the family of holder sets, the fast rest against the estimates it stands for, the shares'
//! sum, the key check, and the test's integer comparisons against exact arithmetic.
use crate::Parties;
use crate::Signer;
use crate::accept;
use crate::family;
use crate::keycheck;
use crate::params::Estimates;
use crate::params::GRID;
use crate::params::K;
use crate::params::L;
use crate::params::Row;
use crate::params::Test;

/// The bound, its denominator, the cells of a unit and the table of a row on a matched table.
fn matched(row: &Row) -> (u64, u64, u64, Vec<u64>) {
    match &row.test {
        Test::Matched { bound, over, cells, table } => (*bound, *over, *cells, table.clone()),
        _ => panic!("a row of another test"),
    }
}
use crate::params::WEIGHT;
use crate::piece;
use crate::sets;
use crate::share;
use num_bigint::BigInt;

fn parties(row: &Row, label: u8) -> Vec<Signer> {
    let seeds: Vec<[u8; 64]> = (0..row.parties()).map(|i| [label.wrapping_add(i as u8); 64]).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(crate::enrol).collect();
    for run in 0..10u8 {
        let (record, parcels) = crate::deal(row, &keys, &[label ^ run; 64]).unwrap();
        let loaded: Result<Vec<Signer>, _> = (0..row.parties())
            .map(|i| Signer::load(row, &seeds[i], i as u16 + 1, &record, &keys, &parcels[i]))
            .collect();
        if let Ok(all) = loaded {
            return all;
        }
    }
    panic!("ten runs failed")
}

#[test]
fn the_family_is_the_script_s() {
    // The first five sets that code/calc/variants/rime_wider_ramp.py draws for 17 of 25 and 30,000 sets.
    let row = Row::find(17, 25, 30_000).unwrap();
    let sets = family::holders(&row);
    assert_eq!(sets.len(), 30_000);
    assert_eq!(&sets[..5], &[0xa58243, 0x120521d, 0x8066aa, 0x870a86, 0x1cd2c00]);
    // For contrast: every set holds g parties, and the full family of 7 of 10 lists each set of 4 once.
    assert!(sets.iter().all(|&s| sets::size(s) == 9));
    let all = family::holders(&Row::find(7, 10, 0).unwrap());
    assert_eq!(all.len(), 210);
    assert!(all.windows(2).all(|w| w[0] != w[1]));
}

/// The rest, computed group by group: the share less the rounded sum of each group's whole estimate times its weight.
fn rest_by_groups(p: &Signer, s: Parties) -> Vec<[i64; 256]> {
    let row = p.group().row();
    let lcm = row.lcm();
    let mut x = vec![[0i64; 256]; L + K];
    let mut acc = vec![[0i64; 256]; L + K];
    for m in 0..p.held.len() {
        let k = sets::size(p.held[m] & s) as i64;
        for l in 0..L + K {
            for j in 0..256 {
                x[l][j] += lcm / k * i64::from(p.pieces.0[share::SIZE * m + 256 * l + j]);
            }
        }
    }
    for n in 0..p.noises.len() {
        let (group, noise) = (&p.noises[n].0, &p.noises[n].1);
        let Estimates::Every { beta, .. } = &row.estimates else { panic!("a family of groups") };
        let w = beta[sets::size(group & s & !sets::one(p.i))];
        let mut estimate = vec![[0i64; 256]; L + K];
        for m in 0..p.held.len() {
            if p.held[m] & group == *group {
                for l in 0..L + K {
                    for j in 0..256 {
                        estimate[l][j] += i64::from(p.pieces.0[share::SIZE * m + 256 * l + j]);
                    }
                }
            }
        }
        for l in 0..L + K {
            for j in 0..256 {
                acc[l][j] += w * (estimate[l][j] + i64::from(noise.0[l][j]));
            }
        }
    }
    for l in 0..L + K {
        for j in 0..256 {
            x[l][j] -= (lcm * acc[l][j] + (1 << (WEIGHT - 1))) >> WEIGHT;
        }
    }
    x
}

#[test]
fn the_rest_subtracts_the_estimates_alone() {
    let row = Row::find(7, 10, 0).unwrap();
    let all = parties(&row, 3);
    for s in [0b0001111111u64, 0b1010101111, 0b1111111000] {
        for i in sets::members(s) {
            let p = &all[usize::from(i) - 1];
            let (_, rest) = p.share(s);
            assert_eq!(*rest.0, rest_by_groups(p, s), "party {i}");
        }
    }
    // For contrast: one noise moved moves the rest.
    let mut p = parties(&row, 3).remove(0);
    let before = p.share(0b1111111).1.0.clone();
    p.noises[0].1.0[0][0] += 1 << 12;
    assert_ne!(*p.share(0b1111111).1.0, *before);
}

#[test]
fn shares_sum_to_the_key_and_its_fraction() {
    let row = Row::find(7, 10, 0).unwrap();
    let all = parties(&row, 5);
    let s = 0b0110111011u64;
    let mut sum = vec![[0i64; 256]; L + K];
    for i in sets::members(s) {
        let (x, _) = all[usize::from(i) - 1].share(s);
        for l in 0..L + K {
            for j in 0..256 {
                sum[l][j] += x.0[l][j];
            }
        }
    }
    // Every piece has a holder in the set, and each holds it with weight one over their count: the sum is L times the
    // sum of all pieces, on the grid.
    let holders = family::holders(&row);
    let mut total = vec![[0i64; 256]; L + K];
    for u in &holders {
        let owner = &all[usize::from(sets::members(*u)[0]) - 1];
        let at = owner.held.iter().position(|h| h == u).unwrap();
        for l in 0..L + K {
            for j in 0..256 {
                total[l][j] += row.lcm() * i64::from(owner.pieces.0[share::SIZE * at + 256 * l + j]);
            }
        }
    }
    assert_eq!(sum, total);
    // The fraction in the record is that sum mod 1 on the grid.
    let phi = &all[0].group().fraction;
    let inverse = crate::group::power(1 << GRID, mldsa::Q - 2);
    for j in 0..256 {
        let f = (total[0][j] / row.lcm()).rem_euclid(1 << GRID) as u32;
        assert_eq!(phi[0][j], mldsa::ring::mul(f, inverse));
    }
}

#[test]
fn the_key_check_refuses_a_long_rest() {
    let row = Row::find(9, 13, 0).unwrap();
    let mut r = piece::zero_long();
    // A rest of energy near the bound passes; twice as long fails. The scale is D = 2^10 L.
    let d = share::scale(&row) as f64;
    let (bound, over, _, _) = matched(&row);
    let room = (32.0 * ((row.variance - crate::params::RESERVE) as f64)).sqrt() * bound as f64 / over as f64;
    // Spread over the first part with signs of no pattern, so that c r has about 49 times the energy of r and the
    // check's term for other lags adds about half as much again.
    let each = room / 7.0 / (1280f64).sqrt() * d;
    let mut state = 7u64;
    for l in 0..L {
        for j in 0..256 {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let size = (0.6 * each) as i64;
            r.0[l][j] = if state >> 63 == 0 { size } else { -size };
        }
    }
    let shortened = keycheck::passes(&row, &r.0);
    for l in 0..L {
        for j in 0..256 {
            r.0[l][j] *= 2;
        }
    }
    assert!(shortened);
    assert!(!keycheck::passes(&row, &r.0));
}

/// The entry of the table by exact arithmetic: the number of edges that the score reaches.
fn exact_entry(row: &Row, p: i128, s: i128, pad: i64) -> u64 {
    let (bound, over, cells, table) = matched(row);
    let (z, b, m) = (BigInt::from(32 * row.variance), BigInt::from(bound), BigInt::from(cells));
    let (d, scaled) = (BigInt::from(over), BigInt::from(share::scale(row)));
    let room = &b * &b * &scaled * &scaled * &z - &d * &d * BigInt::from(s);
    let variance = BigInt::from((1u128 << 31) + (1 << 59) + (1 << 87) + (1 << 115));
    let left = &m * &m * BigInt::from(pad) * BigInt::from(pad) * &z * &room;
    let mut count = 0;
    for j in 0..table.len() as i64 - 1 {
        let gap = (BigInt::from(j) - BigInt::from(10) * &m) * &b * &scaled * &z - &m * &d * BigInt::from(p);
        let right = &variance * &gap * &gap;
        let zero = BigInt::from(0);
        let reached = if pad >= 0 { gap < zero || left >= right } else { gap < zero && left <= right };
        count += usize::from(reached);
    }
    table[count]
}

#[test]
fn the_test_compares_as_exact_arithmetic_does() {
    let row = Row::find(17, 25, 0).unwrap();
    let d = share::scale(&row) as f64;
    let z = 32.0 * row.variance as f64;
    let (bound, over, _, _) = matched(&row);
    let b = bound as f64 / over as f64;
    let mut state = 1u64;
    let mut next = || {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (state >> 11) as f64 / (1u64 << 53) as f64
    };
    for _ in 0..300 {
        // A shift of energy below B^2 D^2 Z, a product of the size that a nonce gives, and a pad of about 2^57.5.
        let s = (next() * 0.9 * b * b * d * d * z) as i128;
        let p = ((next() - 0.5) * 8.0 * (z * s as f64).sqrt()) as i128;
        let pad = ((next() - 0.5) * 6.0 * (2f64).powf(57.5)) as i64;
        assert_eq!(accept::entry(&row, p, s, pad), exact_entry(&row, p, s, pad));
    }
    // A coin below the entry accepts, and a coin equal to the entry does not.
    assert!(accept::accept(5, 4) == 1 && accept::accept(5, 5) == 0);
}

/// One run of key generation among all parties of a row, in memory, in which change may rewrite the entries of a
/// round after it has seen all of them, with the runs' states at hand to sign. It gives the refusals of the first
/// round in which a party refuses, each with its party (none if the key stands).
fn keygen_run(
    row: &Row,
    label: u8,
    at: u8,
    change: impl Fn(&mut Vec<Vec<u8>>, &mut [crate::KeyGen]),
) -> Vec<(usize, crate::Abort)> {
    let n = row.parties();
    let seeds: Vec<[u8; 64]> = (0..n).map(|i| [label.wrapping_add(i as u8); 64]).collect();
    let enrolments: Vec<Vec<u8>> = seeds.iter().map(crate::enrol).collect();
    let description = crate::describe(row, &enrolments).unwrap();
    let mut relay = crate::Relay::new(&description).unwrap();
    let (mut states, mut messages) = (Vec::new(), Vec::new());
    for i in 0..n {
        let (k, m) = crate::KeyGen::start(&seeds[i], i as u16 + 1, &description, &[label; 32]).unwrap();
        states.push(k);
        messages.push(m);
    }
    for round in 1..9u8 {
        if round == at {
            change(&mut messages, &mut states);
        }
        let reply = relay.round(&messages).unwrap();
        let (mut next, mut sent, mut refusals) = (Vec::new(), Vec::new(), Vec::new());
        for (j, k) in states.into_iter().enumerate() {
            match k.reply(&reply) {
                Ok(crate::Next::Send(k, m)) => {
                    next.push(*k);
                    sent.push(m);
                }
                Ok(crate::Next::Done(..)) => {}
                Err(e) => refusals.push((j + 1, e)),
            }
        }
        if !refusals.is_empty() {
            return refusals;
        }
        (states, messages) = (next, sent);
    }
    Vec::new()
}

#[test]
fn the_tables_keep_their_digests() {
    // SHAKE256 of each table's entries, which the comments in tables.rs give, so that a copy can be checked.
    let digest = |t: &[u64]| {
        let mut bytes = Vec::new();
        for v in t {
            bytes.extend_from_slice(&v.to_le_bytes());
        }
        let mut out = [0u8; 32];
        mldsa::Xof::shake256().with(&bytes).finish().squeeze(&mut out);
        out.iter().map(|b| format!("{b:02x}")).collect::<String>()
    };
    use crate::tables::*;
    assert_eq!(digest(&RAMP_9_13), "933b4a6d2c9781c82bcdfa9d134f6d260599863287755e720d4404930c8c165f");
    assert_eq!(digest(&RAMP_13_19), "efc0a34bcf022f136c7f77c499bfba14861ab81bd26a947f543019a9c4a8ade2");
    assert_eq!(digest(&RAMP_17_25), "3512306d9a9c78c81c434e9dc0848890a6e5ebaf79a5d7105042feb8fad932fd");
    assert_eq!(digest(&FOUR_7_10), "89f3a05ab64b27936a479d034d4780bf84e96fe7797362efbfd80669d3942fa0");
    assert_eq!(digest(&WIDE_17_25), "2122876c5d4b1f2eafe32c3c7767f7245b5a52b18efb06983eb052274c8c8272");
    // For contrast: one entry moved changes the digest.
    let mut moved = RAMP_9_13;
    moved[100] ^= 1;
    assert_ne!(digest(&moved), digest(&RAMP_9_13));
}

fn group_row() -> Row {
    Row::find_form(2, 3, 10, 0, false).unwrap()
}

#[test]
fn a_group_that_misses_a_coalition_holds_a_piece_that_the_coalition_lacks() {
    // A group's noise key hashes the seeds of the pieces that all its members hold. The coalition of parties 1 and 2
    // holds a piece if one of them holds it; it derives a group's key only if it holds all those pieces.
    let row = group_row();
    let (holders, groups, coalition) = (family::holders(&row), family::groups(&row), 0b11u64);
    for g in groups {
        let derivable = holders.iter().filter(|&&u| u & g == g).all(|&u| u & coalition != 0);
        // A group that misses the coalition holds the hidden piece, whose holders are all honest; a group that meets
        // it, for contrast, has a corrupt member who holds every piece that the group holds.
        assert_eq!(derivable, g & coalition != 0, "group {g:#x}");
    }
}

#[test]
fn the_group_rest_subtracts_the_estimates_alone() {
    let row = group_row();
    let all = parties(&row, 9);
    let Estimates::Family { fixed, .. } = &row.estimates else { panic!("a family") };
    let s = 0b0100100001u64;
    for i in sets::members(s) {
        let p = &all[usize::from(i) - 1];
        let groups: Vec<Parties> = p.noises.iter().map(|x| x.0).collect();
        let ratios = crate::posterior::ratios(&row, &groups);
        let weights = crate::posterior::weights(&p.held, &groups, &ratios, *fixed);
        // Each group's whole estimate, then each piece's mean from the estimates alone.
        let (np, ng) = (p.held.len(), groups.len());
        let mut estimates = vec![vec![0i64; share::SIZE]; ng];
        for g in 0..ng {
            for c in 0..share::SIZE {
                estimates[g][c] = i64::from(p.noises[g].1.0[c / 256][c % 256]);
                for m in 0..np {
                    if p.held[m] & groups[g] == groups[g] {
                        estimates[g][c] += i64::from(p.pieces.0[share::SIZE * m + c]);
                    }
                }
            }
        }
        let (x, rest) = p.share(s);
        for c in 0..share::SIZE {
            let mut mean = 0i128;
            for m in 0..np {
                let part = i128::from(row.lcm() / i64::from((p.held[m] & s).count_ones()));
                let mut y = 0i128;
                for g in 0..ng {
                    y += i128::from(weights[m * ng + g]) * i128::from(estimates[g][c]);
                }
                mean += part * y;
            }
            let mean = (mean + (1 << (fixed - 1))) >> fixed;
            assert_eq!(rest.0[c / 256][c % 256], x.0[c / 256][c % 256] - mean as i64);
        }
    }
}

#[test]
fn a_caller_s_row_gives_shares_that_sum_to_the_key() {
    // Parameters of the caller's: five of seven, every party's own estimate and all pairs, pieces of variances 20 and
    // 2, noises ten times wider for a party alone and five times for a pair.
    let sizes = [(1, 0, [200 * 256, 20 * 256]), (2, 0, [100 * 256, 10 * 256])];
    let row = Row::groups(5, 7, [20 * 256, 2 * 256], &sizes).unwrap();
    let seeds: Vec<[u8; 64]> = (0..7).map(|i| [60 + i as u8; 64]).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(crate::enrol).collect();
    let (record, parcels) = crate::deal(&row, &keys, &[61; 64]).unwrap();
    let all: Vec<Signer> = (0..7)
        .map(|i| crate::parts::load(&row, &seeds[i], i as u16 + 1, &record, &keys, &parcels[i]).unwrap())
        .collect();
    let s = 0b1011011u64;
    let mut sum = vec![[0i64; 256]; L + K];
    let mut scale = 0;
    for i in sets::members(s) {
        let (x, _, d) = crate::parts::share(&all[usize::from(i) - 1], s).unwrap();
        scale = d;
        for l in 0..L + K {
            for j in 0..256 {
                sum[l][j] += x[l][j];
            }
        }
    }
    // The shares sum to D times the key, whose image is the group's t = 2^13 t1 + t0.
    let g = all[0].group();
    let (rho, t1, t0) = crate::parts::key(g);
    let a = mldsa::sample::expand_a(mldsa::Set::MlDsa65, &rho);
    let mut lifted = vec![[0u32; 256]; L + K];
    for l in 0..L + K {
        for j in 0..256 {
            assert_eq!(sum[l][j] % scale, 0);
            lifted[l][j] = mldsa::ring::reduce_signed(sum[l][j] / scale);
        }
    }
    let t = piece::image(&a, &lifted);
    for l in 0..K {
        for j in 0..256 {
            assert_eq!(t.0[l][j], mldsa::ring::reduce_signed((t1[l][j] << 13) + t0[l][j]));
        }
    }
    // For contrast: a set with a party twice too few is refused.
    assert!(crate::parts::share(&all[0], 0b11).is_err());
    assert!(crate::parts::pair_key(&all[0], 2).unwrap() == crate::parts::pair_key(&all[1], 1).unwrap());
}

/// The time of the key check over a sample of the signer sets of party 1, and of the load before it. Run with
/// cargo test --release -p rime-wider --lib -- --ignored --nocapture key_check_time, and ROW=ramp-17-25-30000,
/// ramp-13-19, groups-3-64 or groups-5-25, and SETS for the size of the sample.
#[test]
#[ignore]
fn key_check_time() {
    let name = std::env::var("ROW").unwrap_or("ramp-13-19".into());
    let sample: usize = std::env::var("SETS").ok().and_then(|x| x.parse().ok()).unwrap_or(200);
    let row = match name.as_str() {
        "ramp-17-25-30000" => Row::find(17, 25, 30_000),
        "ramp-17-25" => Row::find(17, 25, 0),
        "ramp-13-19" => Row::find(13, 19, 0),
        "groups-3-64" => Row::find_form(2, 3, 64, 0, false),
        "groups-5-25" => Row::find_form(2, 5, 25, 0, false),
        "groups-3-25" => Row::find_form(2, 3, 25, 0, false),
        "ramp-7-10" => Row::find(7, 10, 0),
        _ => Row::find(9, 13, 0),
    }
    .expect("a row");
    let start = std::time::Instant::now();
    let seeds: Vec<[u8; 64]> = (0..row.parties()).map(|i| [i as u8; 64]).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(crate::enrol).collect();
    let (record, parcels) = crate::deal(&row, &keys, &[1; 64]).unwrap();
    let dealt = start.elapsed().as_secs_f64();
    let g = crate::Group::read(&record).unwrap();
    let start = std::time::Instant::now();
    // Party 1's seeds, as Signer::load opens them.
    let kem = crate::hash::sub_seed64(&seeds[0], b"kem");
    let count = sets::holding(&g.holders, 1).len();
    let mut opened =
        crate::hash::parcel_pad(&crate::ext::decaps(&kem.0, &parcels[0][..1568]).0, 32 * count + 64);
    crate::wipe::xor(&mut opened.0, &parcels[0][1568..]);
    let p = Signer::unchecked(g, 1, &opened.0[..32 * count]).unwrap();
    let loaded = start.elapsed().as_secs_f64();
    let all = p.sets();
    let chosen: Vec<Parties> = all.iter().step_by((all.len() / sample).max(1)).copied().collect();
    let start = std::time::Instant::now();
    let fine = p.checked_in(&chosen);
    let each = start.elapsed().as_secs_f64() / chosen.len() as f64;
    let start = std::time::Instant::now();
    let rests = crate::share::shares_and_rests(
        &p.g.row,
        1,
        &chosen[..64.min(chosen.len())],
        &p.held,
        &p.pieces.0,
        &p.noises,
        &p.residuals.0,
    );
    let sums = start.elapsed().as_secs_f64() / rests.len() as f64;
    let start = std::time::Instant::now();
    for r in &rests {
        assert!(crate::keycheck::passes(&p.g.row, &r.1.0));
    }
    let check = start.elapsed().as_secs_f64() / rests.len() as f64;
    println!("of which the sums {:.2} ms and the check {:.2} ms a set", 1000.0 * sums, 1000.0 * check);
    println!(
        "{name}: dealt in {dealt:.1} s; party 1 holds {} pieces and {} groups, loaded in {loaded:.1} s; key check {:.2} ms a \
         set over {} of {} sets (all pass: {fine}), so {:.0} s for all",
        p.held.len(),
        p.noises.len(),
        1000.0 * each,
        chosen.len(),
        all.len(),
        each * all.len() as f64
    );
}

#[test]
fn a_description_must_hold_the_party_s_own_keys_and_no_repeats() {
    let row = Row::find(7, 10, 0).unwrap();
    let seeds: Vec<[u8; 64]> = (0..10).map(|i| [80 + i as u8; 64]).collect();
    let enrolments: Vec<Vec<u8>> = seeds.iter().map(crate::enrol).collect();
    let good = crate::describe(&row, &enrolments).unwrap();
    // For contrast: the true description starts a run at every place.
    for i in 0..10 {
        assert!(crate::KeyGen::start(&seeds[i], i as u16 + 1, &good, &[0; 32]).is_ok());
    }
    // Another encapsulation key beside party 3's own identity key: party 3 refuses to start, so its seeds never go
    // under a key that it does not hold.
    let mut swapped = enrolments.clone();
    let foreign = crate::enrol(&[200; 64]);
    swapped[2][crate::keygen::IDENTITY..].copy_from_slice(&foreign[crate::keygen::IDENTITY..]);
    let bad = crate::describe(&row, &swapped).unwrap();
    assert_eq!(crate::KeyGen::start(&seeds[2], 3, &bad, &[0; 32]).err(), Some(crate::Abort::Refused));
    // Party 1's identity key listed again at place 5: every party refuses the description, and names nobody, since
    // either place may have copied the other.
    let mut repeated = enrolments.clone();
    repeated[4][..crate::keygen::IDENTITY].copy_from_slice(&enrolments[0][..crate::keygen::IDENTITY]);
    assert_eq!(crate::describe(&row, &repeated).err(), Some(crate::Abort::Nobody));
    let mut raw = good.clone();
    let at = 5 + 64 + 4 * enrolments[0].len();
    raw[at..at + crate::keygen::IDENTITY].copy_from_slice(&enrolments[0][..crate::keygen::IDENTITY]);
    assert_eq!(crate::KeyGen::start(&seeds[0], 1, &raw, &[0; 32]).err(), Some(crate::Abort::Nobody));
}

#[test]
fn a_dealer_that_deals_apart_is_caught_and_no_honest_party_is_named() {
    // Party 1 seals party 2 another seed for the first piece that it deals it, and signs that entry. Each holder of
    // that piece lists a digest of its seed, and the digests differ: the run ends, naming nobody rather than an
    // honest holder.
    let row = Row::find(7, 10, 0).unwrap();
    let apart = |m: &mut Vec<Vec<u8>>, states: &mut [crate::KeyGen]| {
        let mut body = m[0][..m[0].len() - crate::keygen::SIGNATURE].to_vec();
        body[0] ^= 1;
        m[0] = states[0].resign(body);
    };
    // For contrast: an honest dealer, and the key stands.
    assert!(keygen_run(&row, 120, 2, |_, _| ()).is_empty());
    let refusals = keygen_run(&row, 120, 2, apart);
    // Party 2 and the other holders of the piece refuse, each naming nobody.
    assert!(refusals.iter().any(|r| r.0 == 2) && refusals.len() >= 2, "{refusals:?}");
    assert!(refusals.iter().all(|r| r.1 == crate::Abort::Nobody), "{refusals:?}");
}

#[test]
fn the_weights_of_every_group_leave_the_rests_of_the_fit() {
    // The budgets of Glaze's fit before recentring, in units of rho^2: at exactly T the rest's variance is 2.222 at 13
    // of 19 and 2.377 at 17 of 25.
    let noise13 = [55.66, 72.67, 297.3, 241.4, 182.3, 64.83];
    let (_, v13) = crate::big::weights(19, 13, 13, 10.06, &noise13, None);
    let noise17 = [86.28, 143.3, 917.8, 976.4, 1333.0, 908.1, 428.7, 114.3];
    let (_, v17) = crate::big::weights(25, 17, 17, 13.49, &noise17, None);
    assert!((v13 - 2.222).abs() < 0.01 && (v17 - 2.377).abs() < 0.01, "{v13} {v17}");
    // Glaze's recentred budgets, with the dealer's noise of 100 rho^2 in u_0, leave 2.25 and 2.40.
    let (_, r13) =
        crate::big::weights(19, 13, 13, 10.17, &[56.25, 73.44, 300.4, 244.0, 184.3, 65.51], Some(100.0));
    let noise = [87.2, 144.8, 927.6, 986.8, 1347.0, 917.8, 433.2, 115.5];
    let (_, r17) = crate::big::weights(25, 17, 17, 13.63, &noise, Some(100.0));
    assert!((r13 - 2.25).abs() < 0.01 && (r17 - 2.40).abs() < 0.01, "{r13} {r17}");
    // For contrast: with no estimates worth reading (all noise huge), the rest is the share.
    let (_, v) = crate::big::weights(25, 17, 17, 13.49, &[1e30; 8], None);
    let share: f64 =
        (0..9).map(|e| 13.49 * choose_f(16, e) * choose_f(8, 8 - e) / ((1 + e) as f64).powi(2)).sum();
    assert!((v - share).abs() / share < 1e-6);
}

fn choose_f(n: i64, k: i64) -> f64 {
    if k < 0 || k > n {
        return 0.0;
    }
    (0..k).fold(1.0, |acc, j| acc * (n - j) as f64 / (j + 1) as f64)
}

/// One draw of a big deal for ML-DSA-65.
fn big_draw(shape: &gauss::Shape, key: &[u8; 64], label: &[u8], mask: u64) -> Vec<[i32; 256]> {
    crate::big::Room::new(shape.blocks(), 11).draw(shape, key, label, mask).to_vec()
}

fn big_spec(set: u8) -> crate::big::Spec {
    // 9 of 13, groups of one to four, with a budget of the kind that Glaze fits.
    let noise = [40.0, 50.0, 80.0, 60.0];
    let rho2 = if set == 87 { [(1, 1), (439_569, 1_000_000)] } else { [(5184, 100), (2_175_625, 1_000_000)] };
    crate::big::Spec {
        set,
        t: 9,
        n: 13,
        rho2,
        alpha: (600, 100),
        noise: noise.iter().map(|&v: &f64| ((v * 100.0).round() as u64, 100)).collect(),
        recentre: None,
    }
}

#[test]
fn a_big_key_s_shares_sum_to_it_and_its_rests_have_the_model_s_width() {
    for set in [65u8, 87] {
        let spec = big_spec(set);
        let (l, k) = if set == 87 { (7, 8) } else { (5, 6) };
        let s: Parties = (1 << 9) - 1;
        let everyone: Parties = (1 << 13) - 1;
        let mut asked: Vec<(u16, Parties)> = sets::members(s).into_iter().map(|i| (i, s)).collect();
        asked.push((1, everyone));
        let dealt = crate::big::deal(&spec, &[set; 64], &asked).unwrap();
        // The shares of the set sum to D times the key, whose image is t.
        let mut sum = vec![[0i64; 256]; l + k];
        let mut d = 0;
        for r in dealt.rests.iter().filter(|r| r.1 == s) {
            d = r.4;
            for p in 0..l + k {
                for j in 0..256 {
                    sum[p][j] += r.2[p][j];
                }
            }
        }
        let mldsa_set = if set == 87 { mldsa::Set::MlDsa87 } else { mldsa::Set::MlDsa65 };
        let a = mldsa::sample::expand_a(mldsa_set, &dealt.rho);
        let mut lifted = vec![[0u32; 256]; l + k];
        for p in 0..l + k {
            for j in 0..256 {
                assert_eq!(sum[p][j] % d, 0);
                lifted[p][j] = mldsa::ring::reduce_signed(sum[p][j] / d);
            }
        }
        let mut image = vec![[0u32; 256]; k];
        a.times(&lifted[..l], &mut image);
        for r in 0..k {
            mldsa::ring::add_assign(&mut image[r], &lifted[l + r]);
            for j in 0..256 {
                assert_eq!(image[r][j], mldsa::ring::reduce_signed((dealt.t1[r][j] << 13) + dealt.t0[r][j]));
            }
        }
        // The rest of party 1 in the set has about the variance that the weights leave, in each part.
        let model = dealt.variance.iter().find(|v| v.0 == 9).unwrap().1;
        let r = &dealt.rests.iter().find(|r| r.0 == 1 && r.1 == s).unwrap().3;
        let rho2 = |part: usize| spec.rho2[part].0 as f64 / spec.rho2[part].1 as f64;
        for (part, polys) in [(0usize, 0..l), (1, l..l + k)] {
            let count = (polys.end - polys.start) * 256;
            let mut sq = 0.0;
            for p in polys {
                for j in 0..256 {
                    let x = r[p][j] as f64 / d as f64;
                    sq += x * x;
                }
            }
            let seen = sq / count as f64 / rho2(part);
            assert!((seen / model - 1.0).abs() < 0.12, "set {set} part {part}: {seen} against {model}");
        }
        // For contrast: the share alone is far wider than the rest.
        let x = &dealt.rests.iter().find(|r| r.0 == 1 && r.1 == s).unwrap().2;
        let wide: f64 = (0..256).map(|j| (x[0][j] as f64 / d as f64).powi(2)).sum::<f64>() / 256.0 / rho2(0);
        assert!(wide > 3.0 * model);
    }
}

#[test]
fn a_big_key_s_rest_subtracts_its_estimates_alone() {
    // At 5 of 7, groups of one and two: each estimate formed whole, then the weights of the set's size, rounded as
    // deal rounds them, give the rest that deal gives through its classes of pieces.
    let spec = crate::big::Spec {
        set: 65,
        t: 5,
        n: 7,
        rho2: [(5184, 100), (2_175_625, 1_000_000)],
        alpha: (37, 10),
        noise: vec![(1153, 100), (639, 100)],
        recentre: None,
    };
    let s: Parties = 0b0110111;
    let dealt = crate::big::deal(&spec, &[7; 64], &[(2, s), (2, 0b1111111)]).unwrap();
    let (piece, noise) = crate::big::shapes(&spec);
    let streams = crate::big::stream_key(&spec, &[7; 64]);
    for r in &dealt.rests {
        let (i, set, share, rest, d) = (r.0, r.1, &r.2, &r.3, r.4);
        let (w, _) = crate::big::weights(7, 5, sets::size(set) as u16, 3.7, &[11.53, 6.39], None);
        let mut acc = vec![0i128; share::SIZE];
        for size in 1..3u16 {
            for g in sets::all(7, size).into_iter().filter(|&g| sets::has(g, i)) {
                let a = sets::size(g & set) as i64 - 1;
                let beta = w.iter().find(|x| x.0 == i64::from(size) && x.1 == a).map(|x| x.2).unwrap_or(0.0);
                let beta = (beta * (1u64 << 30) as f64).round() as i128;
                let mut h = big_draw(&noise[usize::from(size) - 1], &streams, b"noise", g);
                for u in sets::all(7, 3).into_iter().filter(|&u| u & g == g) {
                    let p = big_draw(&piece, &streams, b"piece", u);
                    for c in 0..share::SIZE {
                        h[c / 256][c % 256] += p[c / 256][c % 256];
                    }
                }
                for c in 0..share::SIZE {
                    acc[c] += beta * i128::from(h[c / 256][c % 256]);
                }
            }
        }
        for c in 0..share::SIZE {
            let mean = (i128::from(d) * acc[c] + (1 << 29)) >> 30;
            assert_eq!(rest[c / 256][c % 256], share[c / 256][c % 256] - mean as i64, "set {set:#b}, {c}");
        }
    }
}

#[test]
fn the_noise_in_u0_of_a_big_key_has_the_variance_of_m_rounded_noises() {
    // The rows 13 of 19 and 17 of 25, at the widths of both sets, in units of 2^-16.
    let widths =
        [(5184, 100), (2_175_625, 1_000_000), (1, 1), (439_569, 1_000_000), (49, 100), (2025, 10_000)];
    for (t, n) in [(13u16, 19u16), (17, 25)] {
        for w in widths {
            let (m, noise) = (u64::from(n - t + 1), vec![]);
            let spec = crate::big::Spec { set: 87, t, n, rho2: [w; 2], alpha: (1, 1), noise, recentre: None };
            let nearest = (2 * 100 * w.0 * 65536 + m * w.1) / (2 * m * w.1);
            assert_eq!(crate::big::drawn_u0(&spec, (100, 1), 1), (m * nearest, 65536));
        }
    }
    // The integers of lean/Ml87/Glaze/Joined/Witness/Dealt.lean for row 203.
    let rho2 = [widths[2], widths[3]];
    let spec = crate::big::Spec { set: 87, t: 17, n: 25, rho2, alpha: (1, 1), noise: vec![], recentre: None };
    assert_eq!([0, 1].map(|part| crate::big::drawn_u0(&spec, (100, 1), part).0), [6_553_602, 2_880_756]);
    // At 2 of 10 the variance 2 is drawn at 9 * 14,564 = 2^17 + 4 units. The key is minus the noise.
    let (rho2, noise) = ([(1, 1); 2], vec![(4096, 1); 8]);
    let spec = crate::big::Spec { set: 65, t: 2, n: 10, rho2, alpha: (4, 1), noise, recentre: Some((2, 1)) };
    let seed = [155; 64];
    let dealt = crate::big::deal(&spec, &seed, &[(1, 0b11), (2, 0b11)]).unwrap();
    let draw = |v| {
        let shape = gauss::Shape::new((v, 65536), (v, 65536), 5, 6);
        big_draw(&shape, &crate::big::stream_key(&spec, &seed), b"recentre", 0)
    };
    let (nu, once) = (draw(131_076), draw(131_072));
    assert!(nu != once);
    let d = dealt.rests[0].4;
    for p in 0..11 {
        for j in 0..256 {
            let sum: i64 = dealt.rests.iter().map(|r| r.2[p][j]).sum();
            assert_eq!(dealt.u0[p][j] - sum / d, i64::from(nu[p][j]));
        }
    }
}

#[test]
fn a_recentred_big_key_is_the_sum_less_u0() {
    // 9 of 13, groups of one to four, and the dealer's noise of 260 in u_0.
    let spec = crate::big::Spec {
        set: 65,
        t: 9,
        n: 13,
        rho2: [(5184, 100), (2_175_625, 1_000_000)],
        alpha: (600, 100),
        noise: vec![(4000, 100), (5000, 100), (8000, 100), (6000, 100)],
        recentre: Some((26000, 100)),
    };
    let s: Parties = (1 << 9) - 1;
    let asked: Vec<(u16, Parties)> = sets::members(s).into_iter().map(|i| (i, s)).collect();
    let dealt = crate::big::deal(&spec, &[9; 64], &asked).unwrap();
    assert_eq!(dealt.u0.len(), 11);
    // The shares sum to D times the sum of the pieces; less D u_0 it is D times the key, whose image is t.
    let mut sum = vec![[0i64; 256]; 11];
    let mut d = 0;
    for r in &dealt.rests {
        d = r.4;
        for p in 0..11 {
            for j in 0..256 {
                sum[p][j] += r.2[p][j];
            }
        }
    }
    let a = mldsa::sample::expand_a(mldsa::Set::MlDsa65, &dealt.rho);
    let mut lifted = vec![[0u32; 256]; 11];
    for p in 0..11 {
        for j in 0..256 {
            lifted[p][j] = mldsa::ring::reduce_signed(sum[p][j] / d - dealt.u0[p][j]);
        }
    }
    let mut image = vec![[0u32; 256]; 6];
    a.times(&lifted[..5], &mut image);
    for r in 0..6 {
        mldsa::ring::add_assign(&mut image[r], &lifted[5 + r]);
        for j in 0..256 {
            assert_eq!(image[r][j], mldsa::ring::reduce_signed((dealt.t1[r][j] << 13) + dealt.t0[r][j]));
        }
    }
    // The key is narrow: its first part has about the variance of the dealer's noise, 260 rho^2.
    let key: f64 =
        (0..256).map(|j| ((sum[0][j] / d - dealt.u0[0][j]) as f64).powi(2)).sum::<f64>() / 256.0 / 51.84;
    assert!(key > 13.0 * 20.0 * 0.7 && key < 13.0 * 20.0 * 1.3, "{key}");
    // Party 1's rest has about the variance that the weights with u_0 leave, in each part.
    let model = dealt.variance.iter().find(|v| v.0 == 9).unwrap().1;
    let r = &dealt.rests.iter().find(|r| r.0 == 1).unwrap().3;
    for (part, polys, rho2) in [(0, 0..5, 51.84), (1, 5..11, 2.175625)] {
        let count = (polys.end - polys.start) * 256;
        let sq: f64 = polys
            .flat_map(|p| (0..256).map(move |j| (p, j)))
            .map(|(p, j)| (r[p][j] as f64 / d as f64).powi(2))
            .sum();
        let seen = sq / count as f64 / rho2;
        assert!((seen / model - 1.0).abs() < 0.15, "part {part}: {seen} against {model}");
    }
    // For contrast: u_0 read as an estimate narrows the rest below the rest with no u_0.
    let (_, with) = crate::big::weights(13, 9, 9, 6.0, &[40.0, 50.0, 80.0, 60.0], Some(260.0));
    let (_, without) = crate::big::weights(13, 9, 9, 6.0, &[40.0, 50.0, 80.0, 60.0], None);
    assert!(with < without);
}

#[test]
fn a_relying_party_checks_a_record_by_its_certificate() {
    let row = Row::find(7, 10, 0).unwrap();
    let seeds: Vec<[u8; 64]> = (0..10).map(|i| [150 + i as u8; 64]).collect();
    let enrolments: Vec<Vec<u8>> = seeds.iter().map(crate::enrol).collect();
    let description = crate::describe(&row, &enrolments).unwrap();
    let mut relay = crate::Relay::new(&description).unwrap();
    let (mut states, mut messages) = (Vec::new(), Vec::new());
    for i in 0..10 {
        let (k, m) = crate::KeyGen::start(&seeds[i], i as u16 + 1, &description, &[1; 32]).unwrap();
        states.push(k);
        messages.push(m);
    }
    let (record, certificate) = loop {
        let reply = relay.round(&messages).unwrap();
        let (mut next, mut sent, mut done) = (Vec::new(), Vec::new(), None);
        for k in states {
            match k.reply(&reply).unwrap() {
                crate::Next::Send(k, m) => {
                    next.push(*k);
                    sent.push(m);
                }
                crate::Next::Done(_, record, certificate) => done = Some((record, certificate)),
            }
        }
        if let Some(d) = done {
            break d;
        }
        (states, messages) = (next, sent);
    };
    assert!(crate::check_record(&description, &record, &certificate).is_ok());
    // A record of another description, or one signature changed, fails.
    let mut other = enrolments.clone();
    other.swap(0, 1);
    let described = crate::describe(&row, &other).unwrap();
    assert!(crate::check_record(&described, &record, &certificate).is_err());
    let mut changed = certificate.clone();
    changed[64 + 100] ^= 1;
    // Whoever hands it over chose those bytes, so the refusal names nobody.
    assert_eq!(crate::check_record(&description, &record, &changed).err(), Some(crate::Abort::Refused));
    // A record of under five bytes is refused, not a crash.
    for short in [&record[..0], &record[..3], &record[..4]] {
        assert!(crate::check_record(&description, short, &certificate).is_err());
    }
}

#[test]
fn silence_and_repeated_enrolments_name_nobody() {
    let row = Row::find(7, 10, 0).unwrap();
    let seeds: Vec<[u8; 64]> = (0..10).map(|i| [170 + i as u8; 64]).collect();
    let enrolments: Vec<Vec<u8>> = seeds.iter().map(crate::enrol).collect();
    let description = crate::describe(&row, &enrolments).unwrap();
    let mut relay = crate::Relay::new(&description).unwrap();
    let mut messages: Vec<Vec<u8>> = (0..10)
        .map(|i| crate::KeyGen::start(&seeds[i], i as u16 + 1, &description, &[2; 32]).unwrap().1)
        .collect();
    // For contrast: a full round relays.
    assert!(crate::Relay::new(&description).unwrap().round(&messages).is_ok());
    // A party that stopped sends nothing, and the relay names nobody.
    messages[3].clear();
    assert_eq!(relay.round(&messages).err(), Some(crate::Abort::Nobody));
    // A dealer refuses enrolments that repeat a key, and names nobody.
    let mut repeated = enrolments.clone();
    repeated[6] = repeated[2].clone();
    assert_eq!(crate::deal(&row, &repeated, &[3; 64]).err(), Some(crate::Abort::Nobody));
    assert!(crate::deal(&row, &enrolments, &[3; 64]).is_ok());
}

#[test]
fn builds_with_another_row_refuse_the_description() {
    // A description names its row's digest, so a party whose row has another number refuses it at once.
    let row = Row::find(7, 10, 0).unwrap();
    let seeds: Vec<[u8; 64]> = (0..10).map(|i| [190 + i as u8; 64]).collect();
    let enrolments: Vec<Vec<u8>> = seeds.iter().map(crate::enrol).collect();
    let mut description = crate::describe(&row, &enrolments).unwrap();
    assert!(crate::KeyGen::start(&seeds[0], 1, &description, &[0; 32]).is_ok());
    description[5] ^= 1;
    assert_eq!(crate::KeyGen::start(&seeds[0], 1, &description, &[0; 32]).err(), Some(crate::Abort::Refused));
    // The digest leaves out whether a row is proved, so two builds that differ there agree.
    let mut other = row.clone();
    other.proved = !other.proved;
    assert_eq!(other.digest(), row.digest());
}

/// What code/calc/variants/rime_wider_rime_rows.py printed for a row of group estimates: the numbers of its line, the
/// most groups that hold one party, and N_G.
fn printed(t: u16, n: u16) -> (Vec<i64>, usize, usize) {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../calc/variants/rime_wider_rime_rows.out");
    let out = std::fs::read_to_string(path).unwrap();
    let head = format!("Rime with group estimates, {t} of {n}\n");
    let block = out.split("\n\n").find_map(|b| b.strip_prefix(&head)).unwrap();
    let line = block.lines().next().unwrap().split_whitespace().filter(|w| *w != "|");
    let groups = block.lines().find(|l| l.starts_with("  groups of")).unwrap().replace(',', "");
    let after = |word: &str| groups.split(word).nth(1).unwrap().split(' ').next().unwrap().parse().unwrap();
    (line.map(|w| w.parse().unwrap()).collect(), after("at most "), after("N_G "))
}

/// The numbers of a row of group estimates that the script fits, in its order: T, N, then K, V, hid, lnMZ, nom, tilt,
/// off and nb, then the size of a group and their count.
fn fitted(row: &Row) -> Vec<i64> {
    let Test::Own { ln_mz, nom, tilt, off, nb } = row.test else { panic!("a row of another test") };
    let Estimates::Family { sizes, .. } = &row.estimates else { panic!("a family") };
    let mut out = vec![i64::from(row.t), i64::from(row.n), row.attempts as i64, row.variance as i64];
    out.extend([row.hidden as i64, ln_mz as i64, nom as i64, tilt, off, i64::from(nb)]);
    out.extend([i64::from(sizes[0].size), family::groups(row).len() as i64]);
    out
}

#[test]
fn the_group_rows_are_the_script_s() {
    for (t, n) in [(3u16, 10u16), (3, 25), (3, 64), (5, 25)] {
        let row = Row::find_form(2, t, n, 0, false).unwrap();
        let (line, most, _) = printed(t, n);
        let script = [&line[..2], &line[4..14]].concat();
        assert_eq!(fitted(&row), script, "{t} of {n}");
        // The script rounds the piece's variances times 256, and the noise's on s_1 and on 4 s_2; the row rounds all
        // four up in units of 1/256.
        let Estimates::Family { sizes, .. } = &row.estimates else { panic!("a family") };
        assert!(row.noise == sizes[0].noise && [row.piece, row.noise].concat().iter().all(|v| v.1 == 256));
        for part in 0..2 {
            assert!((0..2).contains(&(row.piece[part].0 as i64 - line[2 + part])), "{t} of {n}");
            let unit = [256, 16][part];
            assert!((row.noise[part].0 as i64 - unit * line[14 + part]).abs() <= unit / 2 + 1, "{t} of {n}");
        }
        // The family is the script's as far as this count shows; the test on Lemma 1 compares N_G.
        let groups = family::groups(&row);
        let holding = |i| groups.iter().filter(|&&g| sets::has(g, i)).count();
        assert_eq!((1..=n).map(holding).max(), Some(most), "{t} of {n}");
        // For contrast: one number moved differs.
        let mut moved = row.clone();
        if let Test::Own { ln_mz, .. } = &mut moved.test {
            *ln_mz += 1;
        }
        assert_ne!(fitted(&moved), script);
    }
}

#[test]
fn group_rows_meet_lemma_one() {
    // 1/gamma + N_G/v is at most 1 in each part, at the stored integers, with N_G counted on the crate's own family,
    // where it is the script's.
    let rho2 = [51.84, 2.175625];
    for (t, n) in [(3u16, 10u16), (3, 25), (3, 64), (5, 25)] {
        let row = Row::find_form(2, t, n, 0, false).unwrap();
        let groups = family::groups(&row);
        let mut most = 0;
        for c in sets::all(n, t - 1) {
            most = most.max(groups.iter().filter(|&&g| g & c == 0).count());
        }
        assert_eq!(most, printed(t, n).2, "{t} of {n}");
        let Estimates::Family { sizes, .. } = &row.estimates else { panic!("a family") };
        for part in 0..2 {
            let gamma = row.piece[part].0 as f64 / row.piece[part].1 as f64 / rho2[part];
            let v = sizes[0].noise[part].0 as f64 / sizes[0].noise[part].1 as f64 / rho2[part];
            let condition = 1.0 / gamma + most as f64 / v;
            assert!(condition <= 1.0, "{t} of {n}, part {part}: {condition} with N_G {most}");
        }
        // For contrast: one piece's variance a little smaller breaks it.
        let gamma = (row.piece[1].0 - 2) as f64 / row.piece[1].1 as f64 / rho2[1];
        let v = sizes[0].noise[1].0 as f64 / sizes[0].noise[1].1 as f64 / rho2[1];
        if n == 64 {
            assert!(1.0 / gamma + most as f64 / v > 1.0);
        }
    }
}

#[test]
fn a_ciphertext_copied_into_another_run_opens_nothing_of_its_own_run() {
    // Party 2, corrupt, copies into a side run party 3's encapsulation to party 1 from a target run, and signs it as
    // its own. Party 1 decapsulates the same shared key in both runs, but the pair key also hashes the run's view, the
    // pair and the shared key of party 1's own encapsulation, any one of which makes it another key; so the pads that
    // seal seeds in the side run say nothing of those of the target run, as a pad keyed by the shared key alone would.
    let row = Row::find(7, 10, 0).unwrap();
    let seeds: Vec<[u8; 64]> = (0..10).map(|i| [210 + i as u8; 64]).collect();
    let enrolments: Vec<Vec<u8>> = seeds.iter().map(crate::enrol).collect();
    let description = crate::describe(&row, &enrolments).unwrap();
    let first_round = |fresh: u8, copy: Option<&[u8]>| {
        let mut relay = crate::Relay::new(&description).unwrap();
        let (mut states, mut messages) = (Vec::new(), Vec::new());
        for i in 0..10 {
            let (k, m) = crate::KeyGen::start(&seeds[i], i as u16 + 1, &description, &[fresh; 32]).unwrap();
            states.push(k);
            messages.push(m);
        }
        if let Some(ct) = copy {
            // Party 2's encapsulation to party 1 is the first after its coin commitment.
            let mut body = messages[1][..messages[1].len() - crate::keygen::SIGNATURE].to_vec();
            body[64..64 + 1568].copy_from_slice(ct);
            messages[1] = states[1].resign(body);
        }
        let reply = relay.round(&messages).unwrap();
        let mut next = Vec::new();
        for k in states {
            match k.reply(&reply).unwrap() {
                crate::Next::Send(k, _) => next.push(*k),
                crate::Next::Done(..) => unreachable!(),
            }
        }
        (next, messages)
    };
    let (target, sent) = first_round(1, None);
    // Party 3's encapsulation to party 1 is also the first after its coin commitment.
    let copied = sent[2][64..64 + 1568].to_vec();
    let (side, _) = first_round(2, Some(&copied));
    let (target_key, side_key) = (target[0].pair_key(3), side[0].pair_key(2));
    assert_ne!(target_key, side_key);
    for place in 0..8 {
        assert_ne!(crate::hash::seal(&target_key, place).0, crate::hash::seal(&side_key, place).0);
    }
    // For contrast: the same run gives the same key at both ends of a pair.
    assert_eq!(target[0].pair_key(3), target[2].pair_key(1));
}

#[test]
fn a_row_says_what_covers_it() {
    assert_eq!(Row::find(9, 13, 0).unwrap().cover(), crate::Cover::Theorem);
    assert_eq!(Row::find_form(2, 3, 64, 0, false).unwrap().cover(), crate::Cover::Groups);
    assert_eq!(
        Row::groups(5, 7, [20 * 256, 2 * 256], &[(1, 0, [200 * 256, 20 * 256])]).unwrap().cover(),
        crate::Cover::Outside
    );
}

#[test]
fn a_big_spec_past_its_budget_or_dealt_twice_is_refused_or_differs() {
    let spec = big_spec(65);
    let s: Parties = (1 << 9) - 1;
    let asked: Vec<(u16, Parties)> = vec![(1, s), (2, s)];
    assert!(spec.budget() <= 1.0 && crate::big::deal(&spec, &[4; 64], &asked).is_ok());
    // Past the budget: noise a third as wide fills it past 1, and deal refuses.
    let mut tight = spec.clone();
    tight.noise = tight.noise.iter().map(|&(a, b)| (a, 3 * b)).collect();
    assert!(tight.budget() > 1.0 && crate::big::deal(&tight, &[4; 64], &asked).is_err());
    // A recentring variance above the sampler's range, within the budget, is refused.
    let mut full = spec.clone();
    full.recentre = Some((1_000_000_000, 1));
    assert!(full.budget() <= 1.0 && crate::big::deal(&full, &[4; 64], &asked).is_err());
    // One seed under other numbers gives another key, since every stream hashes the spec.
    let mut other = spec.clone();
    other.noise[0].0 += 1;
    let (a, b) = (
        crate::big::deal(&spec, &[4; 64], &asked).unwrap(),
        crate::big::deal(&other, &[4; 64], &asked).unwrap(),
    );
    assert_ne!(a.t1, b.t1);
    // A share of the work made under another seed, other numbers or another list is refused.
    let good = crate::big::partial(&spec, &[4; 64], &asked, 0, 1).unwrap();
    assert!(crate::big::finish(&spec, &[4; 64], &asked, vec![good]).is_ok());
    // A share that repeats while none is missing, and one that is missing while none repeats.
    let half = |from| crate::big::partial(&spec, &[4; 64], &asked, from, 2).unwrap();
    assert!(crate::big::finish(&spec, &[4; 64], &asked, vec![half(0), half(1), half(0)]).is_err());
    assert!(crate::big::finish(&spec, &[4; 64], &asked, vec![half(1)]).is_err());
    let seed = crate::big::partial(&spec, &[5; 64], &asked, 0, 1).unwrap();
    let numbers = crate::big::partial(&other, &[4; 64], &asked, 0, 1).unwrap();
    let list = crate::big::partial(&spec, &[4; 64], &[(2, s), (1, s)], 0, 1).unwrap();
    for wrong in [seed, numbers, list] {
        assert!(crate::big::finish(&spec, &[4; 64], &asked, vec![wrong]).is_err());
    }
    // Sizes and variances out of range are refused, not a panic, each within the budget, with the noise list of its m
    // and signer sets of its T.
    let mut big_n = spec.clone();
    (big_n.n, big_n.t) = (64, 60);
    let sixty: Parties = (1 << 60) - 1;
    assert!(big_n.budget() <= 1.0 && crate::big::deal(&big_n, &[4; 64], &[(1, sixty)]).is_err());
    let mut t_over = spec.clone();
    t_over.t = 20;
    assert!(crate::big::deal(&t_over, &[4; 64], &asked).is_err());
    let mut too_wide = spec.clone();
    too_wide.noise[3] = (1_000_000_000, 1);
    assert!(too_wide.budget() <= 1.0 && crate::big::deal(&too_wide, &[4; 64], &asked).is_err());
    let mut too_narrow = spec.clone();
    too_narrow.rho2[1] = (1, 100);
    assert!(too_narrow.budget() <= 1.0 && crate::big::deal(&too_narrow, &[4; 64], &asked).is_err());
}

#[test]
fn a_recentred_big_rest_subtracts_its_estimates_and_u0_alone() {
    let spec = crate::big::Spec {
        set: 65,
        t: 5,
        n: 7,
        rho2: [(5184, 100), (2_175_625, 1_000_000)],
        alpha: (40, 10),
        noise: vec![(1400, 100), (800, 100)],
        recentre: Some((10_000, 100)),
    };
    assert!(spec.budget() <= 1.0);
    let s: Parties = 0b0110111;
    let dealt = crate::big::deal(&spec, &[8; 64], &[(2, s)]).unwrap();
    let (piece, noise) = crate::big::shapes(&spec);
    let streams = crate::big::stream_key(&spec, &[8; 64]);
    let (w, _) = crate::big::weights(7, 5, 5, 4.0, &[14.0, 8.0], Some(100.0));
    let r = &dealt.rests[0];
    let (i, share, rest, d) = (r.0, &r.2, &r.3, r.4);
    let mut acc = vec![0i128; share::SIZE];
    let fixed = |s: i64, a: i64| {
        let b = w.iter().find(|x| x.0 == s && x.1 == a).map(|x| x.2).unwrap_or(0.0);
        (b * (1u64 << 30) as f64).round() as i128
    };
    for size in 1..3u16 {
        for g in sets::all(7, size).into_iter().filter(|&g| sets::has(g, i)) {
            let beta = fixed(i64::from(size), sets::size(g & s) as i64 - 1);
            let mut h = big_draw(&noise[usize::from(size) - 1], &streams, b"noise", g);
            for u in sets::all(7, 3).into_iter().filter(|&u| u & g == g) {
                let p = big_draw(&piece, &streams, b"piece", u);
                for c in 0..share::SIZE {
                    h[c / 256][c % 256] += p[c / 256][c % 256];
                }
            }
            for c in 0..share::SIZE {
                acc[c] += beta * i128::from(h[c / 256][c % 256]);
            }
        }
    }
    let beta0 = fixed(0, 0);
    for c in 0..share::SIZE {
        let mean =
            (i128::from(d) * (acc[c] + beta0 * i128::from(dealt.u0[c / 256][c % 256])) + (1 << 29)) >> 30;
        assert_eq!(rest[c / 256][c % 256], share[c / 256][c % 256] - mean as i64);
    }
}

#[test]
fn a_party_loaded_for_one_set_has_the_share_and_rest_of_the_whole_party() {
    // At 9 of 13, a party that streams its pieces for one signer set gives that set's share and rest exactly as the
    // party that keeps all its pieces, and refuses any other set.
    let row = Row::find(9, 13, 0).unwrap();
    let seeds: Vec<[u8; 64]> = (0..13).map(|i| [230 + i as u8; 64]).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(crate::enrol).collect();
    let (record, parcels) = crate::deal(&row, &keys, &[6; 64]).unwrap();
    let s: Parties = 0b1_1011_0110_1011;
    assert_eq!(sets::size(s), 9);
    let whole = Signer::load(&row, &seeds[0], 1, &record, &keys, &parcels[0]).unwrap();
    let one = crate::parts::load_checking(&row, &seeds[0], 1, &record, &keys, &parcels[0], &[s]).unwrap();
    assert!(one.pieces.0.is_empty());
    let (a, b) = (whole.share(s), one.share(s));
    assert_eq!(a.0.0, b.0.0);
    assert_eq!(a.1.0, b.1.0);
    assert!(one.checked_in(&[s]) && !one.checked_in(&[s, 0b1_1111_1111]));
}

#[test]
fn a_state_serves_only_its_own_key_and_party() {
    // Two dealt keys of one row: a Committed state of party 1 under key A is refused by party 1 of key B and by party 2
    // of key A; for contrast, party 1 of key A takes it.
    let row = Row::find(7, 10, 0).unwrap();
    let seeds: Vec<[u8; 64]> = (0..10).map(|i| [240 + i as u8; 64]).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(crate::enrol).collect();
    let load = |deal_seed: u8, i: usize| {
        let (record, parcels) = crate::deal(&row, &keys, &[deal_seed; 64]).unwrap();
        Signer::load(&row, &seeds[i], i as u16 + 1, &record, &keys, &parcels[i]).unwrap()
    };
    let (a1, a2, b1) = (load(1, 0), load(1, 1), load(2, 0));
    let request = |g: &crate::Group| {
        // A request of the signer set of parties 1 to 7 with zero digests and sum: enough to reach the owner's test.
        let mut r = (0b111_1111u64).to_le_bytes().to_vec();
        r.extend(vec![0u8; 64 * 7 + g.row.attempts * g.row.padded_len()]);
        r
    };
    for other in [&b1, &a2] {
        let (c, _) = a1.commit(&[9; 48]).unwrap();
        assert_eq!(other.reveal(c, &request(other.group()), b"", b"m").err(), Some(crate::Abort::Refused));
    }
    let (c, _) = a1.commit(&[9; 48]).unwrap();
    assert_ne!(a1.reveal(c, &request(a1.group()), b"", b"m").err(), Some(crate::Abort::Refused));
}

#[test]
fn rows_specs_rests_keys_and_lists_out_of_range_are_refused() {
    // Row::groups: N > T, the sampler's range and at most nine holders in a signer set; each with a control.
    let ok = |t, n, piece: [u64; 2], noise: [u64; 2]| Row::groups(t, n, piece, &[(1, 0, noise)]).is_some();
    assert!(ok(5, 7, [20 * 256, 2 * 256], [200 * 256, 20 * 256]));
    assert!(!ok(7, 7, [20 * 256, 2 * 256], [200 * 256, 20 * 256]));
    assert!(!ok(5, 7, [63, 2 * 256], [200 * 256, 20 * 256]));
    assert!(!ok(5, 7, [20 * 256, 2 * 256], [200 * 256, 256 * 496 * (1 << 20) + 1]));
    assert!(!ok(10, 19, [20 * 256, 2 * 256], [200 * 256, 20 * 256]));
    // big: the second part's ten levels.
    let mut spec = big_spec(65);
    spec.rho2 = [(5, 100), (1, 1)];
    spec.noise[3] = (496 * (1 << 20), 1);
    assert!(crate::big::deal(&spec, &[1; 64], &[(1, (1 << 9) - 1)]).is_ok());
    spec.noise[3] = (496 * (1 << 20) + 1, 1);
    assert!(crate::big::deal(&spec, &[1; 64], &[(1, (1 << 9) - 1)]).is_err());
    // Rime's key check's range: a second-part coefficient of 2^29 - 1 lies inside, 2^29 and 2^30 - 1 do not.
    let mut r = vec![[0i64; 256]; L + K];
    r[L][0] = (1 << 29) - 1;
    assert!(crate::own::in_range(&r));
    for v in [1 << 29, (1 << 30) - 1, -(1 << 29)] {
        r[L][0] = v;
        assert!(!crate::own::in_range(&r));
    }
    // A session of another group is refused at its next step.
    let row = Row::find(7, 10, 0).unwrap();
    let seeds: Vec<[u8; 64]> = (0..10).map(|i| [250 - i as u8; 64]).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(crate::enrol).collect();
    let (record, _) = crate::deal(&row, &keys, &[1; 64]).unwrap();
    let (other, _) = crate::deal(&row, &keys, &[2; 64]).unwrap();
    let (g, h) = (crate::Group::read(&record).unwrap(), crate::Group::read(&other).unwrap());
    let commits = vec![vec![0u8; 64 + row.attempts * row.padded_len()]; 7];
    let mut s = crate::coordinator::Session::committed(&g, 0b111_1111, &commits).unwrap();
    assert_eq!(s.reveal(&h, b"", b"m").err(), Some(crate::Abort::Refused));
    assert!(s.reveal(&g, b"", b"m").is_ok());
    // load_checking refuses an empty list of sets.
    let (record, parcels) = crate::deal(&row, &keys, &[3; 64]).unwrap();
    assert!(crate::parts::load_checking(&row, &seeds[0], 1, &record, &keys, &parcels[0], &[]).is_err());
    assert!(
        crate::parts::load_checking(&row, &seeds[0], 1, &record, &keys, &parcels[0], &[0b111_1111]).is_ok()
    );
}

#[test]
fn a_short_list_of_noises_reads_as_groups_with_no_estimate() {
    let (short, vs) = crate::big::weights(13, 9, 9, 6.0, &[40.0, 50.0], None);
    let (wide, vw) = crate::big::weights(13, 9, 9, 6.0, &[40.0, 50.0, 1e300, 1e300], None);
    assert!(vs.is_finite() && (vs - vw).abs() < 1e-9);
    for (a, b) in short.iter().zip(&wide) {
        assert!(a.2.is_finite() && (a.2 - b.2).abs() < 1e-9);
    }
}

#[test]
fn no_signature_counts_under_a_blank_identity_key() {
    for key in [[0; 2592], [255; 2592]] {
        let sig = harness::stock::blank_signature(&key, b"", b"message");
        harness::stock::assert_verifies(&key, b"", b"message", &sig);
        assert!(!crate::ext::verify(&key, b"", b"message", &sig));
    }
}

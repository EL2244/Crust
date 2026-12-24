//! Copies of uploaders in key generation, on the lattice engine at 2 of 3 with no trial block. The duty that is
//! dropped: a session is never copied or restored (the README of graupel-keygen). Party 3 does not upload and runs
//! once. A copy is a second process on the same keys and the same 64 bytes at the start, fed the recorded replies.
#[path = "../../../graupel/keygen/tests/common/mod.rs"]
mod common;

use attacks_graupel::{forges, report};
use common::{committee, identity, run_part};
use graupel::fips::{LEN_K, Q};
use graupel::wire;
use graupel_keygen::claims::{BARE_AT, COIN};
use graupel_keygen::draws::places::{BARE, S, SIGNING};
use graupel_keygen::engine::Lattice;
use graupel_keygen::rounds::{MASK, POINT_BYTES, UPLOAD};
use graupel_keygen::upload::{seeds, t_part};
use graupel_keygen::{Abort, Coordinator, Party, Step, reference_string};
use harness::Meter;
use harness::seed::Seeds;
use mldsa::Poly;
use mldsa::ring::{intt, mul, ntt, reduce_signed, sub};
use moulin_core::field::P;
use resets::algebra::minus;
use std::array::from_fn;
use std::sync::mpsc::channel;

const SEEDS: Seeds = Seeds::Fixed("vectors");
/// The place of the first coin in the reply to round 23.
const OMEGA: usize = BARE_AT + BARE;

/// Value i of a list of values mod P, which take 44 bits each.
fn value(bytes: &[u8], i: usize) -> u64 {
    let word = u64::from_le_bytes(from_fn(|k| bytes.get(11 * i / 2 + k).copied().unwrap_or(0)));
    word >> (4 * (i % 2)) & ((1 << 44) - 1)
}

/// The part of t in an uploader's message of round 24, which ends with one dealt point.
fn part_of_t(message: &[u8]) -> [Poly; 6] {
    let end = message.len() - POINT_BYTES;
    let t = wire::read(&message[end - wire::length(LEN_K, Q)..end], LEN_K, Q).unwrap();
    from_fn(|r| from_fn(|k| t[256 * r + k] as u32))
}

/// The columns of A under the first coin of this reply.
fn columns(reply: &[u8]) -> [[Poly; 6]; 5] {
    let rho = seeds(&from_fn::<_, COIN, _>(|k| value(reply, OMEGA + k)), P).0;
    from_fn(|c| {
        let column = t_part(&rho, &Vec::from_iter((0..SIGNING).map(|i| i64::from(i == 256 * c))));
        from_fn(|r| from_fn(|k| column[256 * r + k]))
    })
}

fn inverse(x: u32) -> u32 {
    (0..23).rev().fold(1, |r, bit| if (Q - 2) >> bit & 1 == 1 { mul(mul(r, r), x) } else { mul(r, r) })
}

/// The x with M x = y in R_q, from the first five rows that serve at each root.
fn solve(mut m: [[Poly; 6]; 5], mut y: [Poly; 6]) -> Option<[Poly; 5]> {
    m.as_flattened_mut().iter_mut().chain(&mut y).for_each(ntt);
    let mut x = [[0; 256]; 5];
    for k in 0..256 {
        let mut rows: [[u32; 6]; 6] = from_fn(|r| from_fn(|c| if c < 5 { m[c][r][k] } else { y[r][k] }));
        for c in 0..5 {
            let pivot = (c..6).find(|&r| rows[r][c] != 0)?;
            rows.swap(c, pivot);
            let lead = rows[c].map(|v| mul(v, inverse(rows[c][c])));
            let less = |row: [u32; 6]| from_fn(|j| sub(row[j], mul(row[c], lead[j])));
            rows = rows.map(less);
            rows[c] = lead;
        }
        (0..5).for_each(|c| x[c][k] = rows[c][5]);
    }
    x.iter_mut().for_each(intt);
    Some(x)
}

/// The message of round 24 from a second process of the party at this place, on these replies.
fn second(place: usize, fresh: u64, replies: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
    let committee = committee(SEEDS, 2, 3);
    let (crs, task) = (reference_string(&committee), Coordinator::<Lattice>::start(&committee)?.1);
    let fresh = SEEDS.get("keygen fresh", place, fresh);
    let (party, mut message) =
        Party::<Lattice>::start(&crs, &identity(SEEDS, place), &committee, &[], &task, &fresh)?;
    let mut party = party.with_trial(None);
    for reply in replies {
        if let Step::Send(sent) = party.round(&crs, reply)? {
            message = sent;
        }
    }
    Ok(message)
}

#[test]
fn copies_of_uploaders_under_a_false_coin() {
    let (mut meter, (note, noted)) = (Meter::new(3).with_threaded_parties(), channel());
    meter.tamper(move |hop, bytes| {
        if hop.from_party && hop.step == UPLOAD && hop.party < 2 {
            note.send((hop.party, bytes[bytes.len() - POINT_BYTES - wire::length(LEN_K, Q)..].to_vec()))
                .unwrap();
        } else if !hop.from_party && (1..=UPLOAD).contains(&hop.step) && hop.party < 2 {
            note.send((hop.party, bytes.clone())).unwrap();
        }
        Some(bytes)
    });
    let key = run_part::<Lattice>(&mut meter, 0..usize::MAX, (2, 3), SEEDS, None, &mut |_, _, _| ());
    let key = key.unwrap().unwrap();
    report("the first run stores and marks", key.shares.iter().all(|s| s.marked()), "true");
    let mut seen = [Vec::new(), Vec::new()];
    noted.try_iter().for_each(|(place, bytes)| seen[place].push(bytes));
    let parts = [0, 1].map(|place| part_of_t(&seen[place].pop().unwrap()));

    let again = part_of_t(&second(1, 0, &seen[1]).unwrap());
    report("a copy on the true replies sends another part of t", again != parts[1], "false");
    report(
        "a process on other bytes at the start takes the recorded replies",
        second(1, 1, &seen[1]).is_ok(),
        "false",
    );

    let true_reply = seen[1][MASK].clone();
    seen.iter_mut().for_each(|replies| replies[MASK][11 * OMEGA / 2 + 1] ^= 1);
    let (a, b) = (columns(&true_reply), columns(&seen[1][MASK]));
    let masks = [0, 1].map(|place| {
        let other = part_of_t(&second(place, 0, &seen[place]).unwrap());
        let gap = from_fn(|c| from_fn(|r| minus(&a[c][r], &b[c][r])));
        solve(gap, from_fn(|r| minus(&parts[place][r], &other[r]))).unwrap()
    });
    let opened = |i: usize| {
        let o = value(&true_reply, S.start + i);
        o as i64 - if o > P / 2 { P as i64 } else { 0 }
    };
    let guess = |known: &[usize]| -> [Poly; 5] {
        let sum = |j: usize, k: usize| known.iter().map(|&place| i64::from(masks[place][j][k])).sum::<i64>();
        from_fn(|j| from_fn(|k| reduce_signed((opened(256 * j + k) + sum(j, k)) % Q as i64)))
    };
    let pk = &key.group.public_key;
    report("uploader 2 copied, uploader 1 good: forgery", forges(pk, &guess(&[1])), "false");
    report("uploader 2 copied, uploader 1 corrupt or copied: forgery", forges(pk, &guess(&[0, 1])), "true");
}

//! Known answers of the session layer, which vectors/sessions.txt holds under the names of the specification.
//! vectors/README.md says which tapes give what. A value of up to 128 bytes is given in hex, and a longer one by its
//! length and SHA3-256. tests/vectors.rs compares the lines with the file.
use core::fmt::Write;

use moulin_core::gauss::sample;
use moulin_core::params::KeyDist;
use moulin_mpc::commitment;
use moulin_mpc::pads::*;
use sha3::{Digest, Sha3_256};

use crate::batch::lifting::{attempt, hide_commitment, loaded};
use crate::binding::*;
use crate::channel::{Channel, Landed, Round};
use crate::check::MacCheck;
use crate::coins::Coins;
use crate::deal::{self, Encapsulated};
use crate::field::{F3, Fp, Fq, Scalar};
use crate::hash::{Stream, Uniform};
use crate::labels::Echo;
use crate::online::{AttemptRows, PACKED};
use crate::parties::Side;
use crate::placement::{COVER_ROWS, DIGIT_ROWS, KEY_WITH_MACS, Placement, TEST_ROW_MASKS};
use crate::share::key_hash;
use crate::testing::{channels, committee, key, rows, share_of, tape};
use crate::toss::{Coin, Tosses};
use crate::wire::{Field, Route, Vector, write_values};
use crate::{Kind, Mark, Prepared, Secret, Step, Task, convert, formatted, rounds};

mod programs;

pub use programs::program_vectors;

/// Lower-case hexadecimal digits of bytes.
fn hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(2 * bytes.len());
    for byte in bytes {
        write!(out, "{byte:02x}").unwrap();
    }
    out
}

#[derive(Default)]
struct Lines(String);

impl Lines {
    fn put(&mut self, name: &str, bytes: &[u8]) {
        match bytes.len() {
            0..=128 => writeln!(self.0, "{name}: {}", hex(bytes)),
            len => writeln!(self.0, "{name}: {len} {}", hex(&Sha3_256::digest(bytes))),
        }
        .unwrap();
    }

    /// A share of zero on five values.
    fn zero<F: Scalar>(&mut self, name: &str, channel: &Channel, pad: fn(&Channel, &mut [F])) {
        let mut values = [F::ZERO; 5];
        pad(channel, &mut values);
        self.put(&format!("zs {name}"), &write_values(&values));
    }
}

/// Committees of 2 of 3 with order numbers 1 and 2, the share of party 2 of the first, and tasks on signers 1 and 3.
fn formats(out: &mut Lines) {
    let (old, new) = (committee(2, 3, 1).1, committee(2, 3, 2).1);
    let share = share_of(&old, 2);
    out.put("committee", old.bytes());
    out.put("committee hash", &old.hash());
    out.put("key hash", &key_hash(&key()));
    out.put("public part", &share.group_key().write());
    out.put("stored share", &share.write());
    out.put("key file", &share.group_key().key_file(1));
    out.put("stored mark", &Mark::of(&share).write(&committee(2, 3, 1).0[1]));
    let task = |kind, attempts, resharing| Task {
        design: crate::NAME,
        kind,
        attempts,
        committee: old.hash(),
        signers: vec![1, 3],
        name: Some([2; 64]),
        resharing,
    };
    out.put("task batch of 8", &task(Kind::Batch, 8, None).write());
    let reshare = task(Kind::Reshare, 0, Some([new.hash(), key_hash(&key())]));
    out.put("task resharing", &reshare.write());
    out.put("task hash resharing", &reshare.hash());
    out.put("nonce resharing", &Coins::new(&[4; 64], &[5; 64]).nonce(&reshare));
}

/// The coins on hk of 64 bytes 4 and st of 64 bytes 5, under the sid of these channels.
fn coins(channel: &Channel) -> Coins {
    let mut coins = Coins::new(&[4; 64], &[5; 64]);
    coins.derive(&channel.sid);
    coins
}

/// Party 2 of three in a key generation, right after round 0.
fn tools(out: &mut Lines) {
    let mut party = channels(3).swap_remove(1);
    let coins = coins(&party);
    out.put("sid", &party.sid);
    out.put("dg after round 0", &party.digest);
    out.put("draw early kem 3", &coins.early(b"kem", 3).unwrap().bytes::<32>());
    out.put("draw check on value abc", &coins.check(&party.digest, b"abc").unwrap().bytes::<64>());
    let words = |x: Vec<i128>| Vec::from_iter(x.iter().flat_map(|x| x.to_le_bytes()));
    out.put("wide integers, 16 bytes each", &words(deal::wide_integers(&coins).unwrap().to_vec()));
    let dither = sample(coins.dither(3, &party.digest).unwrap(), params(0, 3).unwrap().dithers[1], 1_536);
    out.put("dither of attempt 1 part 1, 16 bytes each", &words(dither.iter().map(|&x| x as i128).collect()));
    let echo =
        Round::new(vec![Field::new(Route::Echo(Echo::Weights), &[Vector::bytes(3)])], vec![b"abc".to_vec()]);
    out.put("Echo weights on abc", &party.message(&echo));
    out.put("Encrypt 2 to 3, first bytes", &party.key_stream(2, true).bytes::<32>());
    out.put("stored key with 1", &stored_key(&party, 0)[..]);
    let (sent, rnd) = commitment::commit(&party, Echo::SeedOpen, b"abc", &mut tape("rnd"));
    out.put("commitment seed-open to abc on tape rnd", &[&sent[..], &rnd].concat());
    out.put("commitments to tosses 1 to 4", &Tosses::new(1, 4).draw(&party, &coins).unwrap());
    out.put(
        "toss 4 on total 64 bytes 6, stream 1 0",
        &Coin::on(party.sid, 4, [6; 64]).stream(1, 0).bytes::<32>(),
    );
    out.zero::<Fp>("prep round 0", &party, pad_openings);
    out.zero::<Fp>("load without lw", &party, pad_conversion);
    out.zero::<Fp>("load", &party, pad_loading);
    out.zero::<Fq>("share", &party, pad_key_share);
    out.zero::<Fp>("nonce", &party, pad_nonces);
    out.zero::<Fp>("reveal", &party, pad_reveal);
    out.zero::<Fp>("check", &party, pad_check);
    out.zero::<Fp>("online round 2", &party, |channel, values| pad_online(channel, 2, values));
    // Two rows of three bare masks on the tape "mac", opened as elements, with returned values from the tape "y".
    let set = rows::on(&mut tape("mac"), 2, 3, Fp::ZERO, vec![Fp::ZERO; 6]).elements(&[F3::ZERO; 2]);
    out.put("Reveal step 1 before the pad", &write_values(&set.shares()));
    let sets = vec![(set, tape("y").uniform(6).to_vec())];
    let round = MacCheck::commit(&party, &coins, [Echo::KeyCommit, Echo::KeyOpen], sets).unwrap().1;
    out.put("Reveal step 2, key-commit", &party.message(&round));
    let weights = convert::weights(&party.sid, &tape("sd").uniform(12));
    bind_weights(&mut party, &weights);
    out.put("dg after weights on tape sd", &party.digest);
    bind_picks(&mut party, &[Vec::new(), b"abc".to_vec()]);
    out.put("dg after picks none and abc", &party.digest);
}

/// Pair keys and Deal among the three parties of the first committee, all on the coins above.
fn dealing(out: &mut Lines) {
    let ((identities, committee), mut parties) = (committee(2, 3, 1), channels(3));
    let sent = |party| Encapsulated::new(party, &committee, &committee, &coins(party)).unwrap();
    let mut sent = Vec::from_iter(parties.iter().map(sent));
    let got = [&sent[0].ciphertexts[..1_568], &sent[2].ciphertexts[1_568..]].concat();
    out.put("ciphertexts of 2", &sent[1].ciphertexts);
    sent[1].set_keys(&mut parties[1], &identities[1].kem, &committee.hash(), &got).unwrap();
    out.put("pair keys of 2 with 1 and 3", &[parties[1].key(0), parties[1].key(2)].concat());
    let (coins, masks) = (coins(&parties[1]), tape("masks").uniform::<Fp>(rounds::DEALT_P));
    let wide = deal::wide_integers(&coins).unwrap();
    let (dealt, own) = deal::deal(&parties[1], &coins, Side::Signers, &committee, &masks, &wide).unwrap();
    out.put("Deal step 2 on tape masks", &dealt);
    out.put("Deal step 4 on own points", &own.test_values(&Coin::on(parties[1].sid, 4, [6; 64])).unwrap());
}

/// Messages on which attempt 0 picks the last of its 16 offsets, and none, found by search.
const LAST_PICK: &[u8] = b"3214492";
const NO_PICK: &[u8] = b"113734970";

/// The tape of this name for attempt 0 or 1.
fn tape_of(a: usize, name: &str) -> Stream {
    tape(&format!("{}{name}", ["", "second "][a]))
}

/// The rows of attempt a at party i. No output reads the coordinator's shares, at i = 0.
fn attempt_rows(a: usize, i: usize) -> AttemptRows {
    let (mut ties, one) = (tape_of(a, "ties"), if i == 1 { Fp::ONE } else { Fp::ZERO });
    let mut own = tape_of(a, &format!("attempt {i}"));
    let digits = rows::on(&mut own, DIGIT_ROWS, 3, one, vec![Fp::ZERO; PACKED]);
    let test = rows::on(&mut own, 1, TEST_ROW_MASKS, one, ties.uniform(TEST_ROW_MASKS).to_vec());
    let cells = rows::on(&mut own, 1, 120, one, ties.uniform(120).to_vec());
    let cover_ties = [&[Fp::ZERO; 3][..], &ties.uniform(COVER_ROWS - 3)].concat();
    AttemptRows { digits, test, cells, cover: rows::on(&mut own, COVER_ROWS, 1, one, cover_ties) }
}

/// Lift of attempt a at party i: the share of y, and what the party sends before the pad.
fn lift(party: &Channel, a: usize, i: usize) -> (Secret<Vec<Fq>>, Secret<Vec<Fp>>) {
    let (params, zero) = (params(0, 2).unwrap(), tape_of(a, &format!("zero {i}")).uniform(2_816));
    let dither = |part: usize, count| {
        let streams = coins(party).dither((2 * a + part) as u16, &party.digest).unwrap();
        sample(streams, params.dithers[part], count)
    };
    hide_commitment(&params, key().matrix(), &attempt_rows(a, i), &zero, &dither(0, 1_280), &dither(1, 1_536))
}

/// A batch of two attempts at party i, or at the coordinator for i = 0.
fn prepared(channel: Channel, i: usize) -> Prepared {
    let (params, mut key_share) = (params(0, 2).unwrap(), Secret::new(Vec::new()));
    let each = |a| {
        let y = if i == 0 { Secret::new(Vec::new()) } else { lift(&channel, a, i).0 };
        Some(Box::new(attempt(&params, attempt_rows(a, i), y, &tape_of(a, "dw").uniform(PACKED))))
    };
    let (attempts, loaded) =
        (vec![each(0), each(1)], loaded(&key(), &params, &tape("D").uniform(KEY_WITH_MACS)));
    if i > 0 {
        key_share = tape(&format!("s1 {i}")).uniform(1_280);
    }
    Prepared { channel, loaded, key_share, key_file: Vec::new(), attempts }
}

/// One request between parties 1 and 2, on the digest after round 0. The rows are arbitrary, so no signature follows.
fn online(out: &mut Lines, name: &str, attempts: &[u8], message: &[u8]) {
    let mut signers = Vec::from_iter(channels(2).into_iter().zip(1..).map(|(party, i)| prepared(party, i)));
    let task = Task {
        design: crate::NAME,
        kind: Kind::KeyGen,
        attempts: 0,
        committee: [1; 64],
        signers: vec![1, 2],
        name: None,
        resharing: None,
    };
    let (mut channel, mut nonces) = (Channel::coordinator(task, 0, None), vec![0; 128]);
    tape("nonces").fill(&mut nonces);
    channel.absorb(&Landed::whole(rounds::nonces(Side::Signers), channel.parties.clone(), nonces));
    let (mut batch, message) = (prepared(channel, 0), formatted(b"", message).unwrap());
    let (mut coordinator, request) = batch.request(attempts, &message).unwrap();
    out.put(&format!("{name}request"), &request);
    let file = batch.key_file().to_vec();
    let (mut parties, mut messages): (Vec<_>, Vec<_>) =
        signers.iter_mut().map(|signer| signer.sign(&file, &request, &message).unwrap()).unzip();
    for round in 1.. {
        for (i, message) in messages.iter().enumerate() {
            out.put(&format!("{name}online round {round}, message of {}", i + 1), message);
            coordinator.take(i, message).unwrap();
        }
        let turn = coordinator.close(&batch).unwrap();
        for &i in &turn.readers {
            match parties[i].round(&signers[i], turn.replies.common(i)).unwrap() {
                Step::Send(next) | Step::Last(next) => messages[i] = next,
                _ => assert!(turn.done.is_some(), "a party ends with the coordinator"),
            }
        }
        if turn.done.is_some() {
            return;
        }
    }
}

/// Deal at T = 3 under the pair keys of the tapes, and the constants and dithers of each parameter set.
fn wider(out: &mut Lines) {
    let party = channels(3).swap_remove(1);
    let (coins, masks) = (coins(&party), tape("masks").uniform::<Fp>(rounds::DEALT_P));
    let wide = deal::wide_integers(&coins).unwrap();
    let dealt = deal::deal(&party, &coins, Side::Signers, &committee(3, 3, 1).1, &masks, &wide).unwrap().0;
    out.put("Deal step 2 at T = 3", &dealt);
    for (set, signers) in [(0, 40), (0, 41), (1, 32), (2, 128), (3, 70), (3, 71)] {
        let (p, name) = (params(set, signers).unwrap(), format!("key set {set} at {signers} signers"));
        let ([g, h], [lift, other], [cap, sum], [low, high]) = (p.scales, p.lifts, p.caps, p.window);
        writeln!(out.0, "{name}: {g} {h} {lift} {other} {cap} {sum} {low} {high}").unwrap();
        for (part, count) in [(0, 1_280), (1, 1_536)] {
            let dither = sample(coins.dither(part as u16, &party.digest).unwrap(), p.dithers[part], count);
            let words = Vec::from_iter(dither.iter().flat_map(|&x| (x as i128).to_le_bytes()));
            out.put(&format!("{name}, dither {part}"), &words);
        }
    }
}

/// The lines of vectors/sessions.txt.
pub fn session_vectors() -> String {
    let mut out = Lines::default();
    formats(&mut out);
    tools(&mut out);
    dealing(&mut out);
    for (party, i) in channels(2).iter().zip(1..) {
        out.put(&format!("Lift less mw at {i}"), &write_values(&lift(party, 0, i).1));
    }
    online(&mut out, "", &[0], b"abc");
    wider(&mut out);
    online(&mut out, "two attempts, ", &[0, 1], b"abc");
    online(&mut out, "last pick, ", &[0], LAST_PICK);
    online(&mut out, "no pick, ", &[0], NO_PICK);
    online(&mut out, "one pick of two, ", &[0, 1], NO_PICK);
    out.0
}

/// The lines of vectors/layouts.txt.
pub fn layout_vectors() -> String {
    let keys = [("key", Placement::keygen(KeyDist::Fips204)), ("wide key", Placement::keygen(KeyDist::Wide))];
    let batches = (1..9).map(|k| (format!("batch {}", 4 * k), Placement::batch(4 * k)));
    let others =
        keys.into_iter().chain([("reshare", Placement::reshare())]).map(|(name, p)| (name.into(), p));
    let layouts = others.chain(batches).map(|(name, placement)| (name, placement.layout().clone()));
    crate::engine::vectors::layout_vectors(&Vec::from_iter(layouts))
}

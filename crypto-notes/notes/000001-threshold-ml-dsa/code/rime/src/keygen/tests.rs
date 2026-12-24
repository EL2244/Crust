//! A cheating party 1, which goes on under the views of the others, against honest parties and a coordinator that
//! tests nothing. Each case gives the outcome of every party, and the run with no change is its twin.
use super::*;
use crate::describe::{describe, identity_key};
use crate::group::check;
use crate::params::Suite;
use crate::share::{load, open_box};

const OK: Result<(), Abort> = Ok(());
const ONE: Result<(), Abort> = Err(Abort::Party(1));
const NOBODY: Result<(), Abort> = Err(Abort::Nobody);

impl KeyGen {
    /// The secrets that a run holds or forms from them, in strings of 32 bytes, for the test of the stack.
    pub(crate) fn secrets(&self) -> Vec<Vec<u8>> {
        let mut all = [&self.seed.0[..], &self.root.0[..], &self.role.0[..], &self.dz.0[..]].concat();
        all.extend([&self.own_root().0[..], &self.dealt_seeds(&self.dealt()).0[..]].concat());
        let (own, session) = share::root_keys(self.row(), &self.own_root().0[..]);
        all.extend([&own.0[..], &session.0[..], &self.lower.0[..], &self.upper.0[..]].concat());
        all.extend([&self.lower_links.0[..], &self.upper_links.0[..]].concat());
        self.deals.iter().for_each(|d| all.extend(d.0.iter()));
        // Once all deals are in: windows of eight coefficients of the held pieces, less those with many zeros.
        let (row, known) = (self.row(), self.run.round == 4);
        for c in sets::held(row.t, row.n, self.i).into_iter().filter(|_| known) {
            let e = piece(row, &piece_shape(row), &self.held_seed(c).0[..], &self.run.sid, c).unwrap();
            let windows = e.0.one.iter().chain(&e.0.two).flat_map(|p| p.chunks(8));
            let dense = windows.filter(|w| w.iter().filter(|&&v| v != 0).count() > 5);
            all.extend(dense.flatten().flat_map(|v| v.to_le_bytes()));
        }
        all.chunks(32).map(<[u8]>::to_vec).collect()
    }
}

fn seed(i: usize) -> Key {
    [i as u8 + 1; 32]
}
fn description(suite: Suite, t: u8, n: usize) -> Vec<u8> {
    let keys: Vec<_> = (0..n).map(|i| identity_key(&seed(i)).unwrap()).collect();
    describe(suite, false, t, b"cheat", &keys)
}
/// The replies of a coordinator that tests nothing, to messages of the round that run has open.
fn relayed(run: &Transcript, messages: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let (row, n) = (&run.d.row, run.d.row.n);
    let parts: Vec<_> = (1..=n)
        .map(|j| {
            let mut lens = vec![run.listed_len(j)];
            lens.extend((j + 1..=n).filter(|_| run.round == 3).map(|l| private_len(row, j, l)));
            split(&messages[usize::from(j) - 1], &lens, Abort::Malformed).unwrap()
        })
        .collect();
    replies(&concat(&heads(&parts)), &parts, usize::from(run.round == 3))
}
/// A run in which party 1 changes its entry of one round, and signs it again in round 2. It gives the number of the
/// reply at which the first honest party stops (5 if none does), and the outcome of each honest party at that reply.
fn cheated(
    suite: Suite,
    (t, n): (u8, usize),
    round: u16,
    edit: impl Fn(&KeyGen, &mut [u8]),
) -> (u16, Vec<Result<(), Abort>>) {
    let d = description(suite, t, n);
    let (mut runs, mut messages): (Vec<_>, Vec<_>) =
        (0..n).map(|i| KeyGen::start(&seed(i), &d, &[7; 32]).unwrap()).unzip();
    for k in 1..5 {
        if k == round {
            let len = runs[0].mine.len() - if k == 2 { SIGNATURE } else { 0 };
            edit(&runs[0], &mut messages[0][..len]);
            if k == 2 {
                let signed = runs[0].run.signed(1, &messages[0][..len]);
                let sig = identity_sign(&seed(0), b"round", &signed, &[0; 32]).unwrap();
                messages[0][len..].copy_from_slice(&sig);
            }
            runs[0].mine = messages[0][..runs[0].mine.len()].to_vec();
        }
        let replies = relayed(&runs[0].run, &messages);
        let (mut next, mut outcomes) = (Vec::new(), Vec::new());
        for (a, run) in runs.into_iter().enumerate() {
            let step = run.reply(&replies[a]);
            outcomes.push(step.as_ref().map(|_| ()).map_err(|e| *e));
            if let Ok(Next::Round(run, message)) = step {
                next.push((*run, message));
            }
        }
        if k == 4 || outcomes[1..].iter().any(|x| x.is_err()) {
            let stopped = outcomes[1..].iter().any(|x| x.is_err());
            return (if stopped { k } else { 5 }, outcomes[1..].to_vec());
        }
        (runs, messages) = next.into_iter().unzip();
    }
    unreachable!()
}
/// At 2 of 3, party 1 deals the pieces of {2} and {3}, which parties 3 and 2 also hold.
fn small(round: u16, edit: impl Fn(&KeyGen, &mut [u8])) -> (u16, Vec<Result<(), Abort>>) {
    cheated(Suite::Masked65, (2, 3), round, edit)
}
/// The place of the hidden images in the third entry of party 1 at 2 of 3: after two tags and three identifiers.
const HIDDEN: usize = 5 * 64;

#[test]
fn a_run_with_no_change_certifies() {
    for suite in [Suite::Masked65, Suite::Seeded65, Suite::Open65] {
        assert_eq!(cheated(suite, (2, 3), 1, |_, _| ()), (5, vec![OK, OK]));
    }
    assert_eq!(small(2, |_, _| ()), (5, vec![OK, OK]));
    // The run number is free.
    assert_eq!(small(1, |_, e| e[0] ^= 1), (5, vec![OK, OK]));
}

#[test]
fn the_digest_of_an_empty_deal_is_tested_at_the_first_reply() {
    // At 3 of 3 no piece has two holders, so each deal is empty.
    let three = |at: usize| cheated(Suite::Masked65, (3, 3), 1, move |_, e| e[at] ^= 1);
    assert_eq!(three(0), (5, vec![OK, OK]));
    assert_eq!(three(96), (1, vec![NOBODY, NOBODY]));
    assert_eq!(three(96 + 64 + 63), (1, vec![NOBODY, NOBODY]));
}

#[test]
fn a_coin_must_open_its_digest_and_a_key_of_ml_kem_must_be_valid() {
    assert_eq!(small(1, |_, e| e[32] ^= 1), (2, vec![ONE, ONE]));
    assert_eq!(small(2, |_, e| e[KEM] ^= 1), (2, vec![ONE, ONE]));
    assert_eq!(small(2, |_, e| e[..2].fill(0xff)), (2, vec![ONE, ONE]));
    // The longer digest, where keys come from seeds, is tested to its end.
    assert_eq!(cheated(Suite::Seeded65, (2, 3), 1, |_, e| e[32 + 95] ^= 1), (2, vec![ONE, ONE]));
}

/// The verdicts of the coordinator and of party 3 on round 2, in which the entry of party j is changed at a place. Party
/// j signs the changed entry if signs is set, and else the network has changed it.
fn second_round(j: usize, at: usize, signs: bool) -> [Result<(), Abort>; 2] {
    let d = description(Suite::Masked65, 2, 3);
    let mut relay = Relay::new(&d).unwrap();
    let (runs, messages): (Vec<_>, Vec<_>) =
        (0..3).map(|i| KeyGen::start(&seed(i), &d, &[7; 32]).unwrap()).unzip();
    let replies = relay.round(&messages).unwrap();
    let next = runs.into_iter().zip(&replies).map(|(run, reply)| match run.reply(reply) {
        Ok(Next::Round(run, message)) => (*run, message),
        _ => unreachable!(),
    });
    let (mut runs, mut messages): (Vec<_>, Vec<_>) = next.unzip();
    messages[j - 1][at..at + 2].fill(0xff);
    if signs {
        let signed = runs[j - 1].run.signed(j as Party, &messages[j - 1][..KEM + 32]);
        let sig = identity_sign(&seed(j - 1), b"round", &signed, &[0; 32]).unwrap();
        messages[j - 1][KEM + 32..].copy_from_slice(&sig);
    }
    let reply = relayed(&runs[2].run, &messages).remove(2);
    [relay.round(&messages).map(drop), runs.remove(2).reply(&reply).map(drop)]
}

#[test]
fn a_false_entry_names_its_party_only_under_its_signature() {
    for (j, at) in [(1, 0), (1, KEM), (2, 0), (2, KEM)] {
        assert_eq!(second_round(j, at, true), [Err(Abort::Party(j as Party)); 2]);
        assert_eq!(second_round(j, at, false), [NOBODY; 2]);
    }
}

#[test]
fn a_party_that_a_false_deal_has_stopped_is_not_named() {
    let d = description(Suite::Masked65, 2, 3);
    let mut relay = Relay::new(&d).unwrap();
    let (mut runs, mut messages): (Vec<_>, Vec<_>) =
        (0..3).map(|i| KeyGen::start(&seed(i), &d, &[7; 32]).unwrap()).unzip();
    for k in 1..4 {
        // The message of party 1 in round 3 ends with its private messages to the parties 2 and 3.
        if k == 3 {
            *messages[0].iter_mut().nth_back(KEM + 32).unwrap() ^= 1;
        }
        let replies = relay.round(&messages).unwrap();
        let next = runs.into_iter().zip(&replies).map(|(run, reply)| match run.reply(reply) {
            Ok(Next::Round(run, message)) => (Some(*run), message),
            _ => (None, Vec::new()),
        });
        let (left, sent): (Vec<_>, Vec<_>) = next.unzip();
        (runs, messages) = (left.into_iter().flatten().collect(), sent);
    }
    assert_eq!((runs.len(), messages[1].len()), (2, 0));
    assert_eq!(relay.round(&messages), Err(Abort::Nobody));
}

#[test]
fn a_deal_must_have_its_digest_and_its_tag() {
    assert_eq!(small(1, |_, e| e[96] ^= 1), (3, vec![NOBODY, OK]));
    assert_eq!(small(1, |_, e| e[96 + 64] ^= 1), (3, vec![OK, NOBODY]));
    assert_eq!(small(3, |_, e| e[63] ^= 1), (3, vec![NOBODY, OK]));
    assert_eq!(small(3, |_, e| e[64] ^= 1), (3, vec![OK, NOBODY]));
}

#[test]
fn the_hidden_string_must_open_to_zeros_and_values_below_q() {
    assert_eq!(small(3, |_, e| e[HIDDEN + 63] ^= 1), (4, vec![NOBODY, NOBODY]));
    assert_eq!(small(4, |_, e| e[47] ^= 1), (4, vec![NOBODY, NOBODY]));
    // The first value of the first image becomes q, or q - 1, which only the holder of that piece refuses.
    let with = |value: u32| {
        small(3, move |k, e| {
            let pad = k.run.image_pad(1, &k.opening().0, e.len() - HIDDEN);
            let top = (e[HIDDEN + 66] ^ pad.0[66]) & 0x80;
            let bytes = value.to_le_bytes();
            for (m, byte) in [bytes[0], bytes[1], bytes[2] | top].into_iter().enumerate() {
                e[HIDDEN + 64 + m] = byte ^ pad.0[64 + m];
            }
        })
    };
    assert_eq!(with(8_380_417), (4, vec![NOBODY, NOBODY]));
    assert_eq!(with(8_380_416), (4, vec![OK, NOBODY]));
}

#[test]
fn identifiers_and_images_are_tested_before_the_certification() {
    // The identifiers of the keys that party 1 shares with 2 and 3, and the first byte of the image of {3}.
    assert_eq!(small(3, |_, e| e[3 * 64] ^= 1), (4, vec![NOBODY, OK]));
    assert_eq!(small(3, |_, e| e[4 * 64] ^= 1), (4, vec![OK, NOBODY]));
    assert_eq!(small(3, |_, e| e[HIDDEN + 64 + 4416] ^= 1), (4, vec![NOBODY, OK]));
    // Where keys come from seeds, the identifiers of the seeds of {2} and {3} follow the two tags.
    let seeded = |at: usize| cheated(Suite::Seeded65, (2, 3), 3, move |_, e| e[at] ^= 1);
    assert_eq!([seeded(2 * 64), seeded(3 * 64)], [(4, vec![OK, NOBODY]), (4, vec![NOBODY, OK])]);
}

/// The recovery data of an honest run at 2 of 3.
fn honest(suite: Suite) -> Vec<u8> {
    let d = description(suite, 2, 3);
    let mut relay = Relay::new(&d).unwrap();
    let (mut runs, mut messages): (Vec<_>, Vec<_>) =
        (0..3).map(|i| KeyGen::start(&seed(i), &d, &[7; 32]).unwrap()).unzip();
    loop {
        let replies = relay.round(&messages).unwrap();
        let mut next = Vec::new();
        messages.clear();
        for (run, reply) in runs.into_iter().zip(&replies) {
            match run.reply(reply).unwrap() {
                Next::Round(run, message) => {
                    next.push(*run);
                    messages.push(message);
                }
                Next::Certified(message) => messages.push(message),
            }
        }
        if next.is_empty() {
            return relay.finish(&messages).unwrap();
        }
        runs = next;
    }
}

#[test]
fn load_refuses_a_secret_with_one_key_or_seed_changed() {
    // The secret of party 2: its root, its keys with 1 and 3, then the seeds of {1}, which it deals, and of {3}.
    let loaded = |suite, at: Option<usize>| {
        let c = check(&honest(suite)).unwrap();
        let mut secret = open_box(&seed(1), &c.g.gid, 2, &c.boxes[1]).unwrap();
        if let Some(at) = at {
            secret.0[32 * at] ^= 1;
        }
        load(&c.g, 2, &secret.0).map(|_| ())
    };
    assert_eq!([0, 1, 2, 3, 4].map(|at| loaded(Suite::Masked65, Some(at))), [NOBODY; 5]);
    assert_eq!([0, 1].map(|at| loaded(Suite::Seeded65, Some(at))), [NOBODY; 2]);
    assert_eq!([0, 1, 2].map(|at| loaded(Suite::Open65, Some(at))), [NOBODY; 3]);
    for suite in [Suite::Masked65, Suite::Seeded65, Suite::Open65] {
        assert_eq!(loaded(suite, None), OK);
    }
}

#[test]
fn load_tests_the_own_session_key_of_the_open_form() {
    let mut c = check(&honest(Suite::Open65)).unwrap();
    let secret = open_box(&seed(1), &c.g.gid, 2, &c.boxes[1]).unwrap();
    c.g.ids[1][64] ^= 1;
    assert_eq!(load(&c.g, 2, &secret.0).err(), Some(Abort::Nobody));
}

#[test]
fn recovery_data_have_an_exact_length_and_images_below_q() {
    let data = honest(Suite::Masked65);
    assert_eq!(check(&[&data[..], &[0]].concat()).err(), Some(Abort::Malformed));
    assert_eq!(check(&data[..data.len() - 1]).err(), Some(Abort::Malformed));
    let (mut wide, end) = (data.clone(), data.len() - 3 * (32 * 5 + 64 + SIGNATURE));
    wide[end - 3..end].fill(255);
    assert_eq!(check(&wide).err(), Some(Abort::Malformed));
}

#[test]
fn the_coordinator_takes_four_rounds_of_n_messages() {
    let d = description(Suite::Masked65, 2, 3);
    let messages: Vec<_> = (0..3).map(|i| KeyGen::start(&seed(i), &d, &[7; 32]).unwrap().1).collect();
    assert_eq!(Relay::new(&d).unwrap().round(&messages[..2]), Err(Abort::Refused));
    assert_eq!(Relay::new(&d).unwrap().finish(&messages), Err(Abort::Refused));
    assert!(Relay::new(&d).unwrap().round(&messages).is_ok());
}

#[test]
fn a_box_opens_under_its_seed_key_and_party_alone() {
    let c = check(&honest(Suite::Masked65)).unwrap();
    let (gid, boxed) = (c.g.gid, &c.boxes[1]);
    assert!(open_box(&seed(1), &gid, 2, boxed).is_ok());
    assert!(open_box(&seed(0), &gid, 2, boxed).is_err());
    assert!(open_box(&seed(1), &[0; 64], 2, boxed).is_err());
    assert!(open_box(&seed(1), &gid, 3, boxed).is_err());
    for at in [0, boxed.len() - 65, boxed.len() - 1] {
        let mut changed = boxed.clone();
        changed[at] ^= 1;
        assert!(open_box(&seed(1), &gid, 2, &changed).is_err());
    }
}

#[test]
fn the_coordinator_refuses_a_false_certification() {
    let d = description(Suite::Masked65, 2, 3);
    let data = honest(Suite::Masked65);
    let len = 32 * 5 + 64 + SIGNATURE;
    let finish = |edit: fn(&mut Vec<Vec<u8>>)| {
        let (mut relay, mut runs, mut messages) = (Relay::new(&d).unwrap(), Vec::new(), Vec::new());
        for i in 0..3 {
            let (run, message) = KeyGen::start(&seed(i), &d, &[7; 32]).unwrap();
            runs.push(run);
            messages.push(message);
        }
        for _ in 0..3 {
            let replies = relay.round(&messages).unwrap();
            let next = runs.into_iter().zip(&replies).map(|(run, reply)| match run.reply(reply) {
                Ok(Next::Round(run, message)) => (*run, message),
                _ => unreachable!(),
            });
            (runs, messages) = next.unzip();
        }
        relay.round(&messages).unwrap();
        assert_eq!(relay.round(&messages), Err(Abort::Refused));
        let mut certifications: Vec<_> =
            data[data.len() - 3 * len..].chunks(len).map(<[u8]>::to_vec).collect();
        edit(&mut certifications);
        relay.finish(&certifications)
    };
    assert_eq!(finish(|_| ()), Ok(data.clone()));
    assert_eq!(finish(|c| c[1][0] ^= 1), Err(Abort::Nobody));
    assert_eq!(finish(|c| c[2].push(0)), Err(Abort::Nobody));
    assert_eq!(finish(|c| c.swap(0, 1)), Err(Abort::Nobody));
    assert_eq!(finish(|c| c.truncate(2)), Err(Abort::Refused));
}

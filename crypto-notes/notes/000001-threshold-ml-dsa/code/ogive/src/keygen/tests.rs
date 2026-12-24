//! A cheating party in key generation: each check refuses, beside an honest run.
use super::*;
use crate::describe::{describe, identity_key};
use crate::lab::{distinct, shows};
use crate::switch::{Rare, failing, forcing, unless};
use crate::{Form, Row};
const OK: Result<(), Abort> = Ok(());
const ONE: Result<(), Abort> = Err(Abort::Party(1));
const NOBODY: Result<(), Abort> = Err(Abort::Nobody);
/// The box, with one bit changed if a test forces a fault.
pub(super) fn struck(mut boxed: Secret) -> Secret {
    boxed.0[0] ^= 1 - unless(Rare::Box, 1);
    boxed
}
fn seed(i: usize) -> Key {
    [i as u8 + 1; 32]
}
fn relayed(run: &Transcript, messages: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let (terms, n) = (&run.d.terms, run.d.terms.n);
    let parts: Vec<_> = (1..=n)
        .map(|j| {
            let mut lens = vec![run.listed_len(j)];
            lens.extend((j + 1..=n).filter(|_| run.round == 3).map(|l| private_len(terms, j, l)));
            split(&messages[usize::from(j) - 1], &lens, Abort::Malformed).unwrap()
        })
        .collect();
    replies(&concat(&heads(&parts)), &parts, usize::from(run.round == 3))
}
type Ends = (u16, Vec<Result<(), Abort>>);
fn cheated(three: bool, round: u16, edit: impl Fn(&KeyGen, &mut [u8])) -> Ends {
    cheated_by(0, three, round, edit)
}
/// The round in which the others stop, and their ends, if the party at place c changes its entry of a round.
fn cheated_by(c: usize, three: bool, round: u16, edit: impl Fn(&KeyGen, &mut [u8])) -> Ends {
    let n = if three { 3 } else { 4 };
    let keys: Vec<_> = (0..n).map(|i| identity_key(&seed(i)).unwrap()).collect();
    let d = if three {
        describe(Form::Three, &Row::find(1).unwrap(), 2, 0, b"c", &keys)
    } else {
        describe(Form::Pairs, &Row::find(13).unwrap(), 2, 3, b"c", &keys)
    };
    let (mut runs, mut messages): (Vec<_>, Vec<_>) =
        (0..n).map(|i| KeyGen::start(&seed(i), &d, &[7; 32]).unwrap()).unzip();
    for k in 1..5 {
        if k == round {
            let len = runs[c].mine.len() - if k == 2 { SIGNATURE } else { 0 };
            edit(&runs[c], &mut messages[c][..len]);
            if k == 2 {
                let signed = runs[c].run.signed(c as Party + 1, &messages[c][..len]);
                let sig = identity_sign(&seed(c), b"round", &signed, &[0; 32]).unwrap();
                messages[c][len..].copy_from_slice(&sig);
            }
            runs[c].mine = messages[c][..runs[c].mine.len()].to_vec();
        }
        let replies = relayed(&runs[0].run, &messages);
        let (mut next, mut outcomes) = (Vec::new(), Vec::new());
        for (a, run) in runs.into_iter().enumerate() {
            let step = run.reply(&replies[a]);
            outcomes.push(step.as_ref().map(|_| ()).map_err(|e| *e));
            if let Ok(Keying::Round(run, message)) = step {
                next.push((*run, message));
            }
        }
        let others = [&outcomes[..c], &outcomes[c + 1..]].concat();
        let stopped = others.iter().any(|x| x.is_err());
        if k == 4 || stopped {
            return (if stopped { k } else { 5 }, others);
        }
        if next.len() != n {
            return (9, outcomes);
        }
        (runs, messages) = next.into_iter().unzip();
    }
    unreachable!()
}
#[test]
fn twin() {
    assert_eq!(cheated(true, 1, |_, _| ()), (5, vec![OK, OK]));
    assert_eq!(cheated(false, 2, |_, _| ()), (5, vec![OK, OK, OK]));
}
#[test]
fn empty() {
    assert_eq!(cheated(false, 1, |_, e| e[96 + 64] ^= 1), (1, vec![NOBODY; 3]));
    assert_eq!(cheated(false, 1, |_, e| e[96 + 128] ^= 1), (1, vec![NOBODY; 3]));
}
#[test]
fn coin() {
    assert_eq!(cheated(true, 2, |_, e| e[KEM] ^= 1), (2, vec![ONE, ONE]));
    assert_eq!(cheated(true, 1, |_, e| e[32 + 95] ^= 1), (2, vec![ONE, ONE]));
}
#[test]
fn kem() {
    assert_eq!(cheated(true, 2, |_, e| e[..2].fill(0xff)), (2, vec![ONE, ONE]));
}
#[test]
fn deal() {
    assert_eq!(cheated(true, 1, |_, e| e[128] ^= 1), (3, vec![NOBODY, OK]));
}
#[test]
fn zeros() {
    assert_eq!(cheated(true, 3, |_, e| e[4 * 64 + 63] ^= 1), (4, vec![NOBODY; 2]));
}
#[test]
fn wide() {
    assert_eq!(
        cheated(true, 3, |k, e| {
            let h = 4 * 64;
            let pad = k.run.image_pad(1, &k.opening().0, e.len() - h);
            for m in 0..3 {
                e[h + 64 + m] = 0xff ^ pad.0[64 + m];
            }
        }),
        (4, vec![NOBODY; 2])
    );
}
#[test]
fn ids() {
    let (round, ends) = cheated(true, 3, |_, e| e[2 * 64] ^= 1);
    assert!(round == 4 && ends.contains(&Err(Abort::Nobody)));
}

#[test]
fn the_checks_read_each_party() {
    for c in 0..3 {
        let (who, hidden) = (Err(Abort::Party(c as Party + 1)), [256, 128, 0][c]);
        assert_eq!(cheated_by(c, true, 2, |_, _| ()), (5, vec![OK, OK]));
        assert_eq!(cheated_by(c, true, 2, |_, e| e[KEM] ^= 1), (2, vec![who, who]));
        assert_eq!(cheated_by(c, true, 2, |_, e| e[..2].fill(0xff)), (2, vec![who, who]));
        let (runs, mut messages) = upto(&described(Form::Three, 1, 3, 0), 3, 2);
        *messages[c].last_mut().unwrap() ^= 1;
        let replies = relayed(&runs[0].run, &messages);
        for (a, run) in runs.into_iter().enumerate().filter(|x| x.0 != c) {
            assert_eq!(run.reply(&replies[a]).map(drop), NOBODY);
        }
        // Parties 1 and 2 deal pieces. The last value of the last image is set above q.
        if c < 2 {
            let wide = |k: &KeyGen, e: &mut [u8]| {
                let (pad, end) = (k.run.image_pad(k.i, &k.opening().0, e.len() - hidden), e.len());
                (1..4).for_each(|m| e[end - m] = 0xff ^ pad.0[pad.0.len() - m]);
            };
            assert_eq!(cheated_by(c, true, 3, |_, e| e[hidden] ^= 1), (4, vec![NOBODY; 2]));
            assert_eq!(cheated_by(c, true, 3, wide), (4, vec![NOBODY; 2]));
        }
    }
    assert_eq!(cheated_by(0, true, 1, |_, e| e[128 + 64] ^= 1), (3, vec![OK, NOBODY]));
    assert_eq!(cheated_by(1, true, 1, |_, e| e[128] ^= 1), (3, vec![OK, NOBODY]));
    for at in [96, 96 + 64] {
        assert_eq!(cheated_by(1, false, 1, |_, e| e[at] ^= 1), (1, vec![NOBODY; 3]));
    }
}

/// Honest runs on a description, with their messages of a round from 1 to 4.
fn upto(d: &[u8], n: usize, round: u16) -> (Vec<KeyGen>, Vec<Vec<u8>>) {
    let (mut runs, mut messages): (Vec<_>, Vec<_>) =
        (0..n).map(|i| KeyGen::start(&seed(i), d, &[7; 32]).unwrap()).unzip();
    for _ in 1..round {
        let replies = relayed(&runs[0].run, &messages);
        let step = |(run, reply): (KeyGen, Vec<u8>)| match run.reply(&reply).unwrap() {
            Keying::Round(run, message) => (*run, message),
            Keying::Certified(_) => panic!(),
        };
        (runs, messages) = runs.into_iter().zip(replies).map(step).unzip();
    }
    (runs, messages)
}
fn described(form: Form, row: u8, n: usize, team: Parties) -> Vec<u8> {
    let keys: Vec<_> = (0..n).map(|i| identity_key(&seed(i)).unwrap()).collect();
    describe(form, &Row::find(row).unwrap(), 2, team, b"c", &keys)
}

/// Party 1 draws its pieces as their dealer in round 3, and again before it certifies.
#[test]
fn a_failed_piece_ends_the_run() {
    for (form, row, n, team, pieces) in [(Form::Three, 4, 3, 0, 2), (Form::Pairs, 13, 4, 3, 1)] {
        let d = described(form, row, n, team);
        for (round, at) in [2, 4].into_iter().flat_map(|r| (0..=pieces).map(move |at| (r, at))) {
            let (mut runs, messages) = upto(&d, n, round);
            let reply = relayed(&runs[0].run, &messages).remove(0);
            let step = failing(at..at + 1, || runs.remove(0).reply(&reply));
            assert_eq!(step.err(), (at < pieces).then_some(Abort::Nobody), "{row} {round} {at}");
        }
    }
}

impl KeyGen {
    /// A run for the teams 1, 2, 3 and 4, 5, in which party 2 deals nothing to party 3. The coordinator sends party 3 a
    /// ciphertext of its own in the name of party 2. The tag refuses it, and party 3 then takes its key by hand, as a
    /// run with no test of tags would. It returns the signer of party 3, unless this party refuses, and the key as the
    /// coordinator forms it.
    pub(crate) fn planted(row: u8) -> Result<(crate::Signer, Key), Abort> {
        let d = described(Form::Pairs, row, 5, 7);
        let (mut runs, messages) = upto(&d, 5, 3);
        let (ct, key) = ext::encaps(&runs[0].run.entry(2, 3)[..KEM], &[9; 32]);
        let known = pair_key(runs[0].terms(), &pair_secret(&key.0, &runs[0].run.views[2], 2, 3, &ct).0);
        let mut reply = relayed(&runs[0].run, &messages).remove(2);
        let at = reply.len() - KEM;
        reply[at..].copy_from_slice(&ct);
        assert_eq!(runs.remove(2).reply(&reply).err(), Some(Abort::Nobody));

        let (mut runs, messages) = upto(&d, 5, 4);
        let taken = runs[2].receive(2, runs[2].run.entry(3, 2), &ct).key;
        runs[2].lower.0[32..].copy_from_slice(&taken.0[..]);
        let (replies, mut relay, mut certified) =
            (relayed(&runs[0].run, &messages), Relay::new(&d)?, Vec::new());
        for round in 1..5 {
            relay.round(&upto(&d, 5, round).1)?;
        }
        for (run, reply) in runs.into_iter().zip(replies) {
            let Keying::Certified(message) = run.reply(&reply)? else { panic!() };
            certified.push(message);
        }
        Ok((crate::Signer::recover(&seed(2), &d, &relay.finish(&certified)?)?, *known.0))
    }
}

#[test]
fn pads_tags_keys_and_names_read_each_input() {
    let ps = |key, view, i, j, ct| *pair_secret(&[key; 32], &[view; 64], i, j, &[ct]).0;
    let all = [
        (0, 0, 1, 2, 0),
        (1, 0, 1, 2, 0),
        (0, 1, 1, 2, 0),
        (0, 0, 3, 2, 0),
        (0, 0, 1, 3, 0),
        (0, 0, 1, 2, 1),
    ];
    assert!(distinct(&all.map(|x| ps(x.0, x.1, x.2, x.3, x.4))));
    let pad = |ps| padded(&[ps; 64], &[0; 32]).0.to_vec();
    assert!(distinct(&[pad(0), pad(1), vec![0; 32]]));
    assert!(distinct(&[(0, 0), (0, 1), (1, 0)].map(|x| tag(&[x.0; 64], &[x.1]))));
    let run = upto(&described(Form::Pairs, 13, 4, 3), 4, 3).0.remove(0);
    assert!(pair_key(run.terms(), &[0; 64]).0 != pair_key(run.terms(), &[1; 64]).0);
    let three = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)];
    let name = |x: (u8, u8, u8)| record::key_name(&[x.0; 64], &[x.1; 64], &[&[0; 199][..], &[x.2]].concat());
    assert!(distinct(&three.map(name)));
    assert!(distinct(&three.map(|x| certified(&[x.0; 64], x.1.into(), &[x.2]))));
    assert!(distinct(&three.map(|x| run.run.deal_digest(x.0.into(), x.1.into(), &[x.2]))));
    let two = [(1, 0), (2, 0), (1, 1)];
    assert!(distinct(&two.map(|x| run.run.coin_digest(x.0, &[x.1]))));
    assert!(distinct(&two.map(|x| run.run.signed(x.0, &[x.1]))));
    assert!(distinct(&two.map(|x| run.run.image_pad(x.0, &[x.1], 32).0.to_vec())));
}

/// All parties take the same fresh bytes here, and a copy of a run that meets another view draws anew.
#[test]
fn draws_read_the_seed_and_the_view() {
    let (mut runs, first) = upto(&described(Form::Three, 1, 3, 0), 3, 1);
    assert!(distinct(&first.iter().map(|x| &x[..32]).collect::<Vec<_>>()));
    let drawn = |x: &KeyGen| x.draw(b"kem").public::<64>();
    let before = drawn(&runs[0]);
    runs[0].run.views[0][63] ^= 1;
    assert!(drawn(&runs[0]) != before);
    let mut run = upto(&described(Form::Three, 1, 3, 0), 3, 3).0.remove(0);
    let before = (run.opening().0.to_vec(), run.run.image_pad(1, &[], 32).0.to_vec());
    run.run.views[2][63] ^= 1;
    assert!(*run.opening().0 != before.0 && *run.run.image_pad(1, &[], 32).0 != before.1);
}

#[test]
fn draws_deals_and_digests_read_their_names_the_round_and_the_description() {
    let (mut runs, _) = upto(&described(Form::Pairs, 13, 4, 3), 4, 3);
    let names: [&[u8]; 5] = [b"role", b"nonce", b"kem", b"sig", b"m"];
    assert!(distinct(&names.map(|x| runs[0].draw(x).public::<32>())));
    let deal = |x: (usize, &[u8], u8)| runs[x.0].deal(x.1, &[x.2, 0]).public::<32>();
    assert!(distinct(
        &[(0, &b"coin"[..], 0), (0, b"root", 0), (0, b"seed", 0), (0, b"seed", 1), (1, b"seed", 1)].map(deal)
    ));
    for j in 2..5 {
        let ek = &runs[0].run.entry(2, j)[..KEM];
        let coins =
            hk(b"draw").part(&runs[0].root.0[..]).part(runs[0].run.view()).part(b"m").word(j).part(ek);
        assert!(runs[0].send(j).private[..KEM] == ext::encaps(ek, &coins.public()).0);
    }
    let run = &mut runs[0].run;
    let before = (run.signed(1, &[]), run.coin_digest(1, &[]), run.deal_digest(1, 2, &[]));
    run.round += 1;
    run.d.did[63] ^= 1;
    assert!(run.signed(1, &[]) != before.0 && run.coin_digest(1, &[]) != before.1);
    assert!(run.deal_digest(1, 2, &[]) != before.2);
}

#[test]
fn views_and_the_matrix_follow_from_all_that_came_before() {
    let (runs, _) = upto(&described(Form::Three, 1, 3, 0), 3, 4);
    let run = &runs[0].run;
    for k in 1..4 {
        let entries: Vec<u8> =
            (1..4).flat_map(|j| hk(b"entry").part(run.entry(k, j)).public::<64>()).collect();
        let view = hk(b"view").part(&run.views[k - 1]).word(k as u16).part(&entries).part(&[]).public();
        assert!(run.views[k] == view);
    }
    let coins: Vec<u8> = (1..4).flat_map(|j| run.entry(2, j)[KEM..].to_vec()).collect();
    let both: [u8; 96] = h(Form::Three, b"dkg/rho").part(&run.views[1]).part(&coins).public();
    assert!(both[..32] == run.rho && both[32..] == run.sid);
}

#[test]
fn no_message_shows_a_seed_a_key_or_an_early_image() {
    for (form, row, n, team) in [(Form::Three, 2, 4, 0), (Form::Pairs, 13, 4, 3)] {
        let d = described(form, row, n, team);
        let (runs, third) = upto(&d, n, 3);
        let (last, fourth) = upto(&d, n, 4);
        let (secret, c) = (last[0].secret(), runs[0].dealt()[0]);
        let reply = relayed(&last[0].run, &fourth).remove(0);
        let Ok(Keying::Certified(boxed)) = last.into_iter().next().unwrap().reply(&reply) else { panic!() };
        let early = [1, 2].map(|round| upto(&d, n, round).1.concat()).concat();
        let all = [early, third.concat(), fourth.concat(), boxed].concat();
        assert!(
            secret.0.chunks(32).all(|x| !shows(&all, x)) && shows(&secret.0, &runs[0].dealt_seed(c).0[..])
        );
        let mut image = vec![0; IMAGE];
        assert!(runs[0].put_image(&matrix(&runs[0].run.rho).unwrap(), c, 0, &mut image));
        assert!(!shows(&third[0], &image[..32]));
    }
}

#[test]
fn each_tag_is_tested() {
    let d = described(Form::Pairs, 13, 4, 3);
    for from in 0..4 {
        let (mut runs, messages) = upto(&d, 4, 3);
        let mut reply = relayed(&runs[0].run, &messages).remove(3);
        let at: usize = (1..from).map(|j| runs[0].run.listed_len(j)).sum();
        reply[at + 64 * usize::from(3 - from.max(1))] ^= u8::from(from > 0);
        assert_eq!(runs.remove(3).reply(&reply).err(), (from > 0).then_some(Abort::Nobody));
    }
}

/// The relay takes the message of each of three parties at its place, and none outside these places.
const TAKEN: [bool; 5] = [false, true, true, true, false];

#[test]
fn the_relay_tests_counts_lengths_and_order() {
    let d = described(Form::Three, 1, 3, 0);
    let mut relay = Relay::new(&d).unwrap();
    for round in 1..5 {
        let (_, sent) = upto(&d, 3, round);
        assert_eq!(relay.round(&sent[..2]), Err(Abort::Refused));
        assert_eq!(relay.round(&[&sent[..], &sent[..1]].concat()), Err(Abort::Refused));
        for (at, more) in (0..3).flat_map(|at| [(at, false), (at, true)]) {
            let mut changed = sent.clone();
            let len = changed[at].len();
            if more || len > 0 {
                changed[at].resize(if more { len + 1 } else { len - 1 }, 0);
                assert_eq!(relay.round(&changed), Err(Abort::Nobody));
                assert!(!relay.takes(at as Party + 1, &changed[at]));
            }
        }
        assert_eq!([0, 1, 2, 3, 4].map(|j| relay.takes(j, &sent[usize::from(j + 2) % 3])), TAKEN);
        assert!(relay.round(&sent).is_ok());
    }
    assert_eq!(relay.round(&upto(&d, 3, 4).1), Err(Abort::Refused));
    let (runs, sent) = upto(&d, 3, 4);
    let replies = relayed(&runs[0].run, &sent);
    let certify = |(run, reply): (KeyGen, Vec<u8>)| match run.reply(&reply) {
        Ok(Keying::Certified(message)) => message,
        _ => panic!(),
    };
    let boxes: Vec<_> = runs.into_iter().zip(replies).map(certify).collect();
    let finish = |rounds, boxes: &[Vec<u8>]| {
        let mut relay = Relay::new(&d).unwrap();
        (1..=rounds).for_each(|round| drop(relay.round(&upto(&d, 3, round).1).unwrap()));
        relay.finish(boxes).map(drop)
    };
    let more = [&boxes[..], &boxes[..1]].concat();
    assert_eq!([finish(4, &boxes[..2]), finish(4, &more), finish(3, &boxes)], [Err(Abort::Refused); 3]);
    for (at, change) in (0..3).flat_map(|at| (0..3).map(move |change| (at, change))) {
        let mut changed = boxes.clone();
        match change {
            0 => changed[at][0] ^= 1,
            1 => changed[at].push(0),
            _ => changed[at].truncate(100),
        }
        assert_eq!(relay.finish(&changed).map(drop), NOBODY);
        assert!(!relay.takes(at as Party + 1, &changed[at]));
    }
    assert_eq!([0, 1, 2, 3, 4].map(|j| relay.takes(j, &boxes[usize::from(j + 2) % 3])), TAKEN);
    assert!(!relay.takes(1, &boxes[1]) && relay.finish(&boxes).is_ok());
}

#[test]
fn a_reply_has_its_exact_length() {
    let d = described(Form::Three, 1, 3, 0);
    for (round, more) in (1..5).flat_map(|round| [(round, 0), (round, 1)]) {
        let (mut runs, messages) = upto(&d, 3, round);
        let reply = join(&relayed(&runs[0].run, &messages).remove(2), &vec![0; more]);
        assert_eq!(runs.remove(2).reply(&reply).err(), (more > 0).then_some(Abort::Coordinator));
    }
}

/// A changed byte names nobody, and takes shows the one message to drop. A party that signs a false entry is named.
#[test]
fn the_relay_names_a_party_on_its_signature_alone() {
    let d = described(Form::Pairs, 13, 4, 3);
    let mut relay = Relay::new(&d).unwrap();
    // The digests of two empty deals, a key, a coin and a signature, and an opening.
    for (round, places) in [(1, &[160, 224][..]), (2, &[0, KEM, KEM + 32]), (3, &[]), (4, &[0])] {
        let (runs, sent) = upto(&d, 4, round);
        for &at in places {
            let mut changed = sent.clone();
            changed[0][at] ^= 1;
            assert_eq!(relay.round(&changed), Err(Abort::Nobody), "{round} {at}");
            let taken = [1, 2, 3, 4].map(|j| relay.takes(j, &changed[usize::from(j) - 1]));
            assert_eq!(taken, [false, true, true, true], "{round} {at}");
        }
        for at in [0, KEM].into_iter().filter(|_| round == 2) {
            let mut changed = sent.clone();
            changed[1][at..at + 2].fill(0xff);
            assert_eq!(relay.round(&changed), Err(Abort::Nobody));
            let reply = relayed(&runs[0].run, &changed).remove(0);
            assert_eq!(upto(&d, 4, 2).0.remove(0).reply(&reply).err(), Some(Abort::Nobody));
            let signed = runs[1].run.signed(2, &changed[1][..KEM + 32]);
            let sig = identity_sign(&seed(1), b"round", &signed, &[0; 32]).unwrap();
            changed[1][KEM + 32..].copy_from_slice(&sig);
            assert_eq!(relay.round(&changed), Err(Abort::Party(2)));
            assert!(relay.takes(2, &changed[1]));
        }
        assert!(relay.round(&sent).is_ok());
    }
}

/// Party 1 hides a string with a false zero byte, or an image with a value above q.
#[test]
fn the_relay_drops_an_opening_to_a_false_string() {
    let d = described(Form::Three, 1, 3, 0);
    for changed in [63..64, 64..67] {
        let mut relay = Relay::new(&d).unwrap();
        for round in 1..4 {
            let (runs, mut sent) = upto(&d, 3, round);
            if round == 3 {
                let pad = runs[0].run.image_pad(1, &runs[0].opening().0, 67);
                changed.clone().for_each(|m| sent[0][256 + m] = 0xff ^ pad.0[m]);
            }
            relay.round(&sent).unwrap();
        }
        let sent = upto(&d, 3, 4).1;
        assert_eq!([1, 2].map(|j| relay.takes(j, &sent[usize::from(j) - 1])), [false, true]);
    }
}

#[test]
fn a_rare_failure_ends_the_step() {
    let d = described(Form::Three, 1, 3, 0);
    assert_eq!(forcing(Rare::Identity, || identity_key(&seed(0))), Err(Abort::Nobody));
    assert_eq!(forcing(Rare::Identity, || KeyGen::start(&seed(0), &d, &[7; 32])).err(), Some(Abort::Nobody));
    // Signatures follow the replies to rounds 1 and 4, matrices those to rounds 2 and 4, and the box the last one.
    for (event, rounds) in [(Rare::Signature, [1, 4]), (Rare::Matrix, [2, 4]), (Rare::Box, [4, 4])] {
        for round in 1..5 {
            let (mut runs, messages) = upto(&d, 3, round);
            let reply = relayed(&runs[0].run, &messages).remove(0);
            let step = forcing(event, || runs.remove(0).reply(&reply));
            assert_eq!(step.err(), rounds.contains(&round).then_some(Abort::Nobody), "{round}");
        }
    }
}

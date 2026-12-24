use moulin_core::field::P;
use moulin_core::pack::read_values;

use super::*;
use crate::engine::Plain;
use crate::keygen::program::tests::OTHER_BUILD;
use crate::testing::{channels, committee, share_of};
use crate::{
    Abort, Consent, Coordinator, Crs, Join, Keygen, Party, Prepare, Reshare, Session, Step, convert,
};

/// A build that reads the bytes of the weights as signed numbers holds another digest.
#[test]
fn the_digest_takes_the_weights_in_use() {
    let weights = convert::weights(&[3; 64], &[Fp::ONE; 12]);
    let signed = Vec::from_iter(weights.iter().map(|w| w.map(|x| (x + 128) as u8 as i8 as i16)));
    let digest = |weights: &Weights| {
        let mut channel = channels(2).remove(0);
        bind_weights(&mut channel, weights);
        channel.digest
    };
    assert_eq!(digest(&weights), digest(&weights.clone()));
    assert_ne!(digest(&weights), digest(&signed));
}

/// A build that takes 128 off in one byte holds weights with the same low bytes.
#[test]
#[should_panic(expected = "a weight lies in")]
fn wrapped_weights_stop_the_call() {
    let weights = convert::weights(&[3; 64], &[Fp::ONE; 12]);
    bind_weights(
        &mut channels(2).remove(0),
        &Vec::from_iter(weights.iter().map(|w| w.map(|x| x as u8 as i16))),
    );
}

#[test]
fn so_does_a_weight_at_either_edge() {
    let stops =
        |w| std::panic::catch_unwind(|| bind_weights(&mut channels(2).remove(0), &vec![[w; 1_280]])).is_err();
    assert_eq!([-129, -128, 127, 128].map(stops), [true, false, false, true]);
}

fn digest_on(word: u64) -> Digest {
    let mut channel = channels(2).remove(0);
    bind_vectors(&mut channel, &[vec![Fp::ONE, Fp::residue(word), Fp::ONE]]);
    channel.digest
}

#[test]
fn the_digest_takes_the_words_of_the_vectors() {
    assert!(digest_on(5) == digest_on(5) && digest_on(5) != digest_on(6) && digest_on(5) != digest_on(P + 5));
}

#[test]
#[should_panic(expected = "wider than its vector")]
fn a_word_of_over_44_bits_stops_the_call() {
    digest_on(5 + (1 << 44));
}

type Sent = Option<Vec<u8>>;
type Steps<'a> = Box<dyn FnMut(&[u8]) -> Result<Sent, Abort> + 'a>;

fn steps<S: Session + 'static>(started: (Party<S>, Vec<u8>), context: &S::Context) -> (Steps<'_>, Sent) {
    let (mut party, first) = started;
    let step = move |reply: &[u8]| match party.round(context, reply)? {
        Step::Send(message) => Ok(Some(message)),
        _ => Ok(None),
    };
    (Box::new(step), Some(first))
}

/// Plays rounds 0 to the last, with another build at one place and a hand on the messages of each round. It gives
/// the round, the place and the cause of the first abort.
fn play<S: Session<Context = Crs>>(
    (mut coordinator, crs): (Coordinator<S>, &Crs),
    parties: Vec<(Steps, Sent)>,
    (last, other): (usize, Option<usize>),
    mut change: impl FnMut(usize, &mut [Sent]),
) -> Result<(), (usize, usize, Abort)> {
    let (mut steps, mut sent): (Vec<_>, Vec<_>) = parties.into_iter().unzip();
    for round in 0..=last {
        change(round, &mut sent);
        for place in coordinator.owing() {
            coordinator.take(place, &sent[place].take().unwrap()).unwrap();
        }
        let turn = coordinator.close(crs).map_err(|abort| (round, sent.len(), abort))?;
        for &place in &turn.readers {
            OTHER_BUILD.set(other == Some(place));
            let next = steps[place](&turn.replies.to(place));
            OTHER_BUILD.set(false);
            sent[place] = next.map_err(|abort| (round, place, abort))?;
        }
    }
    Ok(())
}

/// A move from 2 of 2 to 2 of 2, up to the step in which the old parties load their shares.
fn moved(other: Option<usize>, change: impl FnMut(usize, &mut [Sent])) -> Result<(), (usize, usize, Abort)> {
    let ((old_ids, old), (new_ids, new), mut crs) = (committee(2, 2, 1), committee(2, 2, 2), Crs::new());
    let mut shares = [1, 2].map(|i| share_of(&old, i));
    shares[0].keys[32..].fill(9);
    shares[1].keys[..32].fill(9);
    let key = shares[0].group_key();
    crs.prepare_reshare(&old, key, &[1, 2]).unwrap();
    let (coordinator, task) = Reshare::<Plain>::coordinator(&old, key, &[1, 2], &new).unwrap();
    let mut parties = Vec::new();
    for (identity, share) in old_ids.iter().zip(&shares) {
        let consent = Consent { sharing: share.key_file(), index: share.index(), target: new.hash() };
        let started = Reshare::<Plain>::party(&crs, identity, share, &new, &consent, &task, [1; 64]);
        parties.push(steps(started.unwrap(), &crs));
    }
    for identity in &new_ids {
        parties.push(steps(Join::<Plain>::party(identity, &old, key, &new, &task, [1; 64]).unwrap(), &()));
    }
    play((coordinator, &crs), parties, (10, other), change)
}

/// One new party derives other vectors, and the other one cheats so that C9 passes. A first run shows by how much its
/// list must move, and in the second run the six blinds that are dealt to it move by as much.
#[test]
fn no_share_is_loaded_beside_a_new_party_with_other_vectors() {
    let mut gap = Vec::new();
    let measure = |round: usize, sent: &mut [Sent]| {
        if round == 4 {
            let six = [0, 1, 2, 3].map(|place| read_values::<Fp>(&sent[place].as_ref().unwrap()[..33]));
            gap.extend((0..6).map(|l| six[2][l] + six[2][l] - six[0][l] - six[1][l] - six[3][l]));
        }
    };
    assert_eq!(moved(Some(2), measure), Err((4, 4, Abort::DegreeModP)));
    let fitted = |round: usize, sent: &mut [Sent]| {
        if round == 2 {
            let message = sent[0].as_mut().unwrap();
            let at = message.len() - 36_197;
            let mut values = read_values::<Fp>(&message[at..at + 32_456]);
            (0..6).for_each(|l| values[5_895 + l] = values[5_895 + l] + gap[l]);
            message[at..at + 32_456].copy_from_slice(&write_values(&values));
        }
    };
    assert_eq!(moved(Some(2), fitted), Err((10, 0, Abort::Echo)));
    assert_eq!(moved(None, |_, _| ()), Ok(()));
}

/// In key generation the pads of such a party do not cancel, so the first openings of the program are noise.
#[test]
fn key_generation_opens_noise_beside_a_party_with_other_vectors() {
    let opened = |other: Option<usize>| {
        let ((identities, on), mut crs) = (committee(2, 2, 0), Crs::new());
        crs.prepare_keygen(&on).unwrap();
        let (coordinator, task) = Keygen::<Plain>::coordinator(&on).unwrap();
        let start = |identity| Keygen::<Plain>::party(&crs, identity, &on, &task, [1; 64]).unwrap();
        let parties = Vec::from_iter(identities.iter().map(|identity| steps(start(identity), &crs)));
        let mut sums = Vec::new();
        let keep = |round: usize, sent: &mut [Sent]| {
            if round == 4 {
                let rest = [0, 1].map(|place| read_values::<Fp>(&sent[place].as_ref().unwrap()[66..]));
                sums.extend(rest[0].iter().zip(&rest[1]).map(|(&x, &y)| x + y));
            }
        };
        assert_eq!(play((coordinator, &crs), parties, (4, other), keep).is_ok(), other.is_none());
        sums
    };
    let (honest, beside) = (opened(None), opened(Some(1)));
    assert!(honest.len() > 1_000 && honest.len() == beside.len());
    assert!(honest.iter().zip(&beside).all(|(x, y)| x != y));
}

//! Rime's key generation: honest runs, and a planted key after one copy of a dealer.
//!
//! The words are those of the specification's sections 4, 5 and 8. The key is a sum of pieces, and the image of a piece is
//! its part of t. A dealer sends its images under a pad in round 3, and the opening of the pad in round 4. Where sessions
//! are bound, that opening lies under one gate, a string from a pair's secret and the view, for each party above the
//! dealer. Each party at last signs a box, which holds its secrets under its own seed. The key check refuses a key
//! whose pieces are too long, which happens by chance.
use crate::algebra::{forge, minus};
use crate::{Forgery, source};
use mldsa::encode::{pack, unpack};
use mldsa::ring::{add_assign, from_signed};
use mldsa::sample::expand_a;
use mldsa::{Poly, Set, Xof};
use rime::{KeyGen, Next, Relay, Signer, Suite};

const SIGNATURE: usize = 4627;
const IMAGE: usize = 4416;

/// The seed of party i, from 1.
pub fn seed(i: usize) -> [u8; 32] {
    source("rime seed", i, 0)
}

/// The description of a group in the masked form.
pub fn description(t: usize, n: usize, bound: bool) -> Vec<u8> {
    let keys: Vec<_> = (1..=n).map(|i| rime::identity_key(&seed(i)).unwrap()).collect();
    rime::describe(Suite::Masked65, bound, t as u8, b"resets", &keys)
}

/// A process of party i that starts on its numbered draw and takes these replies. It gives the last message.
fn process(d: &[u8], i: usize, draw: u64, replies: &[&Vec<Vec<u8>>]) -> Option<Vec<u8>> {
    let (mut run, mut message) = KeyGen::start(&seed(i), d, &source("rime run", i, draw)).ok()?;
    for r in replies {
        match run.reply(&r[i - 1]).ok()? {
            Next::Round(next, m) => (run, message) = (*next, m),
            Next::Certified(m) => return Some(m),
        }
    }
    Some(message)
}

/// A coordinator that took these rounds of messages, and its last replies.
fn relay(d: &[u8], rounds: &[&Vec<Vec<u8>>]) -> (Relay, Vec<Vec<u8>>) {
    let (mut relay, mut replies) = (Relay::new(d).unwrap(), Vec::new());
    for messages in rounds {
        replies = relay.round(messages).unwrap();
    }
    (relay, replies)
}

/// Honest key generation, again until the key check passes. It gives the recovery data.
pub fn keygen(t: usize, n: usize, bound: bool) -> Vec<u8> {
    let d = description(t, n, bound);
    for draw in 0.. {
        let (mut coordinator, mut replies) = (Relay::new(&d).unwrap(), Vec::new());
        loop {
            let seen: Vec<_> = replies.iter().collect();
            let Some(messages) = (1..=n).map(|i| process(&d, i, draw, &seen)).collect::<Option<Vec<_>>>()
            else {
                break;
            };
            if replies.len() == 4 {
                return coordinator.finish(&messages).unwrap();
            }
            replies.push(coordinator.round(&messages).unwrap());
        }
    }
    unreachable!()
}

/// The framed hash of the specification.
fn framed(head: &str, parts: &[&[u8]], len: usize) -> Vec<u8> {
    let mut input = head.as_bytes().to_vec();
    input.resize(64, 0);
    for p in parts {
        input.extend_from_slice(&(p.len() as u64).to_le_bytes());
        input.extend_from_slice(p);
    }
    let mut out = vec![0; len];
    Xof::shake256().with(&input).finish().squeeze(&mut out);
    out
}
fn view(last: &[u8], round: u16, entries: &[&[u8]]) -> Vec<u8> {
    let digests: Vec<u8> = entries.iter().flat_map(|e| framed("rime/keygen/entry", &[e], 64)).collect();
    framed("rime/keygen/view", &[last, &round.to_le_bytes(), &digests, &[]], 64)
}
fn xor(a: &mut [u8], b: &[u8]) {
    a.iter_mut().zip(b).for_each(|(x, y)| *x ^= y);
}

/// 3 of 4. Parties 2 and 3 are corrupt and alone hold the piece of the set {1, 4}, which party 2 deals. Party 1 deals
/// the one piece that they lack, and party 4 is honest and runs once. A copy of party 1 after round 3 opens its images
/// on a side branch. Party 2 then sends the image that makes the sum a key of its choice. Without the copy it lacks one
/// image. The result is a forgery under a key that both honest parties certify and recover.
/// Where sessions are bound, the copy's opening lies under a gate of party 4, so the play needs a copy of party 4 too.
pub fn planted_key(bound: bool, copied: &[usize]) -> Option<Forgery> {
    let d = description(3, 4, bound);
    (0..20).find_map(|draw| plant(&d, draw, bound, copied)).expect("a run whose key check passes")
}

/// The gate that party l lists for dealer j in round 4, after its own opening if it deals.
fn gate(entries: &[Vec<u8>], l: usize, j: usize) -> &[u8] {
    &entries[l - 1][48 * (usize::from(l <= 3) + j - 1)..][..48]
}
/// x with the gates for dealer j of these parties.
fn gated(x: &[u8], entries: &[Vec<u8>], j: usize, parties: std::ops::Range<usize>) -> Vec<u8> {
    let mut out = x[..48].to_vec();
    parties.for_each(|l| xor(&mut out, gate(entries, l, j)));
    out
}

/// None if an honest party refuses.
fn plant(d: &[u8], draw: u64, bound: bool, copied: &[usize]) -> Option<Option<Forgery>> {
    let all = |seen: &[&Vec<Vec<u8>>]| (1..=4).map(|i| process(d, i, draw, seen)).collect::<Option<Vec<_>>>();
    let m1 = all(&[])?;
    let r1 = relay(d, &[&m1]).1;
    let m2 = all(&[&r1])?;
    let r2 = relay(d, &[&m1, &m2]).1;
    let mut m3 = all(&[&r1, &r2])?;

    let pid = rime::description_id(d);
    let view1 = view(&pid, 1, &m1.iter().map(|m| &m[..]).collect::<Vec<_>>());
    let second: Vec<&[u8]> = m2.iter().map(|m| &m[..m.len() - SIGNATURE]).collect();
    let view2 = view(&view1, 2, &second);
    let coins: Vec<u8> = second.iter().flat_map(|e| e[e.len() - 32..].to_vec()).collect();
    let toss = framed("rime/masked-65/dkg/rho", &[&view1, &coins], 96);
    // Party i sends a tag for each party above it, its key identifiers, and the hidden images of its 4 - i pieces.
    let ids = |i: usize| 64 * (4 - i)..64 * (4 - i) + 64 * (5 - i);
    let hidden = |i: usize| ids(i).end..ids(i).end + 64 * (4 - i).min(1) + IMAGE * (4 - i);

    // The side branch reaches the copies and the corrupt parties alone. Party 4 runs here to give the gates that the
    // corrupt parties share with it, and its gate for party 1 is read only if it is copied.
    let side = all(&[&r1, &r2, &relay(d, &[&m1, &m2, &m3]).1])?;
    let end = if bound { 5 } else { 0 };
    let openings: Vec<_> = (1..=3).map(|i| gated(&side[i - 1], &side, i, i + 1..end)).collect();
    let seen = gated(&side[0], &side, 1, 2..if copied.contains(&4) { end } else { end.min(4) });
    let copied = copied.contains(&1) && seen == openings[0];
    let mut images = Vec::new();
    for i in 1..=3 {
        let mut x = m3[i - 1][hidden(i)].to_vec();
        let index = (i as u16).to_le_bytes();
        let pad = framed("rime/masked-65/dkg/image", &[&view2, &index, &openings[i - 1]], x.len());
        xor(&mut x, &pad);
        images.extend(x[64..].chunks(IMAGE).map(<[u8]>::to_vec));
    }
    // The images are those of {2, 3}, {2, 4}, {3, 4}, {1, 3}, {1, 4} and {1, 2}.
    let small =
        |k: u64| -> Poly { source::<256>("own key", 0, k).map(|b| from_signed(i32::from(b % 9) - 4)) };
    let own: [Poly; 5] = std::array::from_fn(|k| small(k as u64));
    let (mut target, mut bytes) = ([[0; 256]; 6], vec![0; IMAGE]);
    expand_a(Set::MlDsa65, toss[..32].try_into().unwrap()).times(&own, &mut target);
    for k in 0..6 {
        add_assign(&mut target[k], &small(5 + k as u64));
        for piece in [0, 1, 2, 3, 5] {
            if copied || piece != 0 {
                target[k] = minus(&target[k], &unpack(&images[piece], 736 * k, 23));
            }
        }
        pack(&target[k], 23, &mut bytes, 736 * k);
    }
    let at = hidden(2).end - IMAGE;
    xor(&mut m3[1][at..at + IMAGE], &images[4]);
    xor(&mut m3[1][at..at + IMAGE], &bytes);
    images[4] = bytes;

    // The true branch. The honest parties 1 and 4 run on, and the corrupt ones certify empty boxes.
    let r3 = relay(d, &[&m1, &m2, &m3]).1;
    let honest = |i: usize, seen: &[&Vec<Vec<u8>>]| process(d, i, draw, seen);
    let seen = [&r1, &r2, &r3];
    let mut m4 = vec![honest(1, &seen)?, openings[1].clone(), honest(3, &seen)?, honest(4, &seen)?];
    if bound {
        // Party 2 knows its gate for party 1 from their pair's secret. It is formed here from party 1's entry.
        let mut own = gated(&m4[0], &m4, 1, 3..5);
        xor(&mut own, &openings[0]);
        m4[1] = [gated(&openings[1], &m4, 2, 3..5), own].concat();
    }
    let (coordinator, r4) = relay(d, &[&m1, &m2, &m3, &m4]);
    let seen = [&r1, &r2, &r3, &r4];
    let (first, last) = (honest(1, &seen)?, honest(4, &seen)?);
    let view3 = view(&view2, 3, &(1..=4).map(|i| &m3[i - 1][..hidden(i).end]).collect::<Vec<_>>());
    let view4 = view(&view3, 4, &m4.iter().map(|m| &m[..]).collect::<Vec<_>>());
    let mut public = toss.clone();
    (1..=4).for_each(|i| public.extend_from_slice(&m3[i - 1][ids(i)]));
    [5, 3, 0, 4, 1, 2].iter().for_each(|&piece| public.extend_from_slice(&images[piece]));
    let gid = framed("rime/keygen/group", &[&pid, &view4, &framed("rime/keygen/public", &[&public], 64)], 64);
    let certify = |i: usize| {
        let (set, boxed) = (Set::MlDsa87, vec![0; first.len() - SIGNATURE]);
        let (mut pk, mut sk, mut sig) = (vec![0; set.pk_len()], vec![0; set.sk_len()], vec![0; SIGNATURE]);
        let identity = framed("rime/keygen/identity", &[&seed(i)], 32);
        let message = framed("rime/keygen/certify", &[&gid, &(i as u16).to_le_bytes(), &boxed], 64);
        assert!(mldsa::keygen(set, identity[..].try_into().unwrap(), &mut pk, &mut sk));
        assert!(mldsa::sign(set, &sk, b"rime/keygen/certify", &message, &[0; 32], &mut sig));
        [boxed, sig].concat()
    };
    let data = coordinator.finish(&[first.clone(), certify(2), certify(3), last]).unwrap();
    Signer::recover(&seed(4), d, &data).ok()?;
    Some(forge(Signer::recover(&seed(1), d, &data).ok()?.group().public_key(), &own))
}

//! What the proofs take as given of the calls in ext, tested against the rules of chain-core.

use super::{Draw, Outcome, compare, planted, same};
use crate::ext::{self, Checks, Keys, Spread};
use bytes::Bytes;
use chain_core::{SIGNATURE, committee::quorum, list, vote::message};
use chain_scheme::{List, Plain, Signature, mocks::parties};
use commonware_parallel::Sequential;
use commonware_utils::test_rng;

fn keys() -> Outcome {
    let mut draw = Draw(22);
    for n in [4, 7] {
        let fixture = parties::<Plain, _>(&mut test_rng(), b"chain", n as u32).0;
        let (party, t) = (&fixture.verifier, quorum(n));
        let (committee, domain, checks) =
            (party.voters().committee(), party.voters().domain(), Spread(party, &Sequential));
        assert!(Keys::sign(party, b"body").is_none());
        let stock = |i: usize, body: &[u8], signature: &[u8]| {
            let key = committee.members().get(i + planted(80));
            key.is_some_and(|m| chain_core::ext::verify(&m.key, &message(domain, i, body), signature))
        };
        let bodies: Vec<Vec<u8>> = (0..3).map(|k| vec![k; 9]).collect();
        let signed: Vec<Vec<Signature>> = bodies
            .iter()
            .map(|b| fixture.schemes.iter().map(|p| Keys::sign(p, b).unwrap()).collect())
            .collect();
        for _ in 0..40 {
            let (i, k) = (draw.below(n), draw.below(3));
            let good = signed[k][i].as_ref();
            assert!(good.len() == SIGNATURE);
            let signature = if draw.one_in(3) { draw.spoil(good) } else { good.to_vec() };
            let (member, body) = (draw.pick(&[i, i, i, 0, n, n + 9]), &bodies[draw.pick(&[k, k, k, 0])]);
            same("verify", stock(member, body, &signature), Keys::verify(party, member, body, &signature))?;
            // Each member signs one of the bodies, and some are silent.
            let mixed = draw.one_in(3);
            let chosen: Vec<usize> = (0..n).map(|_| if mixed { draw.below(3) } else { k }).collect();
            let held: Vec<_> =
                (0..n).map(|i| (!draw.one_in(4)).then(|| signed[chosen[i]][i].clone())).collect();
            let who: Vec<usize> = (0..n).filter(|i| held[*i].is_some()).take(t).collect();
            let parts = who.iter().flat_map(|i| held[*i].as_ref().unwrap().as_ref().to_vec());
            let encoded: Vec<u8> = list::encode_head(n, &who).unwrap().into_iter().chain(parts).collect();
            let made = Keys::list(party, &held).map(|list| list.bytes().to_vec());
            same("list", (who.len() + planted(81) == t).then(|| encoded.clone()), made)?;
            let bytes = if draw.one_in(3) { draw.spoil(&encoded) } else { encoded };
            for count in [0, who.len(), t, n, n + 1] {
                let verdict = list::check(committee, domain, &bodies[k], count, &bytes);
                same("count", verdict || planted(82) == 1, checks.count(&bodies[k], count, &bytes))?;
            }
            let Some(list) = List::new(Bytes::from(bytes)) else { continue };
            let verdict = list::check(committee, domain, &bodies[k], t, list.bytes());
            same("quorum", verdict, checks.quorum(&bodies[k], &list))?;
            let Some(who) = list::signers(n, t, list.bytes()) else { continue };
            let asked: Vec<_> =
                who.iter().map(|i| bodies[if draw.one_in(9) { 0 } else { chosen[*i] }].clone()).collect();
            let each =
                (planted(83)..t).all(|j| stock(who[j], &asked[j], list::signature(n, list.bytes(), j)));
            same("each", each, checks.each(&who, &asked, &list))?;
        }
    }
    Ok(())
}

#[test]
fn keys_and_checks_give_the_verdicts_of_lists() {
    compare(&[80, 81, 82, 83], keys);
}

#[test]
fn the_cut_of_lists_returns_on_any_bytes() {
    let mut draw = Draw(23);
    for n in [1, 2, 4, 9, 128, 1024] {
        let (mut frames, mut shapes) = ([0; 2], [0; 2]);
        let set = |bytes: &[u8]| (0..n).filter(|i| bytes[3 + i / 8] >> (i % 8) & 1 == 1).count();
        for _ in 0..400 {
            // About a quorum of signers, and a length near that of their list.
            let (count, from) = ((quorum(n) + draw.below(3) - 1).min(n), draw.below(n - quorum(n) + 1));
            let who: Vec<usize> = (0..n).filter(|i| (i + from) % n < count).collect();
            let head = [vec![draw.word() as u8], list::encode_head(n, &who).unwrap()].concat();
            let head = if draw.one_in(4) { draw.spoil(&head) } else { head };
            let short = draw.pick(&[0, 0, 1, head.len(), head.len() + 1, SIGNATURE]);
            let mut bytes = head.clone();
            bytes.resize((head.len() + count * SIGNATURE + draw.below(7)).saturating_sub(short), 0);
            let frame = ext::frame(n, &bytes);
            assert!(frame.as_ref().is_none_or(|f| f.len() + set(&bytes) * SIGNATURE == bytes.len()));
            frames[usize::from(frame.is_some())] += 1;
            let frame = frame.unwrap_or(head);
            let shape = ext::shape(n, &frame);
            assert!(shape.as_ref().is_none_or(|shape| shape.signers.len() == set(&frame)));
            shapes[usize::from(shape.is_some())] += 1;
        }
        assert!(frames.iter().chain(&shapes).all(|count| *count > 40), "{n}: {frames:?} {shapes:?}");
    }
    for _ in 0..5000 {
        let (n, len) = (draw.pick(&[1, 2, 4, 9, 128, 1024]), draw.below(24));
        let mut bytes = draw.bytes(len);
        bytes.iter_mut().skip(1).zip((n as u16).to_be_bytes()).for_each(|(byte, size)| *byte = size);
        assert!(ext::frame(n, &bytes).is_none());
        assert!(ext::shape(n, &bytes).is_none_or(|shape| shape.signers.len() <= n));
    }
}

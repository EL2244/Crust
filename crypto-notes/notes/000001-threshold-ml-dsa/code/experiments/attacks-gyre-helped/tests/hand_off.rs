//! The rules of the hand-off (specification, section 9), one at a time. In each play the coordinator is corrupt and gets
//! two challenges on one nonce, or one challenge on a nonce that it knows, from rounds 1 and 2 on one approved
//! message. All steps are real: key generation, the batch with its check, the hand-off and signing.
#[path = "support/handoff.rs"]
mod handoff;
use attacks_gyre_helped::algebra::from_two;
use attacks_gyre_helped::judge::{NO_KEY, key, report};
use attacks_gyre_helped::world::{Keys, request};
use gyre_helped::field::{add, inverse, mul, sub};
use gyre_helped::hand_off::{Handed, Request, SHOWN_LANE, width};
use gyre_helped::key::N1;
use gyre_helped::keygen::Committee;
use gyre_helped::pack::{lane, point, weights};
use gyre_helped::sign::Signer;
use handoff::{Passed, Sent, batch, gather, nothing, respond, send, take};
use mldsa::Poly;

/// A challenge and a response, or the same linear combination of several.
type Answer = (Poly, Vec<u32>);

fn setting_a(t: usize, n: usize, k: usize) -> Keys {
    Keys::generate(&Committee::setting_a(n, t, k, k).unwrap(), "hand-off")
}

/// The verdict on two answers that hold the same unknown value.
fn verdict(keys: &Keys, a: &Answer, b: &Answer) -> String {
    from_two(&a.1, &a.0, &b.1, &b.0).map_or(NO_KEY, |s1| key(keys.public.pk(), &s1)).into()
}

fn outcome(result: Result<String, String>) -> String {
    result.unwrap_or_else(|refusal| refusal)
}

/// x a + y b.
fn join(x: u32, a: &Answer, y: u32, b: &Answer) -> Answer {
    let both = |u: u32, v: u32| add(mul(x, u), mul(y, v));
    (std::array::from_fn(|p| both(a.0[p], b.0[p])), (0..N1).map(|c| both(a.1[c], b.1[c])).collect())
}

/// A hand-off in which the honest senders are asked first, and other gives the messages of the rest.
fn hand(
    keys: &Keys,
    passed: &mut Passed,
    signers: &mut [Signer],
    request: &Request,
    asked: &[u32],
    other: impl Fn(&Passed, u32) -> Sent,
) -> Result<Handed, String> {
    let public = &keys.public;
    let mut sent = Vec::new();
    for &a in &request.senders {
        sent.push(if asked.contains(&a) { passed.honest(public, request, a)? } else { other(passed, a) });
    }
    let handed = gather(public, &passed.rid, &passed.shown_of(public, request), request, &sent);
    take(public, &handed, signers)?;
    Ok(handed)
}

/// One group is handed off twice by all of two lists of senders. Corrupt helpers send both times. The second attempt
/// gets a false digit of E, and so another challenge.
fn two_labels(t: usize, n: usize, corrupt: &[usize], lists: [&[u32]; 2]) -> Result<String, String> {
    let keys = setting_a(t, n, 1);
    let (mut passed, mut signers) = (batch(&keys, corrupt, 1), keys.signers());
    let mut answers = Vec::new();
    for list in lists {
        let request = request(&mut signers, 0, &[1, 2], 1, list);
        let honest: Vec<u32> = list.iter().copied().filter(|&a| !corrupt.contains(&(a as usize))).collect();
        let other = |p: &Passed, a: u32| p.corrupt(&keys, &request, a);
        let handed = hand(&keys, &mut passed, &mut signers, &request, &honest, other)?;
        answers.push(respond(&keys.public, &handed, (0, 0), &mut signers, !answers.is_empty())?);
    }
    Ok(verdict(&keys, &answers[0], &answers[1]))
}

/// More than (M + h) / 2 helpers send. Else two lists share no honest sender.
#[test]
fn too_few_senders() {
    let apart = two_labels(2, 6, &[], [&[0, 1, 2], &[3, 4, 5]]);
    report("2 of 6, nobody corrupt, two lists of three", &outcome(apart), "refused by sender 0 (Rule)");
    let beside = two_labels(2, 5, &[0], [&[1, 2, 0], &[3, 4, 0]]);
    report("2 of 5, two lists of three through party 0", &outcome(beside), "refused by sender 1 (Rule)");
}

/// A sender marks a group as spent.
#[test]
fn a_group_sent_twice() {
    let twice = two_labels(2, 3, &[], [&[0, 1, 2], &[0, 1, 2]]);
    report("2 of 3, nobody corrupt, one list twice", &outcome(twice), "refused by sender 0 (Rule)");
}

/// A signer tests the MACs of all senders. At 2 of 8 with two lanes and nobody corrupt, each request names five
/// senders, of which four are asked. The missing one adds one unknown u to each value, at its weight L_s in lane s, so
/// L_1 psi_0 - L_0 psi_1 is free of u. It reads the two nonces in the ratio L_1 / L_0, which is the product of
/// (x + 1) / x over the places x of the four. The places 2, 3, 4, 5 and 1, 6, 7, 8 both give 3.
fn missing_sender(asked: [[u32; 4]; 2]) -> Result<String, String> {
    let keys = setting_a(2, 8, 2);
    let (mut passed, mut signers) = (batch(&keys, &[], 1), keys.signers());
    let mut answers = Vec::new();
    for i in 0..2 {
        let named = [&asked[i][..], &asked[1 - i][..1]].concat();
        let request = request(&mut signers, 0, &[1, 2], 2, &named);
        let handed = hand(&keys, &mut passed, &mut signers, &request, &asked[i], |_, _| nothing(&request))?;
        let first = respond(&keys.public, &handed, (0, 0), &mut signers, false)?;
        let second = respond(&keys.public, &handed, (0, 1), &mut signers, false)?;
        let w = weights(&Vec::from_iter(named.iter().map(|&a| point(a as usize))), &[lane(0), lane(1)]);
        answers.push(join(mul(w[1][4], inverse(w[0][4])), &first, sub(0, 1), &second));
    }
    Ok(verdict(&keys, &answers[0], &answers[1]))
}

#[test]
fn a_missing_sender() {
    let refused = "refused by signer 1 (Echo)";
    report(
        "places 2 to 5, then 1 and 6 to 8",
        &outcome(missing_sender([[1, 2, 3, 4], [0, 5, 6, 7]])),
        refused,
    );
    report("places 1 to 4, then 5 to 8", &outcome(missing_sender([[0, 1, 2, 3], [4, 5, 6, 7]])), refused);
}

/// No group stands twice in a request. Else each signer holds two attempts with one name and one nonce. The second
/// gets a false digit of E, and so another challenge.
#[test]
fn a_group_named_twice() {
    let play = || {
        let keys = setting_a(2, 3, 1);
        let (mut passed, mut signers) = (batch(&keys, &[], 1), keys.signers());
        let request = Request { groups: vec![0, 0], ..request(&mut signers, 0, &[1, 2], 1, &[0, 1, 2]) };
        let handed = hand(&keys, &mut passed, &mut signers, &request, &[0, 1, 2], |_, _| unreachable!())?;
        let first = respond(&keys.public, &handed, (0, 0), &mut signers, false)?;
        Ok(verdict(&keys, &first, &respond(&keys.public, &handed, (1, 0), &mut signers, true)?))
    };
    report("2 of 3, nobody corrupt, groups 0 and 0", &outcome(play()), "refused by sender 0 (Rule)");
}

/// A signer strikes its nonce at the take. Else it takes the same bytes again.
#[test]
fn a_take_repeated() {
    let play = || {
        let keys = setting_a(2, 3, 1);
        let (mut passed, mut signers) = (batch(&keys, &[], 1), keys.signers());
        let request = request(&mut signers, 0, &[1, 2], 1, &[0, 1, 2]);
        let handed = hand(&keys, &mut passed, &mut signers, &request, &[0, 1, 2], |_, _| unreachable!())?;
        let first = respond(&keys.public, &handed, (0, 0), &mut signers, false)?;
        take(&keys.public, &handed, &mut signers)?;
        Ok(verdict(&keys, &first, &respond(&keys.public, &handed, (0, 0), &mut signers, true)?))
    };
    report("2 of 3, nobody corrupt, one take twice", &outcome(play()), "refused by signer 1 (Nonce)");
}

/// No sender stands twice. Else the MACs of the list 3, 3, 4, 4 cancel in their XOR, so that no helper has to send and
/// no batch has to exist. The crate inverts zero to zero, so all weights of this list are zero, and so is the nonce.
#[test]
fn senders_named_twice() {
    let play = || {
        let keys = setting_a(2, 5, 1);
        let mut signers = keys.signers();
        let request = request(&mut signers, 0, &[1, 2], 1, &[3, 3, 4, 4]);
        let handed = gather(&keys.public, &[0; 64], &[0; SHOWN_LANE], &request, &vec![nothing(&request); 4]);
        take(&keys.public, &handed, &mut signers)?;
        let answer = respond(&keys.public, &handed, (0, 0), &mut signers, false)?;
        Ok(verdict(&keys, &answer, &([0; 256], vec![0; N1])))
    };
    report("2 of 5, nobody corrupt, no batch", &outcome(play()), "refused by signer 1 (Rule)");
}

/// Senders lie among the helpers of the batch. Setting B at 2 of 3 with three helpers: helper 0 and holder 2, which is
/// party 5, are corrupt. Each request names both beside one honest helper a, and party 5 sends zeros under its pair
/// keys. The lane then holds L_a xi(a) + L_0 xi(0), and xi(a) lies on the line through the nonce and xi(0).
#[test]
fn a_holder_among_the_senders() {
    let play = || {
        let keys = Keys::generate(&Committee::setting_b(3, 2, 3, 1, 1, 1).unwrap(), "hand-off");
        let (mut passed, mut signers) = (batch(&keys, &[0], 1), keys.signers());
        let own = passed.points[0][0].xi.clone();
        let mut answers = Vec::new();
        for a in [1, 2] {
            let request = request(&mut signers, 0, &[0, 1], 1, &[a, 0, 5]);
            let other = |p: &Passed, b: u32| match b {
                0 => p.corrupt(&keys, &request, 0),
                _ => send(
                    &request,
                    &p.label(&keys.public, &request),
                    5,
                    keys.holders[2].holders(),
                    &[vec![0; width(2)]],
                ),
            };
            let handed = hand(&keys, &mut passed, &mut signers, &request, &[a], other)?;
            let answer = respond(&keys.public, &handed, (0, 0), &mut signers, false)?;
            let w = &weights(&[point(a as usize), point(0), point(5)], &[lane(0)])[0];
            let line = &weights(&[lane(0), point(0)], &[point(a as usize)])[0];
            let (of_nonce, of_own) = (mul(w[0], line[0]), add(mul(w[0], line[1]), w[1]));
            let by = inverse(of_nonce);
            answers.push(join(by, &answer, sub(0, mul(by, of_own)), &([0; 256], own.clone())));
        }
        Ok(verdict(&keys, &answers[0], &answers[1]))
    };
    report("2 of 3, one honest sender in each list", &outcome(play()), "refused by sender 1 (Rule)");
}

//! Signing with helpers, end to end and under attack: hand-offs, three rounds, locks and stock signatures. Each test
//! of a refusal sits beside a twin that passes, so that it cannot pass for the wrong reason.
mod common;
use common::*;
use gyre_helped::extension::F11;
use gyre_helped::field::{add, mul};
use gyre_helped::finish::{Session, unpack_mask};
use gyre_helped::hand_off::pack_digits;
use gyre_helped::hand_off::{Handed, Request, Sender, collect};
use gyre_helped::public_test::w1_of;
use gyre_helped::sign::{
    Signer, challenge, digits_of, draw, formatted, request_one, request_three, request_two, weight_of,
};
use gyre_helped::wire::Abort;
use harness::stock::assert_verifies;

const CONTEXT: &[u8] = b"ctx";
const MESSAGE: &[u8] = b"a message";

/// What one signature took.
#[derive(Debug)]
#[allow(dead_code)]
struct Signed {
    attempts: usize,
    handoff: Vec<usize>,
    bytes: Bytes,
}

/// Signs one message with signers s and senders h: batches of groups, until an attempt passes. Each signature goes
/// to the stock verifiers.
fn sign_one(dealt: &Dealt, s: &[u32], h: &[u32], label: &str, per_batch: usize) -> Signed {
    let approved = formatted(CONTEXT, MESSAGE).unwrap();
    let mut signers = dealt.signers();
    let mut attempts = 0;
    for b in 0..20 {
        let mut batch = prepare(dealt, &format!("{label}/batch/{b}"), per_batch);
        let mut senders = senders(dealt, &mut batch);
        for g in 0..per_batch as u32 {
            let req = request(dealt, &mut signers, &[g], s, h, label, (b * 100) as u64 + g as u64);
            let (handed, handoff) = hand_off(dealt, &batch, &mut senders, &mut signers, &req).unwrap();
            for lane in 0..dealt.shape.k {
                attempts += 1;
                match attempt(dealt, &handed, &mut signers, 0, lane, &approved) {
                    Ok((sig, bytes)) => {
                        assert_verifies(dealt.public.pk(), CONTEXT, MESSAGE, &sig);
                        return Signed { attempts, handoff, bytes };
                    }
                    Err(Abort::Failed) => {}
                    Err(e) => panic!("attempt {attempts} stopped: {e:?}"),
                }
            }
        }
    }
    panic!("no attempt passed in {attempts}");
}

/// The bytes of each message, from the sizes of the protocol: a list of n values takes 4 + ceil(23 n / 8) bytes.
fn list(n: usize) -> usize {
    4 + (23 * n).div_ceil(8)
}

fn check_bytes(done: &Signed, t: usize, groups: usize) {
    assert_eq!(done.handoff, vec![list(groups * (3764 + 11 * t)) + 32 * t]);
    assert_eq!(done.bytes.round1, list(308));
    assert_eq!(done.bytes.round2, list(2816));
    assert_eq!(done.bytes.round3, list(640 + 11 * t));
}

#[test]
fn three_of_five_signs() {
    let dealt = deal(Shape::a(3, 5, 1), "three of five");
    let done = sign_one(&dealt, &[4, 0, 2], &[0, 1, 2, 3, 4], "three of five", 6);
    check_bytes(&done, 3, 1);
    println!("3 of 5, k = 1: {done:?}");
}

#[test]
fn seven_of_thirteen_signs() {
    let dealt = deal(Shape::a(7, 13, 1), "seven of thirteen");
    let all: Vec<u32> = (0..13).collect();
    let done = sign_one(&dealt, &[12, 1, 3, 5, 7, 9, 11], &all, "seven of thirteen", 6);
    check_bytes(&done, 7, 1);
    println!("7 of 13, k = 1: {done:?}");
}

#[test]
fn nine_of_twenty_five_with_five_lanes_signs() {
    let dealt = deal(Shape::a(9, 25, 5), "nine of twenty-five");
    let all: Vec<u32> = (0..25).collect();
    let done = sign_one(&dealt, &[24, 0, 3, 6, 9, 12, 15, 18, 21], &all, "nine of twenty-five", 3);
    check_bytes(&done, 9, 1);
    println!("9 of 25, k = 5: {done:?}");
}

/// Setting B: 2 of 3 holders, and 7 helpers of which h = 1 may be corrupt, so that a hand-off needs 5 senders.
fn apart(k: usize) -> Shape {
    Shape { t: 2, n: 3, m: 7, h: 1, k, same: false }
}

#[test]
fn helpers_apart_from_holders_sign_with_five_of_seven_senders() {
    let dealt = deal(apart(2), "apart");
    let done = sign_one(&dealt, &[2, 0], &[6, 1, 3, 4, 5], "apart", 6);
    check_bytes(&done, 2, 1);
}

/// A batch with its senders and signers, for the attacks.
struct Fix {
    dealt: Dealt,
    batch: Batch,
    senders: Vec<Sender>,
    signers: Vec<Signer>,
    s: Vec<u32>,
    h: Vec<u32>,
    label: String,
    count: u64,
}

fn fix(shape: Shape, label: &str, groups: usize, s: &[u32], h: &[u32]) -> Fix {
    let dealt = deal(shape, label);
    let mut batch = prepare(&dealt, label, groups);
    let senders = senders(&dealt, &mut batch);
    let signers = dealt.signers();
    Fix { dealt, batch, senders, signers, s: s.to_vec(), h: h.to_vec(), label: label.into(), count: 0 }
}

impl Fix {
    fn request(&mut self, groups: &[u32], h: &[u32]) -> Request {
        self.count += 1;
        let s = self.s.clone();
        request(&self.dealt, &mut self.signers, groups, &s, h, &self.label, self.count)
    }

    fn hand(&mut self, groups: &[u32]) -> Handed {
        let req = self.request(groups, &self.h.clone());
        hand_off(&self.dealt, &self.batch, &mut self.senders, &mut self.signers, &req).unwrap().0
    }

    /// The senders' messages for a request, or the first refusal.
    fn replies(&mut self, req: &Request) -> Result<Vec<Vec<u8>>, Abort> {
        let bytes = req.encode();
        req.senders.iter().map(|&a| self.senders[a as usize].hand_off(&self.dealt.public, &bytes)).collect()
    }

    fn approved(&self) -> Vec<u8> {
        formatted(CONTEXT, MESSAGE).unwrap()
    }
}

/// How the coordinator claims an attempt.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Claim {
    Honest,
    FalseE,
    FalsePsi,
    HighE,
}

/// Runs an attempt on lane 0 of a hand-off with the given claims, up to the messages of round 3. None if the test
/// fails on the claims, after checking that the first refusal in round 3 is Failed.
fn claimed(fix: &mut Fix, handed: &Handed, claim: Claim) -> Option<(Session, Vec<Vec<u8>>)> {
    let approved = fix.approved();
    let public = &fix.dealt.public;
    let (mut session, one) = Session::open(public, handed, 0, 0, &approved).unwrap();
    let r1 = round(&mut fix.signers, &fix.s, |p| p.round1_among(public, &fix.s, &approved, &one)).unwrap();
    let mut e = session.sum_one(&r1).unwrap();
    if claim == Claim::FalseE {
        // Another lowest digit of E: another w1 and challenge.
        e[0] ^= 1;
    }
    if claim == Claim::HighE {
        // A bit above the five digits: the same w1 and challenge, and another element of E.
        e[0] = add(e[0], 1 << 20);
    }
    let two = session.claim_one(&e).unwrap();
    let r2 = round(&mut fix.signers, &fix.s, |p| p.round2(public, &two)).unwrap();
    let (mut psi, mut psi2) = session.sum_two(public, &r2).unwrap();
    if claim == Claim::FalsePsi {
        // Values in the middle of [0, q): the test passes on them for any key and challenge.
        psi = vec![4190208; 1280];
        psi2 = vec![4190208; 1536];
    }
    let (three, passes) = session.claim_two(public, &psi, &psi2).unwrap();
    let r3 = round(&mut fix.signers, &fix.s, |p| p.round3(public, &three));
    if passes {
        Some((session, r3.unwrap()))
    } else {
        assert_eq!(r3, Err(Abort::Failed));
        None
    }
}

// The mask opens only on true claims. On an honest attempt that passes, lock i reads g_i, the coordinator removes G,
// m is the lane's mask and the signature verifies. On a false E* (a changed digit, or a bit above the five digits that
// the signers read) or false psi* that passes the test, each lock reads wrong, m matches the mask at under
// one place on average, and no signature comes out. The test knows each private seed, so it knows each g_i.
#[test]
fn the_mask_opens_only_on_true_claims() {
    let mut fix = fix(Shape::a(3, 5, 1), "locks", 40, &[1, 3, 4], &[0, 1, 2, 3, 4]);
    let mut seen = Vec::new();
    for g in 0..40u32 {
        let claims = [Claim::Honest, Claim::FalseE, Claim::FalsePsi, Claim::HighE];
        let claim = claims.into_iter().find(|c| !seen.contains(c));
        let Some(claim) = claim else { break };
        let handed = fix.hand(&[g]);
        let Some((session, r3)) = claimed(&mut fix, &handed, claim) else { continue };
        seen.push(claim);
        let (masked, locks) = session.locks(&r3).unwrap();
        let chain = session.chain();
        let g_of: Vec<F11> = fix
            .s
            .iter()
            .map(|&j| draw(&fix.dealt.holder(j as usize).holders()[j as usize], &chain, j))
            .collect();
        let truth = &fix.batch.lanes[g as usize][0].m;
        let m = session.unlock(&r3).unwrap();
        let agree = (0..1280).filter(|&c| m[c] == truth[c]).count();
        let signed = session.finish(&fix.dealt.public, &r3);
        if claim == Claim::Honest {
            assert_eq!(locks, g_of);
            assert_eq!(&m, truth);
            assert_verifies(fix.dealt.public.pk(), CONTEXT, MESSAGE, &signed.unwrap());
        } else {
            for q in 0..3 {
                assert_ne!(locks[q], g_of[q], "{claim:?}: lock {q} opened");
            }
            assert!(agree < 10, "{claim:?}: {agree} of 1280 values of m are right");
            // Nor does the sum with G left in place.
            let plain = unpack_mask(&masked);
            let agree = (0..1280).filter(|&c| plain[c] == truth[c]).count();
            assert!(agree < 10, "{claim:?}: {agree} of 1280 values of the masked sum are right");
            assert!(signed.is_err_and(|e| e == Abort::Signature), "{claim:?}");
        }
    }
    assert_eq!(seen.len(), 4, "each kind of claim was run: {seen:?}");
}

// Each round of an attempt is answered once, and in order.
#[test]
fn each_round_is_answered_once() {
    let mut fix = fix(Shape::a(3, 5, 1), "once", 2, &[0, 1, 2], &[0, 1, 2, 3, 4]);
    let (approved, first) = (fix.approved(), fix.hand(&[0]));
    let second = fix.hand(&[1]);
    let public = &fix.dealt.public;
    let (mut session, one) = Session::open(public, &first, 0, 0, &approved).unwrap();
    let (_, other_one) = Session::open(public, &second, 0, 0, &approved).unwrap();
    let j = &mut fix.signers[0];
    // Round 2 and round 3 before round 1 are refused; round 1 passes once.
    let e_req = request_two(&first.label, 0, 0, &[0; 308]);
    assert_eq!(j.round2(public, &e_req), Err(Abort::Step));
    let psi_req = request_three(&first.label, 0, 0, &[0; 1280], &[0; 1536]);
    assert_eq!(j.round3(public, &psi_req), Err(Abort::Step));
    let r1 = round(&mut fix.signers, &fix.s, |p| p.round1_among(public, &fix.s, &approved, &one)).unwrap();
    assert_eq!(fix.signers[0].round1_among(public, &fix.s, &approved, &one), Err(Abort::Step));
    // Another attempt is held apart: its round 1 passes.
    assert!(fix.signers[0].round1_among(public, &fix.s, &approved, &other_one).is_ok());
    let two = session.round_two(&r1).unwrap();
    let r2 = round(&mut fix.signers, &fix.s, |p| p.round2(public, &two)).unwrap();
    assert_eq!(fix.signers[0].round2(public, &two), Err(Abort::Step));
    // Claims on which the test passes, so that the signers answer round 3 once.
    let (three, passes) = session.claim_two(public, &[4190208; 1280], &[4190208; 1536]).unwrap();
    assert!(passes);
    let _ = r2;
    let r3 = round(&mut fix.signers, &fix.s, |p| p.round3(public, &three));
    assert!(r3.is_ok());
    assert_eq!(fix.signers[0].round3(public, &three), Err(Abort::Step));
    assert_eq!(fix.signers[0].held(), 1, "the other attempt is still held");
}

// A signer takes M' from its caller and refuses a request that names another message; the attempt stays held.
#[test]
fn a_signer_signs_only_the_message_that_its_caller_approved() {
    let mut fix = fix(Shape::a(3, 5, 1), "approval", 1, &[0, 1, 2], &[0, 1, 2, 3, 4]);
    let (approved, handed) = (fix.approved(), fix.hand(&[0]));
    let other = formatted(CONTEXT, b"another message").unwrap();
    let public = &fix.dealt.public;
    let (_, named_other) = Session::open(public, &handed, 0, 0, &other).unwrap();
    assert_eq!(fix.signers[0].round1_among(public, &fix.s, &approved, &named_other), Err(Abort::Message));
    let (_, named) = Session::open(public, &handed, 0, 0, &approved).unwrap();
    assert!(fix.signers[0].round1_among(public, &fix.s, &approved, &named).is_ok());
}

// An approval names the signers too. Holder 0 holds one attempt with holder 1 and one with holder 2. On an approval
// for one set it refuses the attempt of the other, of a part and of a larger set, and both attempts stay held. The
// order of the approved signers is free.
#[test]
fn a_signer_signs_only_among_the_signers_that_its_caller_approved() {
    let mut fix = fix(Shape::a(2, 3, 1), "set", 2, &[0, 1], &[0, 1, 2]);
    let with_one = fix.hand(&[0]);
    fix.s = vec![2, 0];
    let (approved, with_two) = (fix.approved(), fix.hand(&[1]));
    let public = &fix.dealt.public;
    let [one, two] = [&with_one, &with_two].map(|h| Session::open(public, h, 0, 0, &approved).unwrap().1);
    let signer = &mut fix.signers[0];
    let refused: [(&[u32], &[u8]); 8] = [
        (&[0, 1], &two),
        (&[1, 0], &two),
        (&[2, 1], &two),
        (&[0, 2], &one),
        (&[0], &one),
        (&[0, 0], &one),
        (&[], &one),
        (&[0, 1, 2], &one),
    ];
    for (set, request) in refused {
        assert_eq!(signer.round1_among(public, set, &approved, request), Err(Abort::Message), "{set:?}");
    }
    assert!(signer.round1_among(public, &[0, 2], &approved, &two).is_ok());
    assert!(signer.round1_among(public, &[0, 1], &approved, &one).is_ok());
}

// The refusal reads the bytes, not the length: a message or a context of the approved length that differs in one bit
// is refused too.
#[test]
fn a_signer_refuses_another_message_of_the_same_length() {
    let mut fix = fix(Shape::a(3, 5, 1), "same length", 1, &[0, 1, 2], &[0, 1, 2, 3, 4]);
    let (approved, handed) = (fix.approved(), fix.hand(&[0]));
    let public = &fix.dealt.public;
    for at in [2, 2 + CONTEXT.len(), approved.len() - 1] {
        let (_, named_other) = Session::open(public, &handed, 0, 0, &flipped(&approved, at)).unwrap();
        assert_eq!(
            fix.signers[0].round1_among(public, &fix.s, &approved, &named_other),
            Err(Abort::Message),
            "byte {at}"
        );
    }
    // The twin: the approved message.
    let (_, named) = Session::open(public, &handed, 0, 0, &approved).unwrap();
    assert!(fix.signers[0].round1_among(public, &fix.s, &approved, &named).is_ok());
}

/// Changes one byte of a message.
fn flipped(bytes: &[u8], at: usize) -> Vec<u8> {
    let mut out = bytes.to_vec();
    out[at] ^= 1;
    out
}

// A signer refuses a hand-off whose MACs, rid, public part or nonce are wrong, and takes the true one once.
#[test]
fn a_signer_refuses_a_wrong_mac_label_or_nonce() {
    let mut fix = fix(Shape::a(3, 5, 1), "take", 5, &[0, 1, 2], &[0, 1, 2, 3, 4]);
    // One hand-off for each group, each with fresh nonces.
    let hand = |fix: &mut Fix, g: u32| {
        let req = fix.request(&[g], &fix.h.clone());
        let replies = fix.replies(&req).unwrap();
        let bytes = req.encode();
        let handed =
            collect(&fix.dealt.public, &fix.batch.rid, &shown_of(&fix.batch, &[g]), &bytes, &replies)
                .unwrap();
        (bytes.len(), handed.takes[0].clone())
    };
    // Each lie is refused, and strikes the nonce that it names: the true take that follows is refused too, so each
    // nonce admits one try at a MAC.
    for (g, what) in [(0, "MAC"), (1, "rid"), (2, "D mod 1024")] {
        let (len, take) = hand(&mut fix, g);
        let at = match what {
            "MAC" => take.len() - 1,
            "rid" => len,
            _ => len + 64 + 1,
        };
        let public = &fix.dealt.public;
        assert_eq!(fix.signers[0].take(public, &flipped(&take, at)), Err(Abort::Echo), "{what}");
        assert_eq!(fix.signers[0].take(public, &take), Err(Abort::Nonce), "{what}: the nonce is struck");
    }
    // The twin: the true take of a fresh hand-off is accepted once.
    let (_, take) = hand(&mut fix, 3);
    let public = &fix.dealt.public;
    assert_eq!(fix.signers[0].take(public, &take), Ok(1));
    assert_eq!(fix.signers[0].take(public, &take), Err(Abort::Nonce), "a used nonce");
    assert_eq!(fix.signers[3].take(public, &take), Err(Abort::Rule), "a holder outside S");
    // A nonce that the signer never gave out: the senders do not check nonces, the signer does.
    let mut stranger = fix.request(&[4], &fix.h.clone());
    stranger.nonces[0] = [9; 64];
    let replies = fix.replies(&stranger).unwrap();
    let bytes = stranger.encode();
    let handed =
        collect(&fix.dealt.public, &fix.batch.rid, &shown_of(&fix.batch, &[4]), &bytes, &replies).unwrap();
    assert_eq!(fix.signers[0].take(&fix.dealt.public, &handed.takes[0]), Err(Abort::Nonce));
    assert_eq!(fix.signers[1].take(&fix.dealt.public, &handed.takes[1]), Ok(1), "its twin at another signer");
}

// Sender lists: too few, a repeat, an index past m, a sender left out, and a signer told another list than the
// senders used. Setting B with 7 helpers needs at least 5 senders.
#[test]
fn wrong_sender_lists_are_refused() {
    let mut fix = fix(apart(1), "senders", 3, &[0, 2], &[0, 1, 2, 3, 4, 5]);
    let public_rules = |fix: &mut Fix, h: &[u32]| {
        let req = fix.request(&[0], h);
        let bytes = req.encode();
        let at_sender = fix.senders[h[0] as usize].hand_off(&fix.dealt.public, &bytes);
        let at_coordinator =
            collect(&fix.dealt.public, &fix.batch.rid, &shown_of(&fix.batch, &[0]), &bytes, &[]);
        (at_sender.err(), at_coordinator.err())
    };
    assert_eq!(public_rules(&mut fix, &[0, 1, 2, 3]), (Some(Abort::Rule), Some(Abort::Rule)), "four senders");
    assert_eq!(public_rules(&mut fix, &[0, 1, 2, 3, 3]), (Some(Abort::Rule), Some(Abort::Rule)), "a repeat");
    assert_eq!(
        public_rules(&mut fix, &[0, 1, 2, 3, 7]),
        (Some(Abort::Rule), Some(Abort::Rule)),
        "helper 7 of 7"
    );
    let five = fix.request(&[0], &[0, 1, 2, 3, 4]);
    assert_eq!(fix.senders[5].hand_off(&fix.dealt.public, &five.encode()), Err(Abort::Rule), "not a sender");
    // The senders use six; the coordinator tells signer 0 of five of them, with the XOR of their MACs.
    let six = fix.request(&[1], &[0, 1, 2, 3, 4, 5]);
    let replies = fix.replies(&six).unwrap();
    let mut told = six.clone();
    told.senders.pop();
    let mut take = told.encode();
    take.extend_from_slice(&fix.batch.rid);
    take.extend_from_slice(&shown_of(&fix.batch, &[1]));
    let mut mac = [0u8; 32];
    for reply in &replies[..5] {
        let own = &reply[reply.len() - 64..reply.len() - 32];
        for b in 0..32 {
            mac[b] ^= own[b];
        }
    }
    take.extend_from_slice(&mac);
    assert_eq!(fix.signers[0].take(&fix.dealt.public, &take), Err(Abort::Echo));
    // The twin: the list that the senders used, at signer 2. Signer 0's try struck its nonce, so its own true take
    // is refused.
    let bytes = six.encode();
    let handed =
        collect(&fix.dealt.public, &fix.batch.rid, &shown_of(&fix.batch, &[1]), &bytes, &replies).unwrap();
    assert_eq!(fix.signers[2].take(&fix.dealt.public, &handed.takes[1]), Ok(1));
    assert_eq!(fix.signers[0].take(&fix.dealt.public, &handed.takes[0]), Err(Abort::Nonce));
}

// A sender hands each group off once. A second label on the same group with other senders finds the shared senders
// refusing, so a signer never gets the MACs of all the senders it names. A group named twice in one request is
// refused too.
#[test]
fn a_group_is_handed_off_once() {
    let mut fix = fix(apart(1), "twice", 2, &[0, 1], &[0, 1, 2, 3, 4]);
    fix.hand(&[0]);
    let again = fix.request(&[0], &[2, 3, 4, 5, 6]);
    let bytes = again.encode();
    for a in [2, 3, 4] {
        assert_eq!(fix.senders[a].hand_off(&fix.dealt.public, &bytes), Err(Abort::Rule), "sender {a}");
    }
    let late: Vec<Vec<u8>> =
        [5, 6].iter().map(|&a| fix.senders[a].hand_off(&fix.dealt.public, &bytes).unwrap()).collect();
    let mut take = bytes.clone();
    take.extend_from_slice(&fix.batch.rid);
    take.extend_from_slice(&shown_of(&fix.batch, &[0]));
    let mut mac = [0u8; 32];
    for reply in &late {
        let own = &reply[reply.len() - 64..reply.len() - 32];
        for b in 0..32 {
            mac[b] ^= own[b];
        }
    }
    take.extend_from_slice(&mac);
    assert_eq!(fix.signers[0].take(&fix.dealt.public, &take), Err(Abort::Echo));
    let double = fix.request(&[1, 1], &[2, 3, 4, 5, 6]);
    assert_eq!(fix.senders[5].hand_off(&fix.dealt.public, &double.encode()), Err(Abort::Rule));
    // The twin: a fresh group with the same senders.
    let fresh = fix.request(&[1], &[2, 3, 4, 5, 6]);
    let replies = fix.replies(&fresh).unwrap();
    let bytes = fresh.encode();
    let handed =
        collect(&fix.dealt.public, &fix.batch.rid, &shown_of(&fix.batch, &[1]), &bytes, &replies).unwrap();
    assert_eq!(fix.signers[0].take(&fix.dealt.public, &handed.takes[0]), Ok(1));
}

// Requests that break the other rules: another number of signers, a signer past N, another level, a group past the
// batch, and an E* with a value above q. Each beside its twin.
#[test]
fn other_broken_rules_are_refused() {
    let mut fix = fix(Shape::a(3, 5, 1), "rules", 2, &[0, 1, 2], &[0, 1, 2, 3, 4]);
    let good = fix.request(&[0], &fix.h.clone());
    let sender =
        |fix: &mut Fix, req: &Request| fix.senders[0].hand_off(&fix.dealt.public, &req.encode()).err();
    let mut two = good.clone();
    two.signers.pop();
    two.nonces.pop();
    assert_eq!(sender(&mut fix, &two), Some(Abort::Rule));
    let mut past = good.clone();
    past.signers[2] = 5;
    assert_eq!(sender(&mut fix, &past), Some(Abort::Rule));
    let mut level = good.clone();
    level.level = 2;
    assert_eq!(sender(&mut fix, &level), Some(Abort::Rule));
    let mut group = good.clone();
    group.groups[0] = 2;
    assert_eq!(sender(&mut fix, &group), Some(Abort::Rule));
    // At 3 of 5 with h = 2, d = 2 and k' = 1, four senders meet 2|H'| > m + h but not |H'| > d + h + k' - 1.
    let mut four = good.clone();
    four.senders.pop();
    assert_eq!(sender(&mut fix, &four), Some(Abort::Rule));
    assert_eq!(sender(&mut fix, &good), None);
    // E* with a value above q: the list is no list of field elements.
    let mut fix2 = self::fix(Shape::a(3, 5, 1), "digits", 1, &[0, 1, 2], &[0, 1, 2, 3, 4]);
    let (approved, handed) = (fix2.approved(), fix2.hand(&[0]));
    let public = &fix2.dealt.public;
    let (_, one) = Session::open(public, &handed, 0, 0, &approved).unwrap();
    fix2.signers[0].round1_among(public, &fix2.s, &approved, &one).unwrap();
    let mut request = request_two(&handed.label, 0, 0, &[0; 308]);
    let at = request.len() - (23 * 308usize).div_ceil(8);
    let good = request.clone();
    for b in 0..3 {
        request[at + b] = 0xff;
    }
    assert_eq!(fix2.signers[0].round2(public, &request), Err(Abort::Malformed));
    assert!(fix2.signers[0].round2(public, &good).is_ok());
}

// A request with T places that names one signer twice names fewer than T signers: a sender, the coordinator and a
// signer each refuse it.
#[test]
fn a_request_that_names_a_signer_twice_is_refused() {
    let mut fix = fix(Shape::a(3, 5, 1), "signer twice", 1, &[0, 1, 2], &[0, 1, 2, 3, 4]);
    let good = fix.request(&[0], &fix.h.clone());
    let mut twice = good.clone();
    twice.signers[2] = twice.signers[1];
    twice.nonces[2] = twice.nonces[1];
    let (bytes, shown) = (twice.encode(), shown_of(&fix.batch, &[0]));
    assert_eq!(fix.senders[0].hand_off(&fix.dealt.public, &bytes), Err(Abort::Rule));
    // The twin: three distinct signers, whose hand-off goes through.
    let replies = fix.replies(&good).unwrap();
    let handed = collect(&fix.dealt.public, &fix.batch.rid, &shown, &good.encode(), &replies).unwrap();
    assert_eq!(collect(&fix.dealt.public, &fix.batch.rid, &shown, &bytes, &replies).err(), Some(Abort::Rule));
    let mut take = bytes.clone();
    take.extend_from_slice(&handed.takes[0][bytes.len()..]);
    assert_eq!(fix.signers[0].take(&fix.dealt.public, &take), Err(Abort::Rule));
    assert_eq!(fix.signers[0].take(&fix.dealt.public, &handed.takes[0]), Ok(1));
}

// A void lane gives no attempt: the signer holds the others, and neither it nor the coordinator starts the void one.
#[test]
fn void_lanes_are_dropped() {
    let dealt = deal(apart(2), "void");
    let mut batch = prepare(&dealt, "void", 2);
    for a in 0..7 {
        batch.groups[a][0].void[1] = true;
    }
    batch.shown[0] = gyre_helped::hand_off::shown(&batch.groups[0][0]);
    let mut senders = senders(&dealt, &mut batch);
    let mut signers = dealt.signers();
    let approved = formatted(CONTEXT, MESSAGE).unwrap();
    let h = [0, 1, 2, 3, 4];
    let req = request(&dealt, &mut signers, &[0], &[0, 1], &h, "void", 1);
    let (handed, _) = hand_off(&dealt, &batch, &mut senders, &mut signers, &req).unwrap();
    assert_eq!(signers[0].held(), 1);
    assert!(matches!(Session::open(&dealt.public, &handed, 0, 1, &approved), Err(Abort::Rule)));
    assert_eq!(
        signers[0].round1_among(
            &dealt.public,
            &[0, 1],
            &approved,
            &request_one(&handed.label, 0, 1, &approved)
        ),
        Err(Abort::Step)
    );
    assert!(
        signers[0]
            .round1_among(&dealt.public, &[0, 1], &approved, &request_one(&handed.label, 0, 0, &approved))
            .is_ok()
    );
    // The twin: a group with no void lane gives two attempts.
    let req = request(&dealt, &mut signers, &[1], &[0, 1], &h, "void", 2);
    hand_off(&dealt, &batch, &mut senders, &mut signers, &req).unwrap();
    assert_eq!(signers[0].held(), 3);
}

/// Cuts and extensions of a message: every length up to 64 and near the end, and a stride between.
fn cuts(len: usize) -> Vec<usize> {
    (0..len).filter(|&c| c < 64 || c + 64 > len || c % 97 == 0).collect()
}

// No malformed message makes a call panic: each cut of each message is refused, and so are extensions of a take, a
// sender's message and a reply of round 1. A flipped byte of a take is refused or read as another value.
#[test]
fn malformed_messages_are_refused_without_a_panic() {
    let mut fix = fix(Shape::a(3, 5, 1), "malformed", 8, &[0, 1, 2], &[0, 1, 2, 3, 4]);
    let approved = fix.approved();
    let req = fix.request(&[0], &fix.h.clone());
    let bytes = req.encode();
    let replies = fix.replies(&req).unwrap();
    let shown = shown_of(&fix.batch, &[0]);
    let handed = collect(&fix.dealt.public, &fix.batch.rid, &shown, &bytes, &replies).unwrap();
    let public = &fix.dealt.public;
    for c in cuts(bytes.len()) {
        assert_eq!(fix.senders[1].hand_off(public, &bytes[..c]), Err(Abort::Malformed));
        assert!(collect(public, &fix.batch.rid, &shown, &bytes[..c], &replies).is_err());
    }
    for c in cuts(replies[0].len()) {
        let mut bad = replies.clone();
        bad[0].truncate(c);
        assert_eq!(collect(public, &fix.batch.rid, &shown, &bytes, &bad).err(), Some(Abort::Malformed));
    }
    let mut longer = replies.clone();
    longer[4].push(0);
    assert_eq!(collect(public, &fix.batch.rid, &shown, &bytes, &longer).err(), Some(Abort::Malformed));
    assert_eq!(collect(public, &fix.batch.rid, &shown[1..], &bytes, &replies).err(), Some(Abort::Malformed));
    assert_eq!(collect(public, &fix.batch.rid, &shown, &bytes, &replies[..4]).err(), Some(Abort::Malformed));
    // A flag of 2 for a void lane, and D mod 1024 at 1024 or above, at the coordinator and at a signer.
    for (at, value) in [(0usize, 2u8), (2, 4)] {
        let mut bad = shown.clone();
        bad[at] = value;
        assert_eq!(collect(public, &fix.batch.rid, &bad, &bytes, &replies).err(), Some(Abort::Malformed));
        let mut take = handed.takes[0].clone();
        take[bytes.len() + 64 + at] = value;
        assert_eq!(fix.signers[0].take(public, &take), Err(Abort::Malformed));
    }
    let take = handed.takes[0].clone();
    // Each cut or flipped take is parsed whole before the nonce is looked up. The first that reaches the MACs strikes
    // signer 0's nonce, so later ones stop at the nonce, after their parsing; all must be refused without a panic.
    for c in cuts(take.len()) {
        assert!(fix.signers[0].take(public, &take[..c]).is_err());
        assert!(fix.signers[0].take(public, &flipped(&take, c)).is_err());
    }
    let mut extended = take.clone();
    extended.push(0);
    assert_eq!(fix.signers[0].take(public, &extended), Err(Abort::Malformed));
    // Tries that reached the MACs struck signer 0's nonce, so its true take is refused now; the rounds below run on
    // a fresh hand-off of another group.
    assert_eq!(fix.signers[0].take(public, &take), Err(Abort::Nonce));
    let req = fix.request(&[1], &fix.h.clone());
    let bytes = req.encode();
    let replies = fix.replies(&req).unwrap();
    let handed =
        collect(&fix.dealt.public, &fix.batch.rid, &shown_of(&fix.batch, &[1]), &bytes, &replies).unwrap();
    let public = &fix.dealt.public;
    for s in 0..3 {
        assert_eq!(fix.signers[s].take(public, &handed.takes[s]), Ok(1));
    }
    // The rounds: cuts of each request are refused and leave the attempt where it was.
    let (mut session, one) = Session::open(public, &handed, 0, 0, &approved).unwrap();
    for c in cuts(one.len()) {
        assert!(fix.signers[0].round1_among(public, &fix.s, &approved, &one[..c]).is_err());
    }
    let r1 = round(&mut fix.signers, &fix.s, |p| p.round1_among(public, &fix.s, &approved, &one)).unwrap();
    for c in cuts(r1[0].len()) {
        let mut bad = r1.clone();
        bad[1].truncate(c);
        assert_eq!(session.sum_one(&bad).err(), Some(Abort::Malformed));
    }
    assert_eq!(session.sum_one(&r1[..2]).err(), Some(Abort::Malformed));
    let mut longer = r1.clone();
    longer[0].push(0);
    assert_eq!(session.sum_one(&longer).err(), Some(Abort::Malformed));
    assert_eq!(session.claim_one(&[0; 307]).err(), Some(Abort::Malformed));
    let two = session.round_two(&r1).unwrap();
    for c in cuts(two.len()) {
        assert!(fix.signers[0].round2(public, &two[..c]).is_err());
    }
    let r2 = round(&mut fix.signers, &fix.s, |p| p.round2(public, &two)).unwrap();
    for c in cuts(r2[0].len()) {
        let mut bad = r2.clone();
        bad[2].truncate(c);
        assert_eq!(session.sum_two(public, &bad).err(), Some(Abort::Malformed));
    }
    let (three, _) = session.claim_two(public, &[4190208; 1280], &[4190208; 1536]).unwrap();
    for c in cuts(three.len()) {
        assert!(fix.signers[0].round3(public, &three[..c]).is_err());
    }
    let r3 = round(&mut fix.signers, &fix.s, |p| p.round3(public, &three)).unwrap();
    for c in cuts(r3[0].len()) {
        let mut bad = r3.clone();
        bad[0].truncate(c);
        assert_eq!(session.finish(public, &bad).err(), Some(Abort::Malformed));
    }
    // A value above q is refused.
    let mut high = r3.clone();
    for b in 0..3 {
        high[0][4 + b] = 0xff;
    }
    assert_eq!(session.locks(&high).err(), Some(Abort::Malformed));
    // Calls out of order at the coordinator are refused, not run on empty values.
    let (fresh, _) = Session::open(public, &handed, 0, 0, &approved).unwrap();
    assert_eq!(fresh.sum_two(public, &r2).err(), Some(Abort::Step));
    assert_eq!(fresh.finish(public, &r3).err(), Some(Abort::Step));
    assert!(matches!(Session::open(public, &handed, 1, 0, &approved), Err(Abort::Rule)));
    assert!(matches!(Session::open(public, &handed, 0, 1, &approved), Err(Abort::Rule)));
}

// Round 1 opens only if every signer answered on one message: pads keyed on M' cancel only then. With one signer on
// another message (which its own caller approved), the sum of round 1 is not E.
#[test]
fn round_one_opens_only_on_one_message() {
    let mut fix = fix(Shape::a(3, 5, 1), "one message", 2, &[0, 1, 2], &[0, 1, 2, 3, 4]);
    let approved = fix.approved();
    let other = formatted(CONTEXT, b"another message").unwrap();
    for g in 0..2u32 {
        let handed = fix.hand(&[g]);
        let public = &fix.dealt.public;
        let (session, one) = Session::open(public, &handed, 0, 0, &approved).unwrap();
        let (_, one_other) = Session::open(public, &handed, 0, 0, &other).unwrap();
        let mut r1 = Vec::new();
        for j in 0..3 {
            let (m, req) = if g == 1 && j == 2 { (&other, &one_other) } else { (&approved, &one) };
            r1.push(fix.signers[j].round1_among(public, &fix.s, m, req).unwrap());
        }
        let truth = pack_digits(&fix.batch.lanes[g as usize][0].e);
        let sum = session.sum_one(&r1).unwrap();
        if g == 0 {
            assert_eq!(sum, truth, "one message");
        } else {
            let agree = (0..308).filter(|&c| sum[c] == truth[c]).count();
            assert!(agree < 3, "two messages: {agree} of 308 values of E opened");
        }
    }
}

// Round 2 opens only if every signer got one E*: pads keyed on the chain of replies cancel only then. If one signer
// got another E*, the coordinator's sum is not xi + 8 sum_j c_j lambda_j s1_j, the mixed value that pads which ignore
// the reply would give away.
#[test]
fn round_two_opens_only_on_one_reply() {
    let mut fix = fix(Shape::a(3, 5, 1), "one reply", 2, &[0, 1, 2], &[0, 1, 2, 3, 4]);
    let approved = fix.approved();
    for g in 0..2u32 {
        let handed = fix.hand(&[g]);
        let public = &fix.dealt.public;
        let (mut session, one) = Session::open(public, &handed, 0, 0, &approved).unwrap();
        let r1 =
            round(&mut fix.signers, &fix.s, |p| p.round1_among(public, &fix.s, &approved, &one)).unwrap();
        let e = session.sum_one(&r1).unwrap();
        let mut other = e.clone();
        other[0] ^= 1;
        let two = session.claim_one(&e).unwrap();
        let two_other = request_two(&handed.label, g, 0, &other);
        let mut r2 = Vec::new();
        for j in 0..3 {
            let req = if g == 1 && j == 2 { &two_other } else { &two };
            r2.push(fix.signers[j].round2(public, req).unwrap());
        }
        let (psi, _) = session.sum_two(public, &r2).unwrap();
        // The value that the sum would be if the pads cancelled.
        let lane = &fix.batch.lanes[g as usize][0];
        let mut expect = lane.xi.clone();
        for j in 0..3 {
            let claim = if g == 1 && j == 2 { &other } else { &e };
            let w1 = w1_of(&handed.d_low[0][0], &digits_of(claim));
            let (_, c_hat) = challenge(&mldsa::hash::mu_internal(&public.stock().tr, &approved), &w1);
            let mut c = c_hat;
            mldsa::ring::intt(&mut c);
            let lambda = weight_of(&[0, 1, 2], j);
            for i in 0..5 {
                let mut part = [0u32; 256];
                part.copy_from_slice(&fix.dealt.s1_share(j)[256 * i..256 * i + 256]);
                let cs = mldsa::ring::multiply(&c, &part);
                for k in 0..256 {
                    expect[256 * i + k] = add(expect[256 * i + k], mul(8, mul(lambda, cs[k])));
                }
            }
        }
        let agree = (0..1280).filter(|&c| psi[c] == expect[c]).count();
        if g == 0 {
            assert_eq!(agree, 1280, "one reply");
        } else {
            assert!(agree < 3, "two replies: {agree} of 1280 values opened");
        }
    }
}

/// One party of setting A: a helper that is also a holder.
struct Party {
    sender: Sender,
    signer: Signer,
}

// The same run through the harness's meter, which carries each message and counts rounds and bytes: one round for the
// hand-off, whose last delivery to the signers is no round, and three online rounds for an attempt that passes (two
// for one that fails, since an honest coordinator stops on the test).
#[test]
fn the_meter_counts_rounds_and_bytes_at_three_of_five() {
    use harness::meter::{Meter, Phase, To, all};
    let dealt = deal(Shape::a(3, 5, 1), "meter");
    let public = &dealt.public;
    let mut batch = prepare(&dealt, "meter", 12);
    let senders = senders(&dealt, &mut batch);
    let mut parties: Vec<Party> =
        senders.into_iter().zip(dealt.signers()).map(|(sender, signer)| Party { sender, signer }).collect();
    let (s, h) = ([1usize, 2, 4], [0usize, 1, 2, 3, 4]);
    let m = formatted(CONTEXT, MESSAGE).unwrap();
    let mut meter = Meter::new(5);
    let (mut made, mut failed) = (0u64, 0u64);
    for g in 0..12u32 {
        meter.begin(Phase::Offline);
        let nonces = s
            .iter()
            .map(|&j| {
                parties[j].signer.nonce(&Tape::new("meter", 500 + g as u64 * 8 + j as u64).bytes()).unwrap()
            })
            .collect();
        let req = Request {
            groups: vec![g],
            signers: vec![1, 2, 4],
            nonces,
            level: 1,
            senders: vec![0, 1, 2, 3, 4],
        };
        let bytes = req.encode();
        let replies =
            all(meter.round(&h, &mut parties, To::All(&bytes), |_, p, b| p.sender.hand_off(public, b)))
                .unwrap();
        let shown = shown_of(&batch, &[g]);
        let handed = meter.coordinator(|| collect(public, &batch.rid, &shown, &bytes, &replies)).unwrap();
        let taken =
            meter.deliver(&s, &mut parties, To::Each(&handed.takes), |_, p, b| p.signer.take(public, b));
        assert!(taken.iter().all(|t| *t == Ok(1)));
        meter.begin(Phase::Online);
        made += 1;
        let (mut session, one) = Session::open(public, &handed, 0, 0, &m).unwrap();
        let r1 = all(meter.round(&s, &mut parties, To::All(&one), |_, p, b| {
            p.signer.round1_among(public, &[1, 2, 4], &m, b)
        }))
        .unwrap();
        let two = meter.coordinator(|| session.round_two(&r1)).unwrap();
        let r2 =
            all(meter.round(&s, &mut parties, To::All(&two), |_, p, b| p.signer.round2(public, b))).unwrap();
        let three = match meter.coordinator(|| session.round_three(public, &r2)) {
            Ok(three) => three,
            Err(Abort::Failed) => {
                failed += 1;
                continue;
            }
            Err(e) => panic!("{e:?}"),
        };
        let r3 = all(meter.round(&s, &mut parties, To::All(&three), |_, p, b| p.signer.round3(public, b)))
            .unwrap();
        let sig = meter.coordinator(|| session.finish(public, &r3)).unwrap();
        meter.attempts(made, made - failed);
        meter.signed_stock(public.pk(), CONTEXT, MESSAGE, &sig);
        let (offline, online) = (meter.of(Phase::Offline), meter.of(Phase::Online));
        assert_eq!(offline.rounds, made);
        assert_eq!(online.rounds, 2 * failed + 3);
        assert_eq!(offline.sent[0], made * list(3764 + 33) as u64 + made * 96);
        assert_eq!(online.sent[1], made * (list(308) + list(2816)) as u64 + list(640 + 33) as u64);
        assert_eq!(online.sent[0], 0, "party 0 is a helper here, not a signer");
        println!(
            "meter, 3 of 5: {made} attempts, {} offline bytes at a sender, {} online bytes at a signer",
            offline.sent[0], online.sent[1]
        );
        return;
    }
    panic!("no attempt passed in {made}");
}

// A sender refuses outputs of the circuit whose lengths do not fit the key's lanes, and a batch that ran under another
// key; the twin is a helper's batch as dealt.
#[test]
fn a_sender_refuses_outputs_of_other_lengths() {
    let dealt = deal(Shape::a(3, 5, 1), "lengths");
    let mut batch = prepare(&dealt, "lengths", 2);
    let mut groups = std::mem::take(&mut batch.groups);
    let mut short = groups.remove(0);
    short[1].xi.pop();
    assert!(
        Sender::from_parts(
            &dealt.public,
            dealt.helper(0),
            dealt.public.kid(),
            batch.rid,
            shape_of(&dealt.public),
            short
        )
        .is_none()
    );
    let mut wide = groups.remove(0);
    wide[0].d.push(vec![0; 1536]);
    assert!(
        Sender::from_parts(
            &dealt.public,
            dealt.helper(1),
            dealt.public.kid(),
            batch.rid,
            shape_of(&dealt.public),
            wide
        )
        .is_none()
    );
    // A batch that ran under another key is refused, beside its twin under this key.
    let other = groups.remove(0);
    let mut kid = dealt.public.kid();
    kid[0] ^= 1;
    assert!(
        Sender::from_parts(&dealt.public, dealt.helper(2), kid, batch.rid, shape_of(&dealt.public), other)
            .is_none()
    );
    // A batch run on a geometry with a lower h than the key's is refused too.
    let [m, h, k] = shape_of(&dealt.public);
    let lower = groups.remove(0);
    assert!(
        Sender::from_parts(
            &dealt.public,
            dealt.helper(4),
            dealt.public.kid(),
            batch.rid,
            [m, h - 1, k],
            lower
        )
        .is_none()
    );
    assert!(
        Sender::from_parts(
            &dealt.public,
            dealt.helper(3),
            dealt.public.kid(),
            batch.rid,
            shape_of(&dealt.public),
            groups.remove(0)
        )
        .is_some()
    );
}

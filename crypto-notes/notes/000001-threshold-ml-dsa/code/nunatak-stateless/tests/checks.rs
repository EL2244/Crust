//! Each check of a party inside a session, one at a time: an insider changes one message under a valid link, or lies
//! and keeps to its lie, and the honest party refuses for the reason that the specification gives, where the same
//! session with no lie ends with no refusal. The session is the first of the triple [0, 1, 2] on the plan with E = 3
//! exchanges, so the proofs go in reply 4, the verdicts in reply 5, the halves of the top masks in reply 6, and steps
//! 6, 7 and 8 in replies 7, 8 and 9.
mod common;

use common::{Approves, World};
use harness::seed::Seeds;
use nunatak_stateless::Abort;
use nunatak_stateless::adder::Role;
use nunatak_stateless::coordinator::Status;
use nunatak_stateless::keys::Keys;
use nunatak_stateless::link::{Fact, Kind, Reply, cookie, formatted};
use nunatak_stateless::party::{Lie, Party};
use nunatak_stateless::reference::{rounding_in_clear, sign_in_clear, verdict_in_clear};
use nunatak_stateless::sign;

/// Bytes of psi' (1536 values), of psi (1280 values) and of a tag in a message.
const PSI2: usize = 4416;
const PSI: usize = 3680;
const TAG: usize = 27;

/// A key, and a message on which attempt 0 of each of the first nonces has a chosen verdict.
struct Case {
    world: World,
    keys: [Keys; 4],
    message: Vec<u8>,
    nonces: u32,
}

/// What one session gave: every refusal, the facts that each party reported, and the signature.
#[derive(Debug, PartialEq)]
struct Outcome {
    refusals: Vec<(usize, Abort)>,
    facts: [Vec<Fact>; 3],
    signature: Option<Vec<u8>>,
}

/// The first message on which attempt (0, 0) passes (T1) and (T2) or not, and its nonce then passes (T3) or not.
fn case(low: bool, high: bool) -> Box<Case> {
    cases(&[(low, high)])
}

/// The same for attempt (nu, 0) of each nonce nu below the number of verdicts. A box spares the test's stack.
fn cases(verdicts: &[(bool, bool)]) -> Box<Case> {
    let world = World::generate(Seeds::Run(33));
    let keys = [0, 1, 2, 3].map(|i| Keys::decode(&world.stored[i]).unwrap());
    let nonces = verdicts.len() as u32;
    for i in 0..1000 {
        let message = format!("check {i}").into_bytes();
        let m = formatted(b"", &message).unwrap();
        if (0..nonces).all(|nu| verdict_in_clear(&keys, &m, nu, 0) == Some(verdicts[nu as usize])) {
            return Box::new(Case { world, keys, message, nonces });
        }
    }
    panic!("no message fits")
}

impl Case {
    /// Runs one session with a lie or none: for the nonces, or for attempt 0 of each on the true roundings.
    fn run(&mut self, kind: Kind, lie: Option<(usize, Lie)>) -> Outcome {
        let approved = formatted(b"", &self.message).unwrap();
        for i in 0..4 {
            self.world.parties[i] = Party::decode(&self.world.stored[i]).unwrap();
        }
        if let Some((party, lie)) = lie {
            self.world.parties[party].cheat(lie);
        }
        let live = self.nonces as usize;
        let mut c =
            common::coordinator(&self.world.pk, self.world.kd, &approved, 1, live, 0, 1, vec![[0, 1, 2]])
                .unwrap()
                .with_passes(1);
        if kind == Kind::Attempts {
            let mu = sign::mu(&self.keys[0].tr(), &approved);
            for nu in 0..self.nonces {
                let fact = Fact::Rounding(nu, rounding_in_clear(&self.keys, &approved, nu).unwrap());
                for e in [1usize, 2] {
                    c.file_cookie(
                        e,
                        fact.clone(),
                        cookie(&self.keys[e].cookie, &self.keys[e].kd, &mu, &fact),
                    );
                }
            }
        }
        let mut out = Outcome { refusals: Vec::new(), facts: Default::default(), signature: None };
        loop {
            let requests = c.requests();
            if requests.is_empty() || c.counts().sessions > 1 {
                break;
            }
            let mut replies = Vec::new();
            for (party, bytes) in requests {
                let reply = self.world.parties[party].answer_on(&bytes, &approved);
                match &reply {
                    Ok(r) => {
                        out.facts[party].extend(Reply::decode(r).unwrap().report.into_iter().map(|x| x.fact))
                    }
                    Err(e) => out.refusals.push((party, *e)),
                }
                replies.push((party, bytes, reply));
            }
            for (party, bytes, reply) in replies {
                c.take(party, &bytes, reply);
            }
        }
        if let Status::Signed(sig) = c.status() {
            harness::stock::assert_verifies(&self.world.pk, b"", &self.message, sig);
            out.signature = Some(sig.clone());
        }
        out
    }

    /// The refusals of a session for attempts in which the party in a role tells a lie.
    fn refusals(&mut self, role: Role, lie: Lie) -> Vec<(usize, Abort)> {
        self.run(Kind::Attempts, Some((place(role), lie))).refusals
    }
}

/// The party in a role of the triple [0, 1, 2].
fn place(role: Role) -> usize {
    nunatak_stateless::adder::role_place(role)
}

fn flip(role: Role, round: usize, to: usize, at: usize) -> Lie {
    Lie::Flip { kind: Kind::Attempts, role, round, to, at, bit: 0 }
}

fn write(role: Role, round: usize, to: usize, at: usize, with: &[u8]) -> Lie {
    Lie::Write { kind: Kind::Attempts, role, round, to, at, with: with.to_vec() }
}

fn append(role: Role, round: usize, to: usize) -> Lie {
    Lie::Append { kind: Kind::Attempts, role, round, to, with: vec![0] }
}

#[test]
fn with_no_lie_each_kind_of_session_ends_with_no_refusal() {
    let failed = case(false, false).run(Kind::Attempts, None);
    let low = vec![Fact::Low(0, 0)];
    assert_eq!(failed, Outcome { refusals: vec![], facts: [vec![], low.clone(), low], signature: None });
    let refused = case(true, false).run(Kind::Attempts, None);
    let high = vec![Fact::High(0)];
    assert_eq!(refused, Outcome { refusals: vec![], facts: [vec![], high.clone(), high], signature: None });
    let signed = case(true, true).run(Kind::Attempts, None);
    assert!(signed.refusals.is_empty() && signed.signature.is_some(), "{signed:?}");
    let mut k = case(true, true);
    let g = rounding_in_clear(&k.keys, &formatted(b"", &k.message).unwrap(), 0).unwrap();
    let rounded = k.run(Kind::Nonces, None);
    let fact = vec![Fact::Rounding(0, g)];
    assert_eq!(rounded, Outcome { refusals: vec![], facts: [vec![], fact.clone(), fact], signature: None });
}

#[test]
fn a_dealer_that_keeps_to_a_false_deal_is_refused_by_both_evaluators() {
    // D's later messages, and its verdicts on the evaluators' proofs, agree with the false value, so only the test of
    // D's own proof stands between it and a false rounding under honest cookies.
    let mut k = case(true, true);
    for kind in [Kind::Nonces, Kind::Attempts] {
        let out = k.run(kind, Some((0, Lie::FalseDeal)));
        assert_eq!(out.refusals, vec![(1, Abort::Proof), (2, Abort::Proof)], "{kind:?}");
        assert!(out.facts.iter().all(Vec::is_empty) && out.signature.is_none());
    }
}

#[test]
fn a_false_share_is_refused_by_the_other_evaluator() {
    let mut k = case(true, true);
    for round in 1..=4 {
        assert!(
            k.refusals(Role::First, flip(Role::First, round, 2, 3)).contains(&(2, Abort::Proof)),
            "{round}"
        );
        assert!(
            k.refusals(Role::Second, flip(Role::Second, round, 1, 3)).contains(&(1, Abort::Proof)),
            "{round}"
        );
    }
}

#[test]
fn a_changed_level_coin_or_pair_of_a_proof_is_refused() {
    let mut k = case(true, true);
    let both = vec![(1, Abort::Proof), (2, Abort::Proof)];
    // A level of D's proof (to E2), and a point among its coins (to E1).
    assert_eq!(k.refusals(Role::Dealer, flip(Role::Dealer, 4, 2, 40)), both);
    assert_eq!(k.refusals(Role::Dealer, flip(Role::Dealer, 4, 1, 100)), both);
    // A point among the coins that E1 gives D, after the 64 bytes of its view: D's verdict goes to E2.
    assert_eq!(k.refusals(Role::First, flip(Role::First, 4, 0, 64 + 100)), vec![(2, Abort::Proof)]);
    // A pair in reply 5, from D on the other evaluator's proof and from an evaluator on D's.
    assert_eq!(k.refusals(Role::Dealer, flip(Role::Dealer, 5, 1, 3)), vec![(1, Abort::Proof)]);
    assert_eq!(k.refusals(Role::Dealer, flip(Role::Dealer, 5, 2, 35)), vec![(2, Abort::Proof)]);
    assert_eq!(k.refusals(Role::First, flip(Role::First, 5, 2, 3)), vec![(2, Abort::Proof)]);
    assert_eq!(k.refusals(Role::Second, flip(Role::Second, 5, 1, 35)), vec![(1, Abort::Proof)]);
}

#[test]
fn a_hash_that_names_other_coins_is_refused_though_the_pairs_fit() {
    // D's hash names the prover's view and the coins, and an evaluator's hash names the coins, so that both verifiers
    // of a proof use one list: else a prover could pick the first verifier's last point to meet the test. Bytes 64 to
    // 127 of a message of reply 5 hold the hash.
    let mut k = case(true, true);
    assert_eq!(k.refusals(Role::Dealer, flip(Role::Dealer, 5, 1, 70)), vec![(1, Abort::Proof)]);
    assert_eq!(k.refusals(Role::Dealer, flip(Role::Dealer, 5, 2, 127)), vec![(2, Abort::Proof)]);
    assert_eq!(k.refusals(Role::First, flip(Role::First, 5, 2, 70)), vec![(2, Abort::Proof)]);
    assert_eq!(k.refusals(Role::Second, flip(Role::Second, 5, 1, 127)), vec![(1, Abort::Proof)]);
}

#[test]
fn step_six_refuses_a_false_value_and_a_value_out_of_range() {
    let mut k = case(true, true);
    assert_eq!(k.refusals(Role::Second, flip(Role::Second, 7, 1, 0)), vec![(1, Abort::Tag)]);
    assert_eq!(k.refusals(Role::Second, flip(Role::Second, 7, 1, PSI2)), vec![(1, Abort::Tag)]);
    // q in the first 23 bits is out of range; q - 1 is in range, and fails its tag.
    assert_eq!(
        k.refusals(Role::Second, write(Role::Second, 7, 1, 0, &[0x01, 0xe0, 0x7f])),
        vec![(1, Abort::Malformed)]
    );
    assert_eq!(
        k.refusals(Role::Second, write(Role::Second, 7, 1, 0, &[0x00, 0xe0, 0x7f])),
        vec![(1, Abort::Tag)]
    );
}

#[test]
fn a_claimed_failure_of_the_window_is_checked_under_its_tag() {
    // E1's entry is 0, the polynomial p, its 256 values and a tag.
    let mut k = case(false, false);
    let out = k.run(Kind::Attempts, Some((1, flip(Role::First, 8, 2, 2))));
    assert_eq!(out.refusals, vec![(2, Abort::Tag)]);
    assert!(out.facts[2].is_empty());
    // psi' has six polynomials, so p = 6 names none.
    assert_eq!(k.refusals(Role::First, write(Role::First, 8, 2, 1, &[6])), vec![(2, Abort::Malformed)]);
}

#[test]
fn a_claimed_pass_is_checked_under_both_of_its_tags() {
    // E1's entry is 2, psi' with its tag, then psi with its tag. E2 releases its masks on no value that E1 made up.
    let mut k = case(true, true);
    for at in [1, 1 + PSI2, 1 + PSI2 + TAG, 1 + PSI2 + TAG + PSI] {
        let out = k.run(Kind::Attempts, Some((1, flip(Role::First, 8, 2, at))));
        assert_eq!(out.refusals, vec![(2, Abort::Tag)], "{at}");
        assert!(out.signature.is_none());
    }
    // An entry has three kinds: the same bytes under a fourth are refused.
    assert_eq!(k.refusals(Role::First, write(Role::First, 8, 2, 0, &[3])), vec![(2, Abort::Malformed)]);
}

#[test]
fn a_refusal_of_a_nonce_is_checked_under_its_tag() {
    // E2's decision is 1, the attempt in four bytes, the polynomial p, its 256 values and a tag.
    let mut k = case(true, false);
    let out = k.run(Kind::Attempts, Some((2, flip(Role::Second, 9, 1, 6))));
    assert_eq!(out.refusals, vec![(1, Abort::Tag)]);
    assert!(out.facts[1].is_empty());
    // psi has five polynomials, so p = 5 names none.
    assert_eq!(k.refusals(Role::Second, write(Role::Second, 9, 1, 5, &[5])), vec![(1, Abort::Malformed)]);
}

#[test]
fn a_release_is_checked_under_its_tag_and_its_masks_lie_in_range() {
    // E2's decision is 2, the attempt in four bytes, psi with its tag, 480 bytes of dithers and 1280 masks.
    let mut k = case(true, true);
    assert_eq!(k.refusals(Role::Second, flip(Role::Second, 9, 1, 5)), vec![(1, Abort::Tag)]);
    assert_eq!(k.refusals(Role::Second, flip(Role::Second, 9, 1, 5 + PSI)), vec![(1, Abort::Tag)]);
    let masks = 5 + PSI + TAG + 480;
    for at in [masks, masks + 1279] {
        assert_eq!(
            k.refusals(Role::Second, write(Role::Second, 9, 1, at, &[252])),
            vec![(1, Abort::Malformed)]
        );
    }
    // False dithers or masks in range reach the assembly, which refuses them.
    assert_eq!(
        k.refusals(Role::Second, write(Role::Second, 9, 1, masks, &[251; 8])),
        vec![(1, Abort::Verify)]
    );
    assert_eq!(k.refusals(Role::Second, flip(Role::Second, 9, 1, masks - 480)), vec![(1, Abort::Verify)]);
    // A decision has three kinds.
    assert_eq!(k.refusals(Role::Second, write(Role::Second, 9, 1, 0, &[3])), vec![(1, Abort::Claim)]);
}

#[test]
fn a_false_claim_on_true_values_under_valid_tags_is_refused() {
    // E1 calls a passing attempt failed, by the window or by the hints; E2 calls a passing nonce failed, or waits.
    let mut k = case(true, true);
    assert_eq!(k.refusals(Role::First, Lie::FalseFailure), vec![(2, Abort::Claim)]);
    assert_eq!(k.refusals(Role::First, Lie::FalseHints), vec![(2, Abort::Claim)]);
    assert_eq!(k.refusals(Role::Second, Lie::FalseRefusal), vec![(1, Abort::Claim)]);
    let wait = Lie::Replace { kind: Kind::Attempts, role: Role::Second, round: 9, to: 1, with: vec![0] };
    assert_eq!(k.refusals(Role::Second, wait), vec![(1, Abort::Claim)]);
    // A release or a refusal names the attempt that passed, here attempt 0.
    assert_eq!(k.refusals(Role::Second, write(Role::Second, 9, 1, 1, &[1])), vec![(1, Abort::Claim)]);
    let mut refused = case(true, false);
    assert_eq!(refused.refusals(Role::Second, write(Role::Second, 9, 1, 1, &[1])), vec![(1, Abort::Claim)]);
    // E1 calls a failing attempt passed.
    assert_eq!(case(false, false).refusals(Role::First, Lie::FalsePass), vec![(2, Abort::Claim)]);
}

#[test]
fn a_release_of_a_nonce_that_fails_t3_is_refused() {
    // The response of such an attempt may still verify, and would be a second signature of the message.
    let out = case(true, false).run(Kind::Attempts, Some((2, Lie::FalseRelease)));
    assert_eq!(out.refusals, vec![(1, Abort::Claim)]);
    assert!(out.signature.is_none());
    // The twin: on an attempt that passes (T3) the same party's release signs.
    let twin = case(true, true).run(Kind::Attempts, Some((2, Lie::FalseRelease)));
    assert!(twin.refusals.is_empty() && twin.signature.is_some());
}

#[test]
fn a_later_nonce_is_released_only_once_each_lower_one_has_failed() {
    // Attempt (1, 0) passes all three tests. While nonce 0 has attempts left, or itself signs, E2 holds the release
    // of nonce 1 back, and E1 refuses it from an E2 that does not; once nonce 0 has failed (T3), nonce 1 signs.
    let mut open = cases(&[(false, false), (true, true)]);
    let low = vec![Fact::Low(0, 0)];
    let waits = Outcome { refusals: vec![], facts: [vec![], low.clone(), low], signature: None };
    assert_eq!(open.run(Kind::Attempts, None), waits);
    assert_eq!(open.refusals(Role::Second, Lie::EagerRelease), vec![(1, Abort::Claim)]);
    let mut both = cases(&[(true, true), (true, true)]);
    let first = both.run(Kind::Attempts, None);
    let want = sign_in_clear(&both.keys, &formatted(b"", &both.message).unwrap()).unwrap();
    assert!(first.refusals.is_empty());
    assert_eq!((first.signature, 0, 0), (Some(want.0), want.1, want.2));
    assert_eq!(both.refusals(Role::Second, Lie::EagerRelease), vec![(1, Abort::Claim)]);
    let freed = cases(&[(true, false), (true, true)]).run(Kind::Attempts, None);
    assert!(freed.refusals.is_empty() && freed.signature.is_some());
    assert_eq!(freed.facts[1], vec![Fact::High(0)]);
}

#[test]
fn a_byte_after_the_end_of_a_message_is_refused() {
    let mut k = case(true, true);
    for (role, round, to) in [
        (Role::Dealer, 4, 1),
        (Role::Dealer, 4, 2),
        (Role::First, 4, 0),
        (Role::First, 4, 2),
        (Role::Dealer, 5, 1),
        (Role::Second, 5, 1),
        (Role::First, 6, 2),
        (Role::Second, 7, 1),
        (Role::First, 8, 2),
        (Role::Second, 9, 1),
    ] {
        assert_eq!(
            k.refusals(role, append(role, round, to)),
            vec![(to, Abort::Malformed)],
            "{role:?} {round} {to}"
        );
    }
}

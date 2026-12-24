//! Each check of a signer refuses an altered message, beside a twin that carries the same message unchanged through
//! the same place and passes.
#[allow(dead_code)]
mod common;
use common::{Dealt, Fail, Target, alter};
use glaze::session::Signer;
use harness::meter::{Meter, Phase};
use harness::seed::Seeds;

const T: usize = 8;
const ALL: [usize; T] = [0, 1, 2, 3, 4, 5, 6, 7];
/// Bytes of each signer's entry in the echo of the pool: its root and two toss commitments.
const ECHO: usize = 192;

fn run(target: Target, change: impl Fn(Vec<u8>) -> Vec<u8> + 'static) -> Result<(), Fail> {
    let mut meter = Meter::new(T);
    alter(&mut meter, target, change);
    short(&mut meter, &|_| {}, &|_| {})
}

/// A short run at 8 of 8, with a change of the signers and one of the coins.
fn short(meter: &mut Meter, cheat: &dyn Fn(&mut [Signer]), change: &dyn Fn(&mut Dealt)) -> Result<(), Fail> {
    let row = glaze::params::row(T, T).expect("a row");
    common::short(meter, row, Seeds::Fixed("glaze/refusals"), cheat, change).map(|_| ())
}

/// The twin: the same run with every message carried unchanged, which is one run for all targets, since the tamper
/// hook then changes nothing; it is made once and shared.
fn twin() -> &'static Result<(), String> {
    static TWIN: std::sync::OnceLock<Result<(), String>> = std::sync::OnceLock::new();
    TWIN.get_or_init(|| {
        let t = Target { phase: Phase::Online, step: 0, occurrence: 0, party: 0, from_party: false };
        run(t, |b| b).map_err(|e| format!("{e:?}"))
    })
}

/// The altered run fails as expected, and its twin passes.
fn refused(target: Target, change: impl Fn(Vec<u8>) -> Vec<u8> + 'static, expect: impl Fn(&Fail) -> bool) {
    let r = run(target, change);
    assert!(matches!(&r, Err(f) if expect(f)), "{target:?}: {r:?}");
    twin().as_ref().expect("the twin passes");
}

fn flip(at: usize) -> impl Fn(Vec<u8>) -> Vec<u8> {
    move |mut b| {
        let i = at.min(b.len() - 1);
        b[i] ^= 1;
        b
    }
}

fn tail(from_end: usize) -> impl Fn(Vec<u8>) -> Vec<u8> {
    move |mut b| {
        let i = b.len() - from_end;
        b[i] ^= 0x10;
        b
    }
}

/// Adds (P - 1)/2 mod P to the value of F_P at this place.
fn add_half(at: usize) -> impl Fn(Vec<u8>) -> Vec<u8> {
    move |mut b| {
        let p = glaze::params::P;
        let mut x = [0u8; 8];
        x[..6].copy_from_slice(&b[at..at + 6]);
        let v = (u64::from_le_bytes(x) + (p - 1) / 2) % p;
        b[at..at + 6].copy_from_slice(&v.to_le_bytes()[..6]);
        b
    }
}

fn names(party: usize) -> impl Fn(&Fail) -> bool {
    move |f| matches!(f, Fail::Party(_, why) if why.contains(&format!("Party({party})")))
}

fn coordinator(f: &Fail) -> bool {
    matches!(f, Fail::Party(_, why) if why.contains("Coordinator"))
}

fn malformed(f: &Fail) -> bool {
    matches!(f, Fail::Party(_, why) if why.contains("Malformed"))
}

#[test]
fn a_false_toss_secret_names_its_party() {
    // Pool, round 2: party 3's reply is its toss secret.
    let t = Target { phase: Phase::Offline, step: 1, occurrence: 0, party: 3, from_party: true };
    refused(t, flip(5), names(3));
}

#[test]
fn a_double_reply_beside_an_empty_one_names_its_sender() {
    // The six steps whose replies the coordinator joins: five of the pool, and Reveal.
    let steps = [0, 1, 3, 4, 5].map(|s| (Phase::Offline, s));
    for (phase, step) in steps.into_iter().chain([(Phase::Online, 0)]) {
        let mut meter = Meter::new(T);
        meter.tamper(move |hop, b| {
            Some(match (hop.from_party && hop.phase == phase && hop.step == step, hop.party) {
                (true, 0) => b.repeat(2),
                (true, 2) => Vec::new(),
                _ => b,
            })
        });
        let r = short(&mut meter, &|_| {}, &|_| {});
        assert!(matches!(&r, Err(Fail::Party(0, why)) if why.contains("length")), "{phase:?} {step}: {r:?}");
    }
    twin().as_ref().expect("the twin passes");
}

#[test]
fn an_altered_own_root_is_refused() {
    // Pool, round 2: the echo to party 2 carries its own root first at place 2.
    let t = Target { phase: Phase::Offline, step: 1, occurrence: 0, party: 2, from_party: false };
    refused(t, flip(2 * ECHO + 7), coordinator);
}

#[test]
fn a_different_message_is_refused_at_reveal() {
    // Reveal: the message follows the pool id (32), block (2) and length (4).
    let t = Target { phase: Phase::Online, step: 0, occurrence: 0, party: 4, from_party: false };
    refused(t, flip(32 + 2 + 4), coordinator);
}

#[test]
fn a_false_pad_seed_names_its_party() {
    // Reveal: party 5's reply is its pad seed.
    let t = Target { phase: Phase::Online, step: 0, occurrence: 0, party: 5, from_party: true };
    refused(t, flip(0), names(5));
}

#[test]
fn a_score_sum_outside_the_window_is_refused() {
    // Prove: the request lists the sent scores after pool id, block and attempt. Adding (P - 1)/2 to one moves the sum
    // about 13.8 nats, out of the window of 3.5 wherever it lay.
    let t = Target { phase: Phase::Online, step: 2, occurrence: 0, party: 1, from_party: false };
    refused(t, add_half(32 + 2 + 2 + 6 * 4), coordinator);
}

#[test]
fn an_altered_proof_names_its_party() {
    // Prove: party 6's reply ends with the proof.
    let t = Target { phase: Phase::Online, step: 2, occurrence: 0, party: 6, from_party: true };
    refused(t, tail(100), names(6));
}

#[test]
fn an_altered_leaf_names_its_party() {
    // Prove: after the view (content, attempt and score: 72 bytes) and the four link values (24) come the opened values.
    let t = Target { phase: Phase::Online, step: 2, occurrence: 0, party: 0, from_party: true };
    refused(t, flip(96 + 6 * 10), names(0));
}

#[test]
fn an_altered_link_is_refused() {
    let t = Target { phase: Phase::Online, step: 2, occurrence: 0, party: 7, from_party: true };
    refused(t, flip(72 + 3), names(7));
}

#[test]
fn a_split_view_names_nobody() {
    // Prove: a reply whose view (here its content) differs from the verifier's names nobody, since the coordinator may
    // have shown the parties different views.
    let t = Target { phase: Phase::Online, step: 2, occurrence: 0, party: 3, from_party: true };
    refused(t, flip(10), |f| matches!(f, Fail::Party(_, why) if why.contains("Nobody")));
}

/// Each request of the pool, then Commit, Reveal, Score, Prove and Answer, with another length.
fn each_request_is_malformed(change: fn(&mut Vec<u8>)) {
    let pool = (0..7).map(|step| (Phase::Offline, step, 0));
    let block = (0..4).map(|step| (Phase::Online, step, 0));
    for (phase, step, occurrence) in pool.chain([(Phase::Offline, 0, 1)]).chain(block) {
        let t = Target { phase, step, occurrence, party: 1, from_party: false };
        let r = run(t, move |mut b| {
            change(&mut b);
            b
        });
        assert!(matches!(&r, Err(f) if malformed(f)), "{phase:?} {step}: {r:?}");
    }
    twin().as_ref().expect("twin");
}

#[test]
fn shorter_requests_are_malformed() {
    each_request_is_malformed(|b| b.truncate(b.len() - 1));
}

#[test]
fn longer_requests_are_malformed() {
    each_request_is_malformed(|b| b.push(0));
}

#[cfg(feature = "lab")]
#[test]
fn a_false_score_is_refused_by_the_proof() {
    // Party 2 adds a tenth of a nat to each score it sends and proves from its true score; the others refuse its
    // proof on the first attempt that the coordinator names. The twin adds nothing and signs.
    let tenth = 59_484_748_980;
    let r = short(&mut Meter::new(T), &|s| s[2].cheat_by(tenth), &|_| {});
    assert!(matches!(&r, Err(f) if names(2)(f)), "{r:?}");
    twin().as_ref().expect("the twin signs");
}

fn nobody(f: &Fail) -> bool {
    matches!(f, Fail::Party(_, why) if why.contains("Nobody"))
}

fn offline(step: usize, party: usize, from_party: bool) -> Target {
    Target { phase: Phase::Offline, step, occurrence: 0, party, from_party }
}

#[test]
fn a_false_check_toss_secret_names_its_party() {
    // Pool, round 4: party 4's reply is the secret of the check's toss, which round 5 tests against its commitment.
    refused(offline(3, 4, true), flip(9), names(4));
}

#[test]
fn a_false_link_share_ends_the_pool() {
    // Pool, round 3: party 3's reply is its shares of the links. One share one more than the truth moves an opened
    // link, and only the MAC check can see it: the check fails for all, and the pool ends.
    refused(offline(2, 3, true), flip(6 * 7), nobody);
}

#[test]
fn a_link_that_the_coordinator_shifts_is_refused() {
    // Pool, round 4: the coordinator sends party 4 an opened link that is not the sum of the shares. Party 4's check
    // share then weighs another value, the shares fail to sum to zero, and the pool ends for all.
    refused(offline(3, 4, false), flip(6 * 9), nobody);
}

#[test]
fn a_false_mac_ends_the_pool() {
    // Party 5 holds a false share of one MAC, so that its check share is false though its commitment opens.
    let r = short(&mut Meter::new(T), &|_| {}, &|coins| {
        let m = &mut coins.shares[5][4].macs[2][1];
        *m += glaze_proof::Fp::new(1);
    });
    assert!(matches!(&r, Err(f) if nobody(f)), "{r:?}");
    twin().as_ref().expect("the twin signs");
}

#[test]
fn a_check_share_that_misses_its_commitment_names_its_party() {
    // Pool, round 6: party 6's reply is its check share (18 bytes) and the salt of its commitment (32).
    refused(offline(5, 6, true), flip(2), names(6));
    refused(offline(5, 6, true), flip(18 + 31), names(6));
}

#[test]
fn an_altered_own_check_commitment_is_refused() {
    // Pool, round 6: the request to party 2 carries its own commitment at place 2.
    refused(offline(5, 2, false), flip(2 * 64 + 11), coordinator);
}

#[test]
fn the_toss_before_the_echo_is_refused() {
    // A coordinator that skips the echo of the roots and sends the toss secrets at once is refused; the twin that echoes
    // first is served.
    use glaze::session::Abort;
    let seeds = Seeds::Fixed("glaze/refusals");
    let (group, keys) = (0..8)
        .find_map(|s| {
            glaze::dealer::deal(T, T, glaze_proof::Params::level192(), &seeds.get("deal", 0, s)).ok()
        })
        .expect("a key");
    let mut signers: Vec<Signer> = keys.into_iter().map(|k| Signer::new(group.clone(), k)).collect();
    let id = [9u8; 32];
    let coins = common::deal_coins(&[3; 32], &group, group.per_block());
    let mut req = id.to_vec();
    req.extend_from_slice(&(T as u16).to_le_bytes());
    for i in 0..T {
        req.extend_from_slice(&(i as u16).to_le_bytes());
    }
    req.extend_from_slice(&1u16.to_le_bytes());
    let mut firsts = Vec::new();
    for (i, s) in signers.iter_mut().enumerate() {
        s.take_coins(coins.coins(id, &ALL, i));
        firsts.push(s.pool_start(&req, &[i as u8; 32]).expect("started"));
    }
    assert_eq!(signers[0].pool_toss(&[0u8; 32 * T]), Err(Abort::Coordinator));
    let mut secrets = Vec::new();
    for s in signers.iter_mut() {
        secrets.push(s.pool_echo(&firsts.concat()).expect("echoed"));
    }
    assert!(signers[0].pool_toss(&secrets.concat()).is_ok(), "the twin is served");
}

#[test]
fn a_shifted_share_of_e_ends_the_pool() {
    // The attack of a cheater that shifts its share of E by d0 in its leaf, its link shares and its scores, while the
    // coordinator sums the links as it should: the opened link moves by lambda' d0, which the MAC check sees. Without
    // the check, the proof and the sum of the links would both pass. The twin shifts nothing and signs.
    let d0 = glaze_proof::Fp::new(59_484_748_980);
    let r = short(&mut Meter::new(T), &|_| {}, &|coins| {
        for k in 0..coins.shares[4].len() {
            coins.shares[4][k].e += d0;
        }
    });
    assert!(matches!(&r, Err(f) if nobody(f)), "{r:?}");
    twin().as_ref().expect("the twin signs");
}

#[test]
fn each_pool_step_runs_once_and_in_order() {
    // Each of the pool's seven steps refuses to run before its turn and to run again, and the honest order passes.
    use glaze::session::{Abort, sum_links};
    let seeds = Seeds::Fixed("glaze/refusals");
    let (group, keys) = (0..8)
        .find_map(|s| {
            glaze::dealer::deal(T, T, glaze_proof::Params::level192(), &seeds.get("deal", 0, s)).ok()
        })
        .expect("a key");
    let mut signers: Vec<Signer> = keys.into_iter().map(|k| Signer::new(group.clone(), k)).collect();
    let id = [8u8; 32];
    let coins = common::deal_coins(&[4; 32], &group, group.per_block());
    let mut req = id.to_vec();
    req.extend_from_slice(&(T as u16).to_le_bytes());
    for i in 0..T {
        req.extend_from_slice(&(i as u16).to_le_bytes());
    }
    req.extend_from_slice(&1u16.to_le_bytes());
    let late = |s: &mut Signer, step: usize| -> Result<(), Abort> {
        let junk = [0u8; 16];
        match step {
            1 => s.pool_echo(&junk).map(|_| ()),
            2 => s.pool_toss(&junk).map(|_| ()),
            3 => s.pool_link(&junk).map(|_| ()),
            4 => s.pool_check(&junk, &[0; 32]).map(|_| ()),
            5 => s.pool_settle(&junk).map(|_| ()),
            _ => s.pool_ready(&junk),
        }
    };
    let mut msgs: Vec<Vec<u8>> = Vec::new();
    for (i, s) in signers.iter_mut().enumerate() {
        s.take_coins(coins.coins(id, &ALL, i));
        for step in 1..7 {
            assert_eq!(late(s, step), Err(Abort::Coordinator), "step {step} before the start");
        }
        msgs.push(s.pool_start(&req, &[i as u8; 32]).expect("started"));
    }
    assert_eq!(signers[0].pool_start(&req, &[0; 32]), Err(Abort::Coordinator), "a second start");
    for step in 1..7 {
        let msg = if step == 3 {
            let refs: Vec<&[u8]> = msgs.iter().map(|m| &m[..]).collect();
            sum_links(msgs[0].len() / 24, &refs).expect("sums")
        } else {
            msgs.concat()
        };
        for (i, s) in signers.iter_mut().enumerate() {
            for later in step + 1..7 {
                assert_eq!(late(s, later), Err(Abort::Coordinator), "step {later} before step {step}");
            }
            let reply = match step {
                1 => s.pool_echo(&msg),
                2 => s.pool_toss(&msg),
                3 => s.pool_link(&msg),
                4 => s.pool_check(&msg, &[i as u8; 32]),
                5 => s.pool_settle(&msg),
                _ => s.pool_ready(&msg).map(|_| Vec::new()),
            };
            let reply = reply.expect("the honest order passes");
            let again = match step {
                1 => s.pool_echo(&msg).map(|_| ()),
                2 => s.pool_toss(&msg).map(|_| ()),
                3 => s.pool_link(&msg).map(|_| ()),
                4 => s.pool_check(&msg, &[i as u8; 32]).map(|_| ()),
                5 => s.pool_settle(&msg).map(|_| ()),
                _ => s.pool_ready(&msg),
            };
            assert_eq!(again, Err(Abort::Coordinator), "step {step} twice");
            msgs[i] = reply;
        }
    }
}

#[test]
fn coins_for_another_set_are_refused() {
    // Coins recorded for another signer set do not start a pool; the twin that records the pool's own set starts.
    use glaze::session::Abort;
    let seeds = Seeds::Fixed("glaze/refusals");
    let (group, keys) = (0..8)
        .find_map(|s| {
            glaze::dealer::deal(T, T, glaze_proof::Params::level192(), &seeds.get("deal", 0, s)).ok()
        })
        .expect("a key");
    let mut signers: Vec<Signer> = keys.into_iter().map(|k| Signer::new(group.clone(), k)).collect();
    let id = [7u8; 32];
    let coins = common::deal_coins(&[5; 32], &group, group.per_block());
    let mut req = id.to_vec();
    req.extend_from_slice(&(T as u16).to_le_bytes());
    for i in 0..T {
        req.extend_from_slice(&(i as u16).to_le_bytes());
    }
    req.extend_from_slice(&1u16.to_le_bytes());
    signers[0].take_coins(coins.coins(id, &[0, 1, 2, 3, 4, 5, 6, 9], 0));
    assert_eq!(signers[0].pool_start(&req, &[0; 32]), Err(Abort::Coordinator));
    signers[1].take_coins(coins.coins(id, &ALL, 1));
    assert!(signers[1].pool_start(&req, &[1; 32]).is_ok(), "the twin starts");
}

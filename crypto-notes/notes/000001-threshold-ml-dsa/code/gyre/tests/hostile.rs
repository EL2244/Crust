//! Altered messages cause no panic, no false share or signature and no stall. At 3 of 4 the protocol bears one fault,
//! so each run must end in its key, sharing or signatures, unless a change before the lock gave nonces that fail. It
//! counts as refused if a party refused a message, a batch failed, or the coordinator noted a liar.
#[path = "../examples/support/net.rs"]
mod net;
use gyre::Held;
use gyre::circuit::{Form, N1};
use gyre::coordinator::Event;
use gyre::finish::transformed;
use gyre::message::{APPROVAL, COMPLAINT, OBJECT, SHARES, SUMS, TAGS, TEST};
use gyre::online::{approval_statement, request};
use gyre::poly::{combine, weights};
use gyre::task::{Kind, Sharing};
use gyre::transport::put_objection;
use harness::hostile::{Watch, altered, campaign, campaign_for};
use harness::seed::Seeds;
use harness::stock::assert_verifies;
use harness::{Meter, Phase};
use mldsa::ring::{Poly, intt, norm};
use net::{Group, Net};
use std::collections::BTreeMap;
use std::sync::Mutex;

#[global_allocator]
static WATCH: Watch = Watch;

fn clean(net: &Net, group: &Group) -> Result<(), &'static str> {
    let noted = group.book.lied.iter().chain(&group.book.silent).any(|&mark| mark);
    if noted || net.failed + net.unanswered > 0 { Err("a fault was noted") } else { Ok(()) }
}

/// The s1 of the shares that a group stores. At least T parties hold one for this sharing, all lie on polynomials of
/// degree 1, and s1 and t - A s1 are short.
fn secret(net: &Net, group: &Group, sharing: &Sharing) -> Vec<u32> {
    let (mut points, mut shares) = (Vec::new(), Vec::new());
    for (k, &i) in group.places.iter().enumerate() {
        if let Held::Whole(share) = net.parties[i].under(&group.links[k]) {
            assert!(share.party == k as u32 + 1 && share.committee == group.committee.name());
            assert!(share.sharing.name == sharing.name && share.sharing.key.t() == sharing.key.t());
            points.push(share.party);
            shares.push(share.s1.copy());
        }
    }
    assert!(points.len() >= group.committee.t, "T parties hold a share");
    let at = |x| combine(&weights(&points[..2], x), &shares, N1).0.clone();
    assert!((2..points.len()).all(|k| at(points[k]) == shares[k].0), "the shares lie on lines");
    for row in transformed(&sharing.key, &at(0)).0.chunks(256) {
        let mut row: Poly = row.try_into().unwrap();
        intt(&mut row);
        assert!(norm(&row) <= 4, "the shares give the key");
    }
    at(0)
}

fn keygen_and_resharing(meter: &mut Meter, seeds: Seeds) -> Result<(), &'static str> {
    let mut net = Net::new(6, seeds);
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    let sharing = net.keygen(meter, &mut group).expect("a key");
    let s1 = secret(&net, &group, &sharing);
    let mut next = net.group(&[2, 3, 4, 5], 3, 1);
    let (moved, erase) = net.reshare(meter, &mut group, &mut next, &sharing).expect("a new sharing");
    assert!(secret(&net, &next, &moved) == s1);
    erase.then_some(()).ok_or("a receipt is missing")?;
    clean(&net, &group)
}

/// A run of signing whose batches take their seeds from the numbers after this one. It tells whether the last
/// attempts gave a signature.
type Run = fn(&mut Meter, Seeds, u64) -> (bool, Result<(), &'static str>);

/// The campaign on a batch whose last attempts sign in the honest run, so that it holds masks to alter.
fn on_a_batch_that_signs(run: Run) {
    let found = Mutex::new(BTreeMap::new());
    let number = |seeds: Seeds| {
        let first = || (1..64).find(|&k| run(&mut Meter::new(4), seeds, k).0).expect("a signature");
        *found.lock().unwrap().entry(seeds.get::<8>("run", 0, 0)).or_insert_with(first)
    };
    let played = |meter: &mut Meter, seeds| {
        let (signed, end) = run(meter, seeds, number(seeds));
        // A change before the lock may give other nonces. After it, the attempt that passed still passes.
        assert!(signed || altered().is_some_and(|hop| hop.phase != Phase::Online));
        end
    };
    campaign(|| Meter::new(4), played).assert_clean();
}

/// Signs until the batch runs out. Each request meets at least one attempt, and none fails.
fn signing(meter: &mut Meter, seeds: Seeds, number: u64) -> (bool, Result<(), &'static str>) {
    // The key comes from a network of its own, so that the campaign alters signing alone.
    let mut net = Net::new(4, seeds);
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    let sharing = net.keygen(&mut Meter::new(4), &mut group).expect("a key");
    let task = Net::task(&group, Kind::Sign, Some(&sharing), 2, 1);
    net.batches = number;
    let (mut batch, mut signed) = (net.prepare(meter, &mut group, &task).expect("a batch"), false);
    while batch.attempts_left() > 0 {
        let (left, failed) = (batch.attempts_left(), net.failed);
        let sig = net.sign(meter, &mut group, &mut batch, b"message");
        sig.iter().for_each(|sig| assert_verifies(sharing.key.encoded(), b"", b"message", sig));
        assert!(batch.attempts_left() < left && net.failed == failed, "the batch signs on");
        signed = sig.is_some();
    }
    (signed, clean(&net, &group))
}

/// The wide form, two attempts at once, and a request under a context that T parties approved.
fn wide_with_approvals(meter: &mut Meter, seeds: Seeds, number: u64) -> (bool, Result<(), &'static str>) {
    let mut net = Net::new(4, seeds);
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    group.form = Form::Wide;
    let sharing = net.keygen(&mut Meter::new(4), &mut group).expect("a key");
    let task = Net::task(&group, Kind::Sign, Some(&sharing), 4, 2);
    net.batches = number;
    let mut batch = net.prepare(meter, &mut group, &task).expect("a batch");
    let body = request(b"c", b"message").unwrap();
    let what = approval_statement(&group.committee.name(), &sharing.key, &body);
    let sigs: Vec<_> = (0..3).map(|i| net.parties[i].identity.sign_any(APPROVAL, &what, &[1; 64])).collect();
    meter.begin(Phase::Online);
    assert!(batch.sign(&body, &[1, 2, 3], &sigs));
    let event = net.drive(meter, &mut group, &mut batch);
    match &event {
        Event::Signature(sig, _) => assert_verifies(sharing.key.encoded(), b"c", b"message", sig),
        Event::Exhausted(_) => {}
        _ => panic!("the batch ends in a signature or runs out"),
    }
    (matches!(event, Event::Signature(_, 4)), clean(&net, &group))
}

/// Key generation at 3 of 3 beside a party that objects and sends false tags, and then a batch with a complaint, so
/// that runs start with an objection, signatures in place of tags, a vote and a replay. 3 of 3 promises no progress
/// beside a fault, so a change may stop the run. It must cause no panic, and a key must come with true shares.
fn objection_attestation_vote(meter: &mut Meter, seeds: Seeds) -> Result<(), &'static str> {
    let mut net = Net::new(3, seeds);
    let mut group = net.group(&[0, 1, 2], 3, 1);
    net.parties[2].cheat = Some(|p, delivery, mut answer| {
        let (mut objection, who) = (vec![OBJECT], &p.joined.as_ref()?.0.committee);
        put_objection(&mut objection, &p.identity, who, 3, 1, &[0; 64]);
        if answer[0] == TAGS || answer[0] == SHARES {
            let len = answer.len();
            answer[len - 64..].fill(0);
        }
        Some(if delivery.get(8) == Some(&TEST) { objection } else { answer })
    });
    meter.begin(Phase::Keygen);
    let task = Net::task(&group, Kind::Keygen, None, 0, 0);
    let mut batch = net.open(meter, &group, &task).ok_or("no list")?;
    let first = net.drive(meter, &mut group, &mut batch);
    if let Event::Key(sharing, ..) = &first {
        secret(&net, &group, sharing);
    }
    net.parties[2].cheat = Some(|_, delivery, answer| {
        Some(if answer[0] == TAGS && delivery.get(8) == Some(&SUMS) { vec![COMPLAINT] } else { answer })
    });
    let mut group = net.group(&[0, 1, 2], 3, 1);
    let task = Net::task(&group, Kind::Keygen, None, 0, 0);
    let mut batch = net.open(meter, &group, &task).ok_or("no list")?;
    matches!(net.drive(meter, &mut group, &mut batch), Event::Failed).then_some(()).ok_or("no vote")?;
    let expected = matches!(first, Event::Key(..)) && group.book.lied == [false, false, true];
    if expected && net.unanswered == 0 { Ok(()) } else { Err("a fault was noted") }
}

#[test]
fn key_generation_and_resharing_notice_or_bear_each_change() {
    // Over a quarter of these messages only count the making of records, and no code reads them, so this runs longer.
    campaign_for(28, || Meter::new(6), keygen_and_resharing).assert_clean();
}

#[test]
fn signing_notices_or_bears_each_change() {
    on_a_batch_that_signs(signing);
}

#[test]
fn wide_sets_under_approvals_notice_or_bear_each_change() {
    on_a_batch_that_signs(wide_with_approvals);
}

#[test]
fn objections_attestations_and_votes_notice_or_bear_each_change() {
    campaign(|| Meter::new(3), objection_attestation_vote).assert_clean();
}

//! Altered messages cause no panic and no false signature. Each thread of a signing campaign takes about 0.5 GB,
//! and the variable METER_THREADS caps the number of threads. In the default 20 seconds the two signing campaigns
//! reach a small part of their messages, and HOSTILE_SECONDS widens it (0 runs all cases). Three more campaigns run
//! beside a cheater, and alter disclosures and a complaint alone.
#![allow(clippy::result_large_err)]
mod support;

use std::collections::BTreeMap;
use std::sync::OnceLock;

use harness::hostile::{Watch, altered, campaign, campaign_for};
use harness::seed::Seeds;
use harness::{Meter, To};
use moulin_majority_full::signer::*;
use support::{Failure, Group, Honest, Tap, assert_verifies, seeded};

#[global_allocator]
static WATCH: Watch = Watch;

type Files = BTreeMap<[u8; 64], Secret<Vec<u8>>>;

/// A committee of 3 of 5 with a key that all replays share, and processes on the seeds of this replay.
fn keyed(seeds: Seeds) -> (Group, &'static GroupKey) {
    static MADE: OnceLock<(GroupKey, Vec<Files>)> = OnceLock::new();
    let mut group = Group::replayable(3, 5, "hostile");
    let (key, files) = MADE.get_or_init(|| {
        let mut first = Group::replayable(3, 5, "hostile");
        let key = first.key(&mut Meter::new(5));
        (key, first.disks.iter().map(|disk| disk.0.lock().unwrap().clone()).collect())
    });
    group.disks.iter().zip(files).for_each(|(disk, files)| *disk.0.lock().unwrap() = files.clone());
    group.restart(|i| seeded(seeds, "random".into(), i));
    (group, key)
}

/// Parties that report must report alike, and a run counts as passed only if all report.
fn alike(reports: Result<Vec<(u8, Report)>, Failure>, n: usize) -> Result<(), String> {
    let reports = reports.map_err(|failure| format!("{failure:?}"))?;
    assert!(reports.iter().all(|report| report.1 == reports[0].1), "two parties report different keys");
    if reports.len() == n { Ok(()) } else { Err("a party has no report".into()) }
}

#[test]
fn key_generation_refuses_or_bears_each_change() {
    let run =
        |meter: &mut Meter, seeds| alike(Group::seeded(3, 3, seeds, "key").generate(meter, &mut Honest), 3);
    campaign(|| Meter::new(3), run).assert_clean();
}

#[test]
fn resharing_refuses_or_bears_each_change() {
    let run = |meter: &mut Meter, seeds| {
        let (mut old, key) = keyed(seeds);
        let mut new = old.replayable_later(3, 3, "hostile new");
        new.restart(|i| seeded(seeds, "new random".into(), i));
        alike(old.reshare(meter, key, &[1, 3, 4], &mut new, &mut Honest), 3)
    };
    campaign(|| Meter::new(8), run).assert_clean();
}

/// One batch of four attempts, spent in one signing session.
fn signing(meter: &mut Meter, seeds: Seeds, set: &[u8], packing: Option<[u8; 2]>) -> Result<usize, Failure> {
    let ((mut group, key), message) = (keyed(seeds), Message::new(b"", b"m").unwrap());
    group.approve(key, &message);
    let mut batch = group.preprocess(meter, key, set, 4, packing, &mut Honest)?;
    let signatures = group.sign(meter, &mut batch, 4, &message, &mut Honest)?;
    signatures.iter().for_each(|signature| assert_verifies(key, b"", b"m", signature));
    Ok(signatures.len())
}

/// The honest run of the campaign must reach round 6, so that its messages are among the cases.
fn signing_campaign(set: &[u8], packing: Option<[u8; 2]>) {
    assert!(signing(&mut Meter::new(5), Seeds::Fixed("hostile/first"), set, packing).unwrap() > 0);
    campaign(|| Meter::new(5), |meter, seeds| signing(meter, seeds, set, packing)).assert_clean();
}

#[test]
fn plain_signing_refuses_or_bears_each_change() {
    signing_campaign(&[1, 2, 4, 5], None);
}

#[test]
fn packed_signing_refuses_or_bears_each_change() {
    signing_campaign(&[1, 2, 3, 4, 5], Some([2, 3]));
}

/// Party 2 flips the last bit of its message in this round. The meter carries disclosures and complaints.
struct Beside<'a>(usize, &'a mut Meter);

impl Beside<'_> {
    fn carry(&mut self, from: Party, message: &mut Vec<u8>) {
        let Party::Old(party) = from else { return };
        let sent = |_, _: &mut (), _: &[u8]| Ok::<_, ()>(message.clone());
        let heard = self.1.round(&[party as usize - 1], &mut [(); 5], To::All(&[]), sent).remove(0);
        *message = heard.unwrap_or_default();
    }
}

impl Tap for Beside<'_> {
    fn sent(&mut self, round: usize, from: Party, message: &mut Vec<u8>) {
        if (round, from) == (self.0, Party::Old(2)) {
            *message.last_mut().unwrap() ^= 1;
        }
        if message.len() == 1 {
            self.carry(from, message);
        }
    }
    fn disclosed(&mut self, _: usize, from: Party, message: &mut Vec<u8>) {
        self.carry(from, message);
    }
}

/// Each name and each pair holds the cheater or the sender of the altered message.
fn beside_a_cheater(round: usize, set: &[u8], packing: Option<[u8; 2]>, due: (&[u8], &[(u8, u8)])) {
    let run = |meter: &mut Meter, seeds| {
        let (mut group, key) = keyed(seeds);
        let failed = group.preprocess(&mut Meter::new(5), key, set, 4, packing, &mut Beside(round, meter));
        let found = failed.err().expect("the batch fails").finding;
        let lies = |party: u8| party == 2 || altered().is_some_and(|hop| hop.party + 1 == party.into());
        assert!(found.cheaters.iter().all(|&party| lies(party)), "{:?}", found.cheaters);
        assert!(found.pairs.iter().all(|&(a, b)| lies(a) || lies(b)), "{:?}", found.pairs);
        assert!(found.silent.is_empty() && found.cheaters.len() + found.pairs.len() > 0);
        if (&found.cheaters[..], &found.pairs[..]) == due { Ok(()) } else { Err("another finding") }
    };
    campaign_for(10, || Meter::new(5), run).assert_clean();
}

#[test]
fn altered_disclosures_blame_their_sender_or_the_cheater() {
    beside_a_cheater(4, &[1, 2, 4], None, (&[2], &[]));
    beside_a_cheater(4, &[1, 2, 3, 4, 5], Some([2, 3]), (&[2], &[]));
}

#[test]
fn an_altered_complaint_blames_its_sender_or_the_cheater() {
    beside_a_cheater(16, &[1, 2, 4], None, (&[], &[(2, 4)]));
}

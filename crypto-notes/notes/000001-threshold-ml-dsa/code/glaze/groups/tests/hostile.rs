//! Altered records and stores cause no panic, and none loads under the names that were handed out. In a second form the
//! name of the record, the tag and the label are formed again on the altered bytes, so that the change reaches the
//! tests behind them.
#[allow(dead_code)]
mod common;

use common::SMALL;
use glaze::draw::Draw;
use glaze_groups::deal::Deal;
use glaze_groups::store::{Record, Refused, Store};
use harness::Meter;
use harness::hostile::{Watch, altered, campaign_for};
use harness::meter::{Phase, To, all};
use harness::seed::Seeds;
use std::sync::Mutex;

#[global_allocator]
static WATCH: Watch = Watch;

const DID: [u8; 64] = [5; 64];
const SET: [usize; 7] = [0, 2, 3, 5, 6, 8, 9];

/// A record and the bytes of all stores.
type Dealt = (Record, Vec<Vec<u8>>);

/// The deal on these seeds, which is made once.
fn dealt(seeds: Seeds) -> Dealt {
    static KEPT: Mutex<Vec<([u8; 64], Dealt)>> = Mutex::new(Vec::new());
    let (fresh, mut kept) = (seeds.get("deal", 0, 0), KEPT.lock().expect("a lock"));
    if !kept.iter().any(|k| k.0 == fresh) {
        let stores =
            common::unchecked(Deal::new(&common::class(&[SMALL], &[]), &DID, &fresh).expect("a deal"));
        kept.push((fresh, (stores[0].record().clone(), stores.iter().map(|s| s.write().to_vec()).collect())));
    }
    kept.iter().find(|k| k.0 == fresh).expect("a deal").1.clone()
}

/// A record under its own name. What loads holds the bytes that were read.
fn named(bytes: &[u8]) -> Option<Record> {
    let mut kid = [0; 64];
    Draw::new("glaze-groups/id", &[bytes]).fill(&mut kid);
    let record = Record::read(bytes, &DID, &kid)?;
    assert!(record.bytes() == bytes && record.kid() == kid);
    Some(record)
}

/// A store under a true tag and label in place of its last 48 bytes. What loads writes the bytes that were read.
fn tagged(record: &Record, i: usize, bytes: &[u8]) -> Result<Store, Refused> {
    let (body, kid, party) =
        (&bytes[..bytes.len().saturating_sub(48)], record.kid(), (i as u16).to_le_bytes());
    let tag = Draw::new("glaze-groups/store", &[&kid, &party, body]).key();
    let bytes = [body, &tag, &kid[..14], &party].concat();
    let store = Store::read(record, i, &bytes)?;
    assert!(*store.write() == bytes);
    Ok(store)
}

/// Two parties take record and store. In a replay the party whose message was altered goes on to a key.
fn run(meter: &mut Meter, seeds: Seeds, again: bool) -> Result<(), String> {
    let ((record, stores), ids) = (dealt(seeds), [2, 9]);
    meter.begin(Phase::Keygen);
    let read =
        |_, (), b: &[u8]| if again { named(b) } else { Record::read(b, &DID, &record.kid()) }.ok_or(());
    let records = meter.deliver_by_value(&ids, vec![(); 2], To::All(record.bytes()), read);
    let records = all(records).map_err(|e| format!("{e:?}"))?;
    let key = |i, record: Record, b: &[u8]| {
        let store = if again { tagged(&record, i, b) } else { Store::read(&record, i, b) }?;
        if altered().is_some_and(|hop| hop.party != i) {
            return Ok(());
        }
        store.drawn()?.key(SMALL, &SET).map(drop)
    };
    let keys = meter.deliver_by_value(&ids, records, To::Each(&ids.map(|i| stores[i].clone())), key);
    all(keys).map(drop).map_err(|e| format!("{e:?}"))
}

#[test]
fn each_change_is_refused_under_the_names_handed_out() {
    let report = campaign_for(0, || Meter::new(10), |meter, seeds| run(meter, seeds, false));
    report.assert_clean();
    assert!(report.borne.is_empty(), "{:?}", report.borne);
}

#[test]
fn each_change_is_refused_or_borne_under_new_names() {
    campaign_for(0, || Meter::new(10), |meter, seeds| run(meter, seeds, true)).assert_clean();
}

/// The places, of each step-th, at which a call takes the bytes with one bit changed. It takes them at no other length
/// up to 64 more.
fn taken(bytes: &[u8], step: usize, call: impl Fn(&[u8]) -> bool + Sync) -> Vec<usize> {
    assert!(call(bytes));
    let long = [bytes, &[0; 64]].concat();
    let part = |from: usize| -> Vec<usize> {
        let other = (from..long.len() + 1).step_by(4).filter(|&len| len != bytes.len());
        other.for_each(|len| assert!(!call(&long[..len]), "{len} bytes"));
        let flipped = |at: &usize| {
            let mut changed = bytes.to_vec();
            changed[*at] ^= 1 << (at % 8);
            call(&changed)
        };
        (step * from..bytes.len()).step_by(4 * step).filter(flipped).collect()
    };
    let mut found: Vec<usize> = std::thread::scope(|s| {
        let start =
            |from| std::thread::Builder::new().stack_size(1 << 22).spawn_scoped(s, move || part(from));
        let running: Vec<_> = (0..4).map(|from| start(from).expect("a thread")).collect();
        running.into_iter().flat_map(|t| t.join().expect("no call panics")).collect()
    });
    found.sort_unstable();
    found
}

#[test]
fn each_byte_and_length_of_a_record() {
    let record = dealt(Seeds::Fixed("glaze-groups/bytes")).0;
    assert_eq!(taken(record.bytes(), 1, |b| Record::read(b, &DID, &record.kid()).is_some()), []);
    // Under its own name the list, cd and did are held, and sid, the salt and rho are free.
    let free = taken(record.bytes(), 1, |b| named(b).is_some());
    assert!(free[..160].iter().copied().eq(134..294), "{:?}", &free[..160]);
}

#[test]
fn each_byte_and_length_of_a_store() {
    let (record, stores) = dealt(Seeds::Fixed("glaze-groups/bytes"));
    assert_eq!(taken(&stores[2], 1, |b| Store::read(&record, 2, b).is_ok()), []);
    // The tag has no key, so under a true tag one bit of a secret passes the load.
    assert_eq!(taken(&stores[2], 16, |b| tagged(&record, 2, b).is_ok()).len(), stores[2].len() / 16);
}

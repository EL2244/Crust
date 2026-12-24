//! Altered messages on the ways to a key cause no panic and no false key, on the ramp and with group estimates, in the
//! plain form and with bound sessions: descriptions, key generation, the dealer's path with each load, and record and
//! certificate on the way to a relying party. One party plays beside a recording of the others, so that a replay costs
//! a tenth of a whole run.
use harness::hostile::{Report, Watch, campaign_for};
use harness::meter::all;
use harness::seed::Seeds;
use harness::{Meter, Phase, To};
use rime_wider::{Abort, Row, bound, parts};
use std::cell::RefCell;
use std::rc::Rc;
use std::sync::LazyLock;

#[allow(dead_code)]
#[path = "../examples/bound.rs"]
mod runs;
use runs::demo;

#[global_allocator]
static WATCH: Watch = Watch;

/// The place of the party that plays. It deals seeds to some parties and gets seeds from others.
const ME: usize = 1;

fn rows() -> [Row; 2] {
    [Row::find(7, 10, 0).unwrap(), Row::find_form(2, 3, 10, 0, false).unwrap()]
}

fn own(seeds: Seeds) -> Vec<[u8; 64]> {
    (0..10).map(|i| seeds.get("party", i, 0)).collect()
}

fn enrolments(seeds: Seeds) -> Vec<Vec<u8>> {
    own(seeds).iter().map(rime_wider::enrol).collect()
}

/// No fault, and only the first request, which is empty and which no call reads, bears a change.
fn assert_refused(report: Report) {
    report.assert_clean();
    assert!(report.borne.iter().all(|line| line.contains(", 0 bytes, ")), "{:?}", report.borne);
}

/// The entries that an honest key generation sends, by round and party.
type Entries = Vec<Vec<Vec<u8>>>;
/// A record and its certificate.
type Certified = (Vec<u8>, Vec<u8>);

/// The calls of one form.
#[allow(clippy::type_complexity)]
struct Form {
    describe: fn(&Row, &[Vec<u8>]) -> Result<Vec<u8>, Abort>,
    /// A whole key generation on the meter, and one signature under the key.
    honest: fn(&mut Meter, &Row, Seeds),
    /// One party's run beside the entries of the others.
    alone: fn(&mut Meter, Seeds, &[u8], &Entries) -> Result<Certified, String>,
    check: fn(&[u8], &[u8], &[u8]) -> Result<(), Abort>,
    /// Whether a party and the relay take a description.
    takes: fn(Seeds, &[u8]) -> [bool; 2],
    /// A deal, and one party's Load.
    dealt: fn(&mut Meter, &Row, Seeds) -> Result<(), String>,
}

/// The other loads of a form, on the arguments of Load: each must end as Load does.
type Loads = fn(&Row, &[u8; 64], u16, &[u8], &[Vec<u8>], &[u8]) -> Vec<Option<Abort>>;

macro_rules! form {
    ($form:path, $relay:path, $honest:expr, $loads:expr) => {{
        use $form as form;
        Form {
            describe: form::describe,
            honest: $honest,
            alone: |meter, seeds, description, entries| {
                meter.begin(Phase::Keygen);
                let mut relay = $relay(description).map_err(demo::err)?;
                let moves = meter.round_by_value(&[ME], vec![()], To::All(&[]), |i, (), _| {
                    form::KeyGen::start(&own(seeds)[i], i as u16 + 1, description, &seeds.get("run", i, 0))
                });
                let (mut state, mut entry) = all(moves).map_err(demo::silent)?.remove(0);
                let mut reply = |round: usize, entry| {
                    let mut values = entries[round].clone();
                    values[ME] = entry;
                    relay.round(&values).map_err(demo::err)
                };
                for round in 0..7 {
                    let request = reply(round, entry)?;
                    let moves =
                        meter.round_by_value(
                            &[ME],
                            vec![state],
                            To::All(&request),
                            |_, k, m| match demo::ran(k.on_reply(m))? {
                                form::Next::Send(k, e) => Ok((*k, e)),
                                form::Next::Done(..) => Err(Abort::Refused),
                            },
                        );
                    (state, entry) = all(moves).map_err(demo::silent)?.remove(0);
                }
                let request = reply(7, entry)?;
                let done =
                    meter.deliver_by_value(&[ME], vec![state], To::All(&request), |_, k, m| match demo::ran(
                        k.on_reply(m),
                    )? {
                        form::Next::Done(_, record, certificate) => Ok((record, certificate)),
                        form::Next::Send(..) => Err(Abort::Refused),
                    });
                Ok(all(done).map_err(demo::silent)?.remove(0))
            },
            check: |d, r, c| form::check_record(d, r, c).map(drop),
            takes: |seeds, d| {
                let start = form::KeyGen::start(&own(seeds)[ME], ME as u16 + 1, d, &seeds.get("run", ME, 0));
                [start.is_ok(), $relay(d).is_ok()]
            },
            dealt: |meter, row, seeds| {
                let (everyone, mut trusted): (Vec<usize>, _) = ((0..10).collect(), enrolments(seeds));
                meter.begin(Phase::Keygen);
                let keys =
                    meter.round(&everyone, &mut trusted, To::All(&[]), |_, e, _| Ok::<_, Abort>(e.clone()));
                let keys = all(keys).map_err(demo::silent)?;
                let (record, parcels) =
                    form::deal(row, &keys, &seeds.get("dealer", 0, 0)).map_err(demo::err)?;
                // The record travels too, so that Load reads altered records.
                let sent = [&record[..], &parcels[ME]].concat();
                let loaded = meter.deliver(&[ME], &mut [(); 10], To::All(&sent), |i, _, m| {
                    let (got, parcel) = m.split_at(m.len().min(record.len()));
                    let (seed, loads): (_, Loads) = (own(seeds)[i], $loads);
                    let end = form::Signer::load(row, &seed, i as u16 + 1, got, &trusted, parcel).err();
                    assert!(loads(row, &seed, i as u16 + 1, got, &trusted, parcel).iter().all(|x| *x == end));
                    end.map_or(Ok(()), Err)
                });
                all(loaded).map(drop).map_err(demo::silent)
            },
        }
    }};
}

fn forms() -> [Form; 2] {
    [
        form!(
            rime_wider,
            form::Relay::new,
            |meter, row, seeds| {
                let (g, parties) = demo::keygen(meter, row, seeds, 0).unwrap();
                demo::sign_all(&mut Meter::new(10), row, &g, &parties, 1, seeds, true).unwrap();
            },
            |row, seed, i, record, keys, parcel| {
                let sets = [demo::signer_set(row, 0), demo::signer_set(row, 1)];
                let checking =
                    |count| parts::load_checking(row, seed, i, record, keys, parcel, &sets[..count]).err();
                vec![parts::load(row, seed, i, record, keys, parcel).err(), checking(1), checking(2)]
            }
        ),
        form!(
            rime_wider::bound,
            form::relay,
            |meter, row, seeds| {
                let (g, parties) = runs::keygen(meter, row, seeds, 0).unwrap();
                runs::sign(&mut Meter::new(10), &g, &parties, demo::signer_set(row, 0), 1, seeds).unwrap();
            },
            |row, seed, i, record, keys, parcel| {
                let set = demo::signer_set(row, 0);
                vec![bound::Signer::load_checking(row, seed, i, record, keys, parcel, set).err()]
            }
        ),
    ]
}

/// A generated key, with all that its run sent.
struct Key {
    mark: [u8; 8],
    description: Vec<u8>,
    entries: Entries,
    certified: Certified,
}

fn mark(seeds: Seeds) -> [u8; 8] {
    seeds.get("key", 0, 0)
}

fn key(form: &Form, row: &Row, seeds: Seeds) -> Key {
    let log = Rc::new(RefCell::new(vec![vec![Vec::new(); 10]; 8]));
    let (mut meter, kept) = (Meter::new(10), log.clone());
    meter.tamper(move |hop, message| {
        if hop.from_party {
            kept.borrow_mut()[hop.step][hop.party] = message.clone();
        }
        Some(message)
    });
    (form.honest)(&mut meter, row, seeds);
    let (description, entries) = ((form.describe)(row, &enrolments(seeds)).unwrap(), log.take());
    let certified = (form.alone)(&mut Meter::new(10), seeds, &description, &entries).unwrap();
    Key { mark: mark(seeds), description, entries, certified }
}

/// For each form and row, a key on each of a campaign's two sets of seeds, so that a replay brings another key's values.
static KEYS: LazyLock<Vec<(Form, [Key; 2])>> = LazyLock::new(|| {
    let both =
        |form: &Form, row: &Row| ["hostile/first", "hostile/second"].map(|s| key(form, row, Seeds::Fixed(s)));
    let each = |row: Row| forms().map(|form| (both(&form, &row), form));
    rows().into_iter().flat_map(each).map(|(keys, form)| (form, keys)).collect()
});

fn on(keys: &[Key; 2], seeds: Seeds) -> &Key {
    keys.iter().find(|k| k.mark == mark(seeds)).unwrap()
}

#[test]
fn a_party_of_key_generation_refuses_each_change() {
    for (form, keys) in KEYS.iter() {
        let run = |meter: &mut Meter, seeds| {
            let key = on(keys, seeds);
            let certified = (form.alone)(meter, seeds, &key.description, &key.entries)?;
            assert!(certified == key.certified, "a party holds another record or certificate");
            Ok::<_, String>(())
        };
        assert_refused(campaign_for(6, || Meter::new(10), run));
    }
}

#[test]
fn a_relying_party_refuses_each_change_of_record_and_certificate() {
    for (form, keys) in KEYS.iter() {
        let run = |meter: &mut Meter, seeds| {
            let key = on(keys, seeds);
            meter.begin(Phase::Keygen);
            let mut carry = |m: &[u8]| {
                let got = meter.deliver(&[0], &mut [()], To::All(m), |_, _, m| Ok::<_, Abort>(m.to_vec()));
                all(got).map_err(demo::silent)
            };
            let (record, certificate) =
                (carry(&key.certified.0)?.remove(0), carry(&key.certified.1)?.remove(0));
            (form.check)(&key.description, &record, &certificate).map_err(demo::err)
        };
        assert_refused(campaign_for(0, || Meter::new(1), run));
    }
}

/// A description comes on a channel that its readers trust, so a change may give another one that they take. The
/// record of the true one then fails its check.
#[test]
fn a_changed_description_causes_no_panic_and_passes_no_record() {
    for (form, keys) in KEYS.iter() {
        let run = |meter: &mut Meter, seeds| {
            let key = on(keys, seeds);
            meter.begin(Phase::Keygen);
            let got = meter.deliver(&[0], &mut [()], To::All(&key.description), |_, _, d| {
                let [party, relay] = (form.takes)(seeds, d);
                assert!(relay || !party, "a party takes what the relay refuses");
                (form.check)(d, &key.certified.0, &key.certified.1)
            });
            all(got).map_err(demo::silent)
        };
        assert_refused(campaign_for(3, || Meter::new(1), run));
    }
}

#[test]
fn the_dealers_path_refuses_each_change() {
    for row in rows() {
        for form in forms() {
            let run = |meter: &mut Meter, seeds| (form.dealt)(meter, &row, seeds);
            assert_refused(campaign_for(4, || Meter::new(10), run));
        }
    }
}

#[test]
fn sessions_with_group_estimates_refuse_or_bear_each_change() {
    let ([_, row], seeds) = (rows(), Seeds::Fixed("hostile/first"));
    let (g, parties) = demo::keygen_dealt(&mut Meter::new(10), &row, seeds, 0).unwrap();
    let run = |meter: &mut Meter, seeds| demo::sign_all(meter, &row, &g, &parties, 1, seeds, true);
    campaign_for(5, || Meter::new(10), run).assert_clean();
    let (g, parties) = runs::keygen_dealt(&mut Meter::new(10), &row, seeds, 0, None).unwrap();
    let run = |meter: &mut Meter, seeds| runs::sign(meter, &g, &parties, 0b111, 1, seeds);
    campaign_for(5, || Meter::new(10), run).assert_clean();
}

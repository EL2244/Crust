//! What a user and a host must compare (specification, sections 8 and 12). These duties lie outside the crate, so
//! each play holds the user or the host in a few lines, with the duty kept and dropped. An unfit run has corrupt
//! helpers alone. All steps of honest parties are real.
#[path = "support/keygen.rs"]
mod support;
use attacks_gyre_helped::judge::{KEY, key, report};
use attacks_gyre_helped::run;
use gyre_helped::hash::Digest;
use gyre_helped::key::{HelperKey, HolderKey, N1, Public};
use gyre_helped::keygen::{self, Committee, Party, Step};
use gyre_helped::pack::{Geometry, point};
use gyre_helped::prepare::Preparer;
use harness::Meter;
use std::collections::HashMap;
use support::*;

/// A report: the public key, the shape and the digest of all parties.
type Report = (Vec<u8>, [usize; 6], Digest);

/// The digest of the parties on the named machines, by the crate's call.
fn named(c: &Committee, machines: &[usize]) -> Digest {
    keygen::parties(c, &list(machines)).unwrap()
}

/// The user takes the key that T holders report, if the reports fit its record, with or without the parties.
fn user(reports: &[Report], c: &Committee, record: &[usize], with_parties: bool) -> Option<Vec<u8>> {
    let fits =
        |r: &Report| r.0 == reports[0].0 && r.1 == c.shape() && (!with_parties || r.2 == named(c, record));
    (reports.len() >= c.threshold && reports.iter().all(fits)).then(|| reports[0].0.clone())
}

// The user's record names helpers 0 to 2 and holders 3 to 5. The same holders join a run with other helpers, which
// send a key of their own, or follow all steps and read s1 from their points.
#[test]
fn holders_report_in_good_faith_a_key_of_unfit_helpers() {
    let c = Committee::setting_b(3, 2, 3, 1, 1, 1).unwrap();
    let reports = |holders: &[Party], machines: &[usize]| -> Vec<Report> {
        let said = |p: &Public| (p.pk().clone(), p.shape(), named(&c, machines));
        holders.iter().map(|h| said(h.public().unwrap())).collect()
    };
    let play = |reports: &[Report], with: bool, s1: &[u32]| {
        user(reports, &c, &first(6), with).map_or("the user refuses", |pk| key(&pk, s1))
    };
    let (machines, (rho, s1, t)) = ([100, 101, 102, 3, 4, 5], own_key());
    let chosen = reports(&unfit_run(&c, &machines, (&rho, &t), &[0; 64], None).unwrap(), &machines);
    report("a chosen key, the user compares key and shape", play(&chosen, false, &s1), KEY);
    report("a chosen key, the user compares the parties too", play(&chosen, true, &s1), "the user refuses");
    let mut run = start(&c, &machines).unwrap();
    let record = drive(&c, &mut run, &mut same, &mut same).unwrap();
    let (listed, name) = (list(&machines), name(&c, &list(&machines)));
    let point_of = |a: usize| {
        let taken = [Step::Keys, Step::Ciphers].map(|s| at(&record, a, s).0);
        let links = links(a, &name, &listed, (&lasting(100 + a), &fresh(100 + a)), taken).unwrap();
        unmask(&c, a, &[0, 1], |j| links.run[3 + j], &name, at(&record, a, Step::Products).1)
    };
    let s1 = columns_at(0, &[point(0), point(1)], &[&point_of(0)[..N1], &point_of(1)[..N1]]);
    let known = reports(&run[3..], &machines);
    report("a whole run, the user compares key and shape", play(&known, false, &s1), KEY);
    report("a whole run, the user compares the parties too", play(&known, true, &s1), "the user refuses");
    report("a whole run, a test signature", test_signature(&keys_of(&mut run), &[0, 1]), "signs");
}

// The twin: the reports of the run on record pass.
#[test]
fn the_user_takes_the_key_of_the_run_on_record() {
    let c = Committee::setting_b(3, 2, 3, 1, 1, 1).unwrap();
    let mut fit = start(&c, &first(6)).unwrap();
    drive(&c, &mut fit, &mut same, &mut same).unwrap();
    let said = |p: &Public| (p.pk().clone(), p.shape(), named(&c, &first(6)));
    let reports: Vec<Report> = fit[3..].iter().map(|h| said(h.public().unwrap())).collect();
    assert!(user(&reports, &c, &first(6), true).is_some());
}

/// The name under which a host files a record, from the public data, the role (1 holder, 2 helper) and the number.
type Filing = fn(&Public, u8, usize) -> Vec<u8>;
const BY_KEY: Filing = |p, _, _| p.pk().clone();
const BY_KID: Filing = |p, _, _| p.kid().to_vec();
const NO_KID: Filing = |p, role, number| [&p.pk()[..], &[role, number as u8]].concat();
const NO_ROLE: Filing = |p, _, number| [&p.kid()[..], &[number as u8]].concat();
const NO_NUMBER: Filing = |p, role, _| [&p.kid()[..], &[role]].concat();
const WHOLE: Filing = |p, role, number| [&p.kid()[..], &[role, number as u8]].concat();

/// The second party of a host.
enum Second {
    Helper1,
    Holder0,
    /// Holder 0 of an unfit run that ends at the same public key.
    Unfit,
}

/// A key at 2 of 3 on five helpers. One host runs helper 0 or holder 0, and a second party. It files each record as
/// it comes, and then loads the first.
fn host(filing: Filing, helper: bool, second: Second) -> &'static str {
    let c = Committee::setting_b(3, 2, 5, 2, 1, 1).unwrap();
    let mut parties = start(&c, &first(8)).unwrap();
    drive(&c, &mut parties, &mut same, &mut same).unwrap();
    let (keys, guard, mut store) = (keys_of(&mut parties), [1; 32], HashMap::new());
    let p = &keys.public;
    let own = if helper { keys.helpers[0].store(p, &guard) } else { keys.holders[0].store(p, &guard) };
    let at = filing(p, 1 + u8::from(helper), 0);
    store.insert(at.clone(), own.unwrap());
    match second {
        Second::Helper1 => store.insert(filing(p, 2, 1), keys.helpers[1].store(p, &guard).unwrap()),
        Second::Holder0 => store.insert(filing(p, 1, 0), keys.holders[0].store(p, &guard).unwrap()),
        Second::Unfit => {
            let (c, machines) =
                (Committee::setting_b(1, 1, 2, 0, 1, 1).unwrap(), [100, 101, 5 * usize::from(!helper)]);
            let mut holder = unfit_run(&c, &machines, (p.rho(), p.t()), &[0; 64], None).unwrap();
            let (held, other) = (holder[0].holder_key().unwrap(), holder[0].take_public().unwrap());
            assert!(other.pk() == p.pk() && other.kid() != p.kid());
            store.insert(filing(&other, 1, 0), held.store(&other, &guard).unwrap())
        }
    };
    if !helper {
        return HolderKey::load(&guard, &p.kid(), 0, &store[&at])
            .map_or("the load fails", |_| "the share loads");
    }
    // A batch takes all helpers, so it waits for this key.
    let Some((_, loaded)) = HelperKey::load(&guard, &p.kid(), 0, &store[&at]) else {
        return "the load fails";
    };
    let all = [loaded].into_iter().chain(keys.helpers[1..].iter().map(|k| k.copy()));
    let mut helpers: Vec<_> = all.map(|k| Preparer::for_key(p, k, [1; 32], &[2; 32], 1).unwrap()).collect();
    run::batch(&mut Meter::new(5), &Geometry::new(5, 2, 1).unwrap(), &mut helpers, &[1; 32]).unwrap();
    "a batch passes"
}

#[test]
fn a_store_without_kid_role_or_number_loses_a_record() {
    let (lost, passes) = ("the load fails", "a batch passes");
    report("helper 0 and an unfit run, by public key", host(BY_KEY, true, Second::Unfit), lost);
    report("helper 0 and an unfit run, by all three", host(WHOLE, true, Second::Unfit), passes);
    report(
        "holder 0 and an unfit run, by public key, role and number",
        host(NO_KID, false, Second::Unfit),
        lost,
    );
    report("holder 0 and an unfit run, by all three", host(WHOLE, false, Second::Unfit), "the share loads");
    report("helpers 0 and 1, by kid", host(BY_KID, true, Second::Helper1), lost);
    report("helpers 0 and 1, by kid and role", host(NO_NUMBER, true, Second::Helper1), lost);
    report("helpers 0 and 1, by all three", host(WHOLE, true, Second::Helper1), passes);
    report("helper 0 and holder 0, by kid and number", host(NO_ROLE, true, Second::Holder0), lost);
    report("helper 0 and holder 0, by all three", host(WHOLE, true, Second::Holder0), passes);
}

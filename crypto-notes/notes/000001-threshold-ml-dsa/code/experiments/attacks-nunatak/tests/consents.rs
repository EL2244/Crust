//! Records and consents. In a generated key one signer is corrupt, the other runs on the machine under attack, and
//! the dealer is honest. A second owner, who has pk alone, imports a false share to this machine beside two
//! strangers, or two strangers end a generation there under pk. The machine's operator has given these jobs.
use attacks_nunatak::group::{Host, ROLES};
use attacks_nunatak::hosts::{self, Machine, Origin, Rule};
use attacks_nunatak::insider::Insider;
use attacks_nunatak::links::Links;
use attacks_nunatak::report;
use attacks_nunatak::runs::{Setting, under_any_key};
use harness::seed::Seeds;
use nunatak::keygen::Job;
use std::collections::BTreeSet;

const SEEDS: Seeds = Seeds::Fixed("attacks-nunatak/consents");
const OTHERS: Seeds = Seeds::Fixed("attacks-nunatak/consents/others");
const SIGNERS: [usize; 2] = [ROLES.first, ROLES.second];

/// The group after its key generation, with the true share of the honest signer at place 0 of the machine.
fn group(honest: usize, dropped: &[Rule]) -> (Insider, Machine, Host) {
    let links = Links::signed(SEEDS);
    let mut run =
        hosts::rounds(Job::Generate(ROLES), hosts::generators(&links, SEEDS, 0), |_, _, _| ()).unwrap();
    let mut machine = Machine::new(&links.secrets[honest], dropped);
    machine.keep(run.deliver(honest).unwrap(), &links.keys, Origin::Generated, run.sid).unwrap();
    machine.cleared_by(0, &links);
    (Insider::new(&run.deliver(1 - honest).unwrap()), machine, Host::start(&run.deliver(2).unwrap(), SEEDS))
}

/// The list with the machine at its number and strangers at the two others.
fn among_strangers(honest: usize) -> Links {
    hosts::mixed(&Links::signed(OTHERS), &Links::signed(SEEDS), &[honest])
}

/// The import from pk alone. It gives the place of the false share, if the machine keeps it.
fn false_import(machine: &mut Machine, honest: usize, pk: &[u8]) -> Option<usize> {
    let (links, mut seeds) = (among_strangers(honest), [OTHERS; 3]);
    seeds[honest] = SEEDS;
    let bytes: Vec<Vec<u8>> = (0..3).map(|i| hosts::from_pk_alone(pk, i)).collect();
    let mut run =
        hosts::rounds(Job::Import, hosts::importers(&bytes, &links, seeds, 1), |_, _, _| ()).unwrap();
    let place =
        machine.keep(run.deliver(honest).unwrap(), &links.keys, Origin::Imported("second"), run.sid)?;
    machine.cleared_by(place, &links);
    Some(place)
}

/// The generation that the strangers end under pk. The machine's source and lasting secret are those of this run,
/// and the strangers read neither.
fn false_generation(machine: &mut Machine, honest: usize, pk: &[u8]) -> Option<usize> {
    let setting = Setting { links: among_strangers(honest), ..Setting::generation(ROLES, OTHERS) };
    let (share, sid) = under_any_key(&setting, honest, [(1, 1); 3], pk, &[0; 1536]).unwrap();
    let place = machine.keep(share, &setting.links.keys, Origin::Generated, sid)?;
    machine.cleared_by(place, &setting.links);
    Some(place)
}

type Road = fn(&mut Machine, usize, &[u8]) -> Option<usize>;

/// The application consents to a message for the false share, and the corrupt signer asks the true share for it.
fn consent_for_the_false_share(road: Road, honest: usize, dropped: &[Rule], restarts: bool) -> &'static str {
    let (mut corrupt, mut machine, dealer) = group(honest, dropped);
    restarts.then(|| machine.restart());
    let Some(place) = road(&mut machine, honest, &corrupt.pk) else { return "the false share is refused" };
    restarts.then(|| machine.restart());
    machine.consent(place, b"for the other list");
    let mut process = machine.process(0, SEEDS).unwrap();
    if !machine.consented(&mut process, b"for the other list") {
        return "no consent at the true share";
    }
    machine.sign(&mut process, &mut corrupt, &dealer, b"for the other list").unwrap();
    "a signature under the true key"
}

#[test]
fn a_consent_for_a_false_share() {
    for (dropped, expected) in [
        (&[][..], "the false share is refused"),
        (&[Rule::OneRecord], "no consent at the true share"),
        (&[Rule::ConsentNamesShare], "the false share is refused"),
        (&[Rule::OneRecord, Rule::ConsentNamesShare], "a signature under the true key"),
    ] {
        for (name, road) in [("import", false_import as Road), ("generation", false_generation)] {
            for honest in SIGNERS {
                let outcome = consent_for_the_false_share(road, honest, dropped, false);
                report(
                    &format!("false {name}, honest E{}, dropped {dropped:?}", honest + 1),
                    outcome,
                    expected,
                );
            }
        }
    }
}

/// The machine restarts before the false import and after it.
#[test]
fn a_store_that_keeps_no_names_over_a_restart() {
    for (dropped, restarts, expected) in [
        (&[][..], true, "the false share is refused"),
        (&[Rule::NamesStored], false, "the false share is refused"),
        (&[Rule::NamesStored], true, "a signature under the true key"),
    ] {
        let outcome = consent_for_the_false_share(false_import, ROLES.second, dropped, restarts);
        report(&format!("dropped {dropped:?}, restarts {restarts}"), outcome, expected);
    }
}

/// The machine keeps both shares, and offers the approval that the false share made to the process of the true one.
#[test]
fn an_approval_made_on_a_false_share() {
    let (mut e1, mut machine, dealer) = group(ROLES.second, &[Rule::OneRecord]);
    let place = false_import(&mut machine, ROLES.second, &e1.pk).unwrap();
    let [mut process, other] = [0, place].map(|at| machine.process(at, SEEDS).unwrap());
    let mut approval = other.host.party.approve(ROLES, b"", b"for the other list").unwrap();
    let ended =
        hosts::signed(&mut e1, &mut process.host, &dealer, &mut approval, b"for the other list", || ());
    let outcome =
        ended.map_or_else(|why| format!("refused, {why:?}"), |_| "a signature under the true key".into());
    report("a host that keeps both shares and moves the approval", &outcome, "refused, Order");
}

/// One consent. Twice the corrupt signer asks for two processes on the share, and has each take the consent before
/// it lets one sign. Once the last signature is out the power fails, or the processes end in order.
#[test]
fn further_processes_on_one_consent() {
    for (dropped, cut, expected) in [
        (&[][..], true, 1),
        (&[Rule::OneProcess], false, 2),
        (&[Rule::StruckOnDisk], false, 2),
        (&[Rule::StruckFirst], false, 1),
        (&[Rule::StruckFirst], true, 2),
    ] {
        for honest in SIGNERS {
            let (mut corrupt, mut machine, dealer) = group(honest, dropped);
            machine.consent(0, b"once");
            let mut signatures = BTreeSet::new();
            for _ in 0..2 {
                let mut running: Vec<_> = (0..2).filter_map(|_| machine.process(0, SEEDS)).collect();
                running.retain_mut(|p| machine.consented(p, b"once"));
                signatures
                    .extend(running.iter_mut().flat_map(|p| machine.sign(p, &mut corrupt, &dealer, b"once")));
                if !cut {
                    machine.settle();
                }
                machine.restart();
            }
            let play = format!("honest E{}, dropped {dropped:?}, power cut {cut}", honest + 1);
            report(&play, &format!("signatures {}", signatures.len()), &format!("signatures {expected}"));
        }
    }
}

/// A limit under all rules. The network hands the last delivery to the corrupt member first, which then knows pk.
#[test]
fn a_false_share_that_is_stored_first_bars_the_true_one() {
    for (first, expected) in [(false, "the true share is kept"), (true, "the true share is refused")] {
        let links = Links::signed(SEEDS);
        let callers = hosts::generators(&links, SEEDS, 0);
        let mut run = hosts::rounds(Job::Generate(ROLES), callers, |_, _, _| ()).unwrap();
        let mut machine = Machine::new(&links.secrets[1], &[]);
        let corrupt = run.deliver(0).unwrap();
        if first {
            false_import(&mut machine, 1, corrupt.pk()).unwrap();
        }
        let kept = machine.keep(run.deliver(1).unwrap(), &links.keys, Origin::Generated, run.sid);
        let outcome = if kept.is_some() { "the true share is kept" } else { "the true share is refused" };
        report(&format!("false import first {first}"), outcome, expected);
    }
}

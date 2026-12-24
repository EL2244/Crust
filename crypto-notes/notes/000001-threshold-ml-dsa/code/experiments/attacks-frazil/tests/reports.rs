//! Reports, origins and approvals of Frazil beside lists that the adversary holds. Each play stands beside the test
//! that the specification asks of a reader or a host.
#[path = "../../../frazil/tests/common/mod.rs"]
mod common;
mod record;

use attacks_frazil::{each, forges, outcome};
use common::play::Play;
use common::{World, keys};
use frazil::key::{CAPS, Group, Share};
use frazil::keygen::{Host, Keygen};
use frazil::profile::{Form, Profile};
use frazil::{Abort, Approval, Party, view};
use harness::meter::{Meter, Phase};
use harness::seed::{Seeds, fixed};
use mldsa::Set::MlDsa65;
use mldsa::ring;
use record::*;
use seed_engine::keys::{Keys, Long, Origin, Report, Terms};
use seed_engine::program::{Ring, members};
use seed_engine::setup::{self, Setup};
use seed_engine::{Set, fq, large, rule, wire};
use std::collections::HashMap;

const SEEDS: Seeds = Seeds::Fixed("reports");

/// The lasting ML-KEM keys of these machines.
fn kems(machines: &[usize]) -> Vec<Vec<u8>> {
    machines.iter().map(|&m| setup::kem_key(&SEEDS.get("kem", m, 0))).collect()
}

/// A set-up among these machines, on fresh bytes for this run.
fn set_up(p: &Profile, machines: &[usize], run: u64) -> keys::Listed {
    let kems = kems(machines);
    let terms =
        Terms { n: p.n, f: p.f, holders: setup::holders(&kems).unwrap(), long: Long::Aes, slots: p.slots };
    let first = |(j, &m): (usize, &usize)| {
        Setup::new(&terms, j, &kems, &SEEDS.get("kem", m, 0), &SEEDS.get("set-up", m, run)).unwrap()
    };
    let (mut states, mut sent): (Vec<_>, Vec<_>) = machines.iter().enumerate().map(first).unzip();
    for round in 1..setup::ROUNDS {
        let replies = setup::relay(&terms, round, &sent).unwrap();
        (states, sent) = states.into_iter().zip(&replies).map(|(x, r)| x.step(r).unwrap()).unzip();
    }
    let replies = setup::relay(&terms, setup::ROUNDS, &sent).unwrap();
    (states.into_iter().zip(&replies).map(|(x, r)| x.finish(r).unwrap()).collect(), kems)
}

fn generate(p: &Profile, on: &keys::Listed, run: u64) -> Vec<Share> {
    let mut m = Meter::new(p.n);
    m.begin(Phase::Keygen);
    keys::generate(&mut m, p, on, Seeds::Run(run)).unwrap()
}

/// Whether the shares of these holders give the key of their group.
fn read(shares: &[Share], holders: Set) -> bool {
    let mut s = vec![0; 1280];
    for j in members(holders) {
        let by = fq::lagrange_at(holders, j, 1);
        s.iter_mut().zip(&shares[j].points().0[0]).for_each(|(x, y)| *x = ring::add(*x, ring::mul(by, *y)));
    }
    forges(shares[0].group().pk(), shares[0].group().t(), &s)
}

/// The tests that a reader makes on a group and its reports, against its own record. It names those that fail. The
/// specification asks for all five.
fn tests(reports: &[Report], g: &Group, (p, machines): (&Profile, &[usize])) -> String {
    let all = |test: &dyn Fn(&Report) -> bool| reports.iter().all(test);
    let ends = [
        ("count", reports.len() == machines.len()),
        ("kid and tr", all(&|x| (x.kid, x.tr) == (g.kid, *g.tr()))),
        ("holders", all(&|x| Some(x.holders) == setup::holders(&kems(machines)))),
        ("profile", all(&|x| x.profile == p.encode())),
        ("origins", all(&|x| (x.keys, x.shares) == (Origin::Run, Origin::Run))),
    ];
    let failed: Vec<_> = ends.iter().filter(|x| !x.1).map(|x| x.0).collect();
    if failed.is_empty() {
        "the reports pass all tests".into()
    } else {
        format!("the reports fail on {}", failed.join(" and "))
    }
}

fn reports(shares: &[Share], keys: &[Keys], count: usize) -> Vec<Report> {
    (0..count).map(|j| shares[j].report(&keys[j]).unwrap()).collect()
}

/// Machines 0 and 1 are honest. The record of the reader lists 0, 1 and 2, and a second list adds 3 and 4.
#[test]
fn members_of_a_list_report_the_key_of_a_larger_one() {
    let play = |&form: &Form| {
        let (p, big) = (row(form, (3, 3, 1)), row(form, (5, 5, 2)));
        let (own, other) = (set_up(&p, &[0, 1, 2], 1), set_up(&big, &[0, 1, 2, 3, 4], 2));
        let (fit, false_key) = (generate(&p, &own, 1), generate(&big, &other, 2));
        format!(
            "{}: the key of the list of five: {}; its three cheaters sign: {}. The key of the list of three: {}; its cheater signs: {}. Keys of the list of three under a record with another machine are {}",
            named(&p),
            tests(&reports(&false_key, &other.0, 3), false_key[0].group(), (&p, &[0, 1, 2])),
            read(&false_key, 0b11100),
            tests(&reports(&fit, &own.0, 3), fit[0].group(), (&p, &[0, 1, 2])),
            read(&fit, 0b100),
            word(&Keygen::new(&p, &own.0[0], &kems(&[0, 1, 7]), &[1; 64])),
        )
    };
    outcome("reports-larger-list", &each(&[Form::Three, Form::Two], play));
}

/// The lines are meant for a higher bound on cheaters than that of the run.
fn lower_degree(name: &str, (meant, run): (Cell, Cell)) {
    let (meant, p, all): (_, _, Vec<_>) =
        (row(Form::Three, meant), row(Form::Three, run), (0..run.1).collect());
    let on = set_up(&p, &all, 3);
    let shares = generate(&p, &on, 3);
    let line = format!(
        "lines meant for {}, and a run at {}: {}; {} cheaters sign: {}; {} sign: {}",
        named(&meant),
        named(&p),
        tests(&reports(&shares, &on.0, p.n), shares[0].group(), (&meant, &all)),
        p.f + 1,
        read(&shares, p.arc(p.n - p.f - 1, p.f + 1)),
        p.f,
        read(&shares, p.arc(p.n - p.f, p.f)),
    );
    outcome(name, &[line]);
}

#[test]
fn the_digest_of_the_holders_does_not_name_the_degree() {
    lower_degree("reports-lower-degree", ((13, 13, 6), (9, 13, 4)));
}

/// The keys of holder 0 of a list of three, from the keys of the two others.
fn rebuilt(keys: &[Keys]) -> Keys {
    let mut b = keys[1].encode().to_vec();
    let parts = [
        keys[1].pair_key(0),
        keys[2].pair_key(0),
        keys[2].seed(0b010).unwrap(),
        keys[1].seed(0b100).unwrap(),
    ];
    b[67] = 0;
    b[132..260].copy_from_slice(parts.as_flattened());
    Keys::forged(&b)
}

/// Key generation of an honest machine at number 0 beside two cheaters, who reply with the rho and t of a given group.
/// They run its code on the rebuilt keys, with the blinds and pads of target 0 toward all, which shows the message that
/// it keeps at Verdict. If fit is not set they send the plain sum.
fn impostor(
    p: &Profile,
    (keys, kems): &keys::Listed,
    aim: &Group,
    run: u64,
    fit: bool,
) -> Result<Share, Abort> {
    let (copy, mut host) = (rebuilt(keys), Host::new(p, &keys[0].terms, &keys[0].name)?);
    let start = |j: usize| Keygen::new(p, &keys[j], kems, &SEEDS.get("salt", j, run)).unwrap();
    let (mut parties, mut sent): (Vec<_>, Vec<_>) = (0..3).map(start).unzip();
    let (mut clone, mut echo) = Keygen::new(p, &copy, kems, &[1; 64])?;
    clone.leave_out(rule::OWN_SALT | rule::BLIND_TARGET | rule::VERDICT_TARGET, CAPS);
    for round in 0.. {
        let mut replies = host.round(&sent)?;
        let ((plan, l), mut at) = (host.layout(), 0);
        let mut put = |x, bytes: &[u8]| {
            let place = plan.place_of_public(x);
            for v in (0..3).filter(|_| round == plan.round(place) + 1) {
                replies[v][plan.reply_at(place, v)].copy_from_slice(bytes);
            }
        };
        put(l.rho, &aim.pk()[..32]);
        for &(wire, shown) in &l.t {
            let mut bytes = Vec::new();
            wire::put_values(&mut bytes, &aim.t().as_flattened()[at..at + plan.count(wire)], 23);
            put(shown, &bytes);
            at += plan.count(wire);
        }
        if parties[0].waits_for_verdict() {
            let (mut reply, mut rest) = (Vec::new(), &echo[..]);
            for ring in plan.rings() {
                let part;
                (part, rest) = rest.split_at(ring.bytes(1));
                match ring {
                    Ring::K => reply.extend(part),
                    Ring::F => wire::put_f(&mut reply, &fq::F::ZERO.minus(&wire::take_f(part)?)),
                    _ => large::Six::default().minus(&large::Six::decode(part)?).encode(&mut reply),
                }
            }
            return parties.remove(0).finish(
                &keys[0],
                if fit { &reply } else { &replies[0] },
                &SEEDS.get("own", 0, run),
            );
        }
        echo = clone.step(&copy, &replies[0])?;
        sent = (0..3).map(|j| parties[j].step(&keys[j], &replies[j])).collect::<Result<_, _>>()?;
    }
    unreachable!()
}

/// Both honest machines of a list of three also hold a record from a list with two strangers, and their applications
/// approve a message for that record alone. A host files this approval under a name of the record, and at a List for its
/// share on the list of three it takes what is filed under the name of this share.
#[test]
fn an_approval_that_is_filed_by_public_key_crosses_from_an_impostor() {
    let play = |&form: &Form| {
        let p = row(form, (3, 3, 1));
        let (own, third) = (set_up(&p, &[0, 1, 2], 4), set_up(&p, &[7, 8, 9], 6));
        let (shares, elsewhere) = (generate(&p, &own, 4), generate(&p, &third, 6));
        let g = shares[0].group().clone();
        let plant = |aim: &Group, machine: usize| {
            let other = set_up(&p, &[machine, 7, 8], 5);
            let (run, share) =
                (0..8).find_map(|run| Some((run, impostor(&p, &other, aim, run, true).ok()?))).unwrap();
            (share.group().clone(), impostor(&p, &other, aim, run, false))
        };
        let [planted, apart] = [&g, elsewhere[0].group()].map(|aim| [plant(aim, 0), plant(aim, 1)]);
        let signs = |records: [&Group; 2], approval: &dyn Fn(&Group, &[u8]) -> Option<Approval>| {
            let again = |(s, k): (&Share, &Keys)| (Share::decode(&s.encode()).unwrap(), keys::again(k));
            let (all, keys) = shares.iter().zip(&own.0).map(again).unzip();
            let mut w = World::of(all, keys, SEEDS, (0, 0));
            let (r, table, message) =
                (batch(&mut w, order(&p, 8, 0)), view::offsets(&g), b"for the other record");
            let one = |a: usize| -> Result<bool, Abort> {
                let mut play = Play::new(&w, 7, message, r.name(a), &[(r.name(a), r.name(a))]);
                for j in 0..3 {
                    let word = if j < 2 {
                        approval(records[j], message)
                    } else {
                        Approval::new(&g, 7, b"", message)
                    };
                    play.answers[j] = Some(w.parties[j].sign(word, &play.out)?);
                }
                play.read(&w);
                play.go(&mut w, 1)?;
                if form == Form::Three {
                    play.go(&mut w, 0)?;
                }
                let (picked, z) = (pick(&w, &table, &play, 0).unwrap(), play.opened[0].1.as_ref());
                Ok(z.is_some_and(|z| signature(&g, message, &picked, z).is_some()))
            };
            let end = (0..8).map(one).find(|x| *x != Ok(false)).unwrap();
            if end.is_ok() { "a signature under the true key".into() } else { word(&end) }
        };
        let by_key = |x: &Group, m: &[u8]| Approval::new(&g, 7, b"", m).filter(|_| x.pk() == g.pk());
        let by_kid = |x: &Group, m: &[u8]| Approval::new(&g, 7, b"", m).filter(|_| x.kid == g.kid);
        let (records, others) = ([&planted[0].0, &planted[1].0], [&apart[0].0, &apart[1].0]);
        format!(
            "{}: the planted records have the public key and t: {}, and the kid: {}; the plain sum at Verdict is {}. Filed by public key: {}; by kid: {}; formed from the planted group: {}; by public key, with records under another key: {}",
            named(&p),
            records.iter().all(|x| x.pk() == g.pk() && x.t() == g.t()),
            records.iter().any(|x| x.kid == g.kid),
            word(&planted[0].1),
            signs(records, &by_key),
            signs(records, &by_kid),
            signs(records, &|x, m| Approval::new(x, 7, b"", m)),
            signs(others, &by_key),
        )
    };
    outcome("reports-impostor", &each(&[Form::Three, Form::Two], play));
}

/// The network changes one message on each panel of t on its way to the host, so that the sums give A s_1 + s_2 for a
/// key of its own. The holders get the replies of this host, or if apart is set those of a relay on the true messages.
fn moved(p: &Profile, changes: bool, apart: bool, run: u64) -> Option<String> {
    let (machines, mut s1, mut s2): (Vec<_>, _, _) = ((0..p.n).collect(), [[0; 256]; 5], [[0; 256]; 6]);
    assert!(mldsa::sample::expand_s(MlDsa65, &fixed("own key", 0), &mut s1, &mut s2));
    let (keys, kems) = set_up(p, &machines, 6);
    let [mut host, mut relay] = [0, 1].map(|_| Host::new(p, &keys[0].terms, &keys[0].name).unwrap());
    let start = |j: usize| Keygen::new(p, &keys[j], &kems, &SEEDS.get("salt", j, run)).unwrap();
    let (mut parties, mut sent): (Vec<_>, Vec<_>) = (0..p.n).map(start).unzip();
    let mut changed = sent.clone();
    for round in 0.. {
        let seen = host.round(&changed).ok()?;
        let replies = if apart { relay.round(&sent).ok()? } else { seen };
        if parties[0].waits_for_verdict() {
            let end =
                |(j, x): (usize, Keygen)| x.finish(&keys[j], &replies[j], &[1; 32]).ok()?.report(&keys[j]);
            let (reports, g): (Vec<_>, _) =
                (parties.into_iter().enumerate().filter_map(end).collect(), host.group()?);
            let (count, signs, tested) =
                (reports.len(), forges(g.pk(), g.t(), &s1.concat()), tests(&reports, &g, (p, &machines)));
            return Some(format!(
                "{count} holders pass, the adversary signs under the group of the host: {signs}; {tested}"
            ));
        }
        sent = (0..p.n).map(|j| parties[j].step(&keys[j], &replies[j]).ok()).collect::<Option<_>>()?;
        changed = sent.clone();
        let (plan, l) = host.layout();
        if changes && round == plan.round(plan.place_of_public(l.rho)) + 1 {
            let rho = replies[0][plan.reply_at(plan.place_of_public(l.rho), 0)].try_into().unwrap();
            let (mut t, mut at) = ([[0; 256]; 6], 0);
            mldsa::sample::expand_a(MlDsa65, &rho).times(&s1, &mut t);
            for &(wire, shown) in &l.t {
                let (place, count) = (plan.place_of_public(shown), plan.count(wire));
                let on: Vec<_> = (0..p.n).filter(|&j| !plan.sent_at(place, j).is_empty()).collect();
                let term = |j: usize| wire::take_residues(&sent[j][plan.sent_at(place, j)], count).unwrap();
                let aim = (at..at + count).map(|i| ring::add(t[i / 256][i % 256], s2[i / 256][i % 256]));
                let less =
                    |x: Vec<u32>, &j: &usize| x.iter().zip(term(j)).map(|(a, b)| ring::sub(*a, b)).collect();
                let (rest, mut bytes) = (on[1..].iter().fold(aim.collect(), less), Vec::new());
                wire::put_values(&mut bytes, &rest, 23);
                changed[on[0]][plan.sent_at(place, on[0])].copy_from_slice(&bytes);
                at += count;
            }
        }
    }
    None
}

#[test]
fn the_group_of_the_host_is_a_claim() {
    let play = |&cell: &Cell| {
        let p = row(Form::Three, cell);
        let run = (0..8).find(|&run| moved(&p, false, false, run).is_some()).unwrap();
        let of = |changes, apart| moved(&p, changes, apart, run).unwrap();
        format!(
            "{}: on the replies of this host: {}. On true replies: {}. With no change: {}",
            named(&p),
            of(true, false),
            of(true, true),
            of(false, false)
        )
    };
    outcome("reports-host-group", &each(&[(3, 4, 1), (5, 5, 2), (7, 10, 3)], play));
}

/// A key generation on these keys under given salts, or under its own.
fn under(p: &Profile, (keys, kems): &keys::Listed, salts: &mut Vec<Vec<u8>>, run: u64) -> Option<Vec<Share>> {
    let (mut host, given) = (Host::new(p, &keys[0].terms, &keys[0].name).unwrap(), !salts.is_empty());
    let start =
        |j: usize| Keygen::new(p, &keys[j], kems, &SEEDS.get("salt", j + 32 * given as usize, run)).unwrap();
    let (mut parties, own): (Vec<_>, Vec<_>) = (0..p.n).map(start).unzip();
    parties.iter_mut().for_each(|x| x.leave_out(rule::OWN_SALT * given as u64, CAPS));
    *salts = if given { salts.clone() } else { own };
    let mut sent = salts.clone();
    loop {
        let replies = host.round(&sent).ok()?;
        if parties[0].waits_for_verdict() {
            let end = |(j, x): (usize, Keygen)| x.finish(&keys[j], &replies[j], &[1; 32]).ok();
            return parties.into_iter().enumerate().map(end).collect();
        }
        sent = (0..p.n).map(|j| parties[j].step(&keys[j], &replies[j]).ok()).collect::<Option<_>>()?;
    }
}

/// Dealt keys that are stored as keys of a run stand for holders that do not test the origin. They report it as it is.
#[test]
fn a_dealer_of_the_set_up_reads_a_generated_key() {
    let play = |&cell: &Cell| {
        let (p, kems) = (row(Form::Three, cell), kems(&(0..cell.1).collect::<Vec<_>>()));
        let terms = Terms {
            n: p.n,
            f: p.f,
            holders: setup::holders(&kems).unwrap(),
            long: Long::Aes,
            slots: p.slots,
        };
        let deal = |bytes| seed_engine::keys::deal(&terms, &[5; 64], &fixed("dealer", bytes)).unwrap();
        let taken = |bytes| (keys::as_run(deal(bytes), None), kems.clone());
        let (mut salts, refused) = (Vec::new(), Keygen::new(&p, &deal(0)[0], &kems, &[1; 64]));
        let made = |run| {
            salts.clear();
            under(&p, &taken(0), &mut salts, run)
        };
        let shares = (0..8).find_map(made).unwrap();
        let g = shares[0].group();
        let mut reads = |bytes| {
            let again = under(&p, &taken(bytes), &mut salts, 0);
            again.is_some_and(|x| x[0].group().pk() == g.pk() && read(&x, p.arc(0, p.f + 1)))
        };
        let (dealer, other) = (reads(0), reads(1));
        let told: Vec<_> =
            deal(0).iter().map(|x| Report::of(x, &g.kid, g.tr(), &p.encode(), Origin::Run)).collect();
        format!(
            "{}: the dealer signs from the recorded salts: {dealer}, another dealer: {other}; {}; as built dealt keys are {}",
            named(&p),
            tests(&told, g, (&p, &(0..p.n).collect::<Vec<_>>())),
            word(&refused),
        )
    };
    outcome("reports-dealt-set-up", &each(&[(3, 3, 1), (3, 4, 1), (5, 7, 2)], play));
}

/// The reply to Verdict of a first run reaches the last holder after a second run has been reported. This holder has
/// not dropped the first run at its timeout.
#[test]
fn a_late_pass_displaces_a_share_that_is_filed_by_set_up() {
    let play = |p: &Profile| {
        let (keys, kems) = set_up(p, &(0..p.n).collect::<Vec<_>>(), 7);
        let (last, mut host) = (p.n - 1, Host::new(p, &keys[0].terms, &keys[0].name).unwrap());
        let start = |j: usize| Keygen::new(p, &keys[j], &kems, &SEEDS.get("late", j, 0)).unwrap();
        let (mut parties, mut sent): (Vec<_>, Vec<_>) = (0..p.n).map(start).unzip();
        let mut replies = host.round(&sent).unwrap();
        while !parties[0].waits_for_verdict() {
            sent = (0..p.n).map(|j| parties[j].step(&keys[j], &replies[j]).unwrap()).collect();
            replies = host.round(&sent).unwrap();
        }
        let held = parties.pop().unwrap();
        let passed = parties
            .into_iter()
            .enumerate()
            .filter_map(|(j, x)| x.finish(&keys[j], &replies[j], &[1; 32]).ok())
            .count();
        let on = (keys, kems);
        let (second, late) =
            (generate(p, &on, 8), held.finish(&on.0[last], &replies[last], &[1; 32]).unwrap());
        // The host of the last holder stores both shares as they come, and loads under the name of the reported key.
        let signs = |name: &dyn Fn(&Group) -> [u8; 64]| {
            let mut store = HashMap::new();
            store.insert(name(second[last].group()), second[last].encode());
            store.insert(name(late.group()), late.encode());
            let again = |j: usize| Share::decode(&second[j].encode()).unwrap();
            let mut w = World::of(
                (0..p.n).map(again).collect(),
                on.0.iter().map(keys::again).collect(),
                SEEDS,
                (0, 0),
            )
            .small(6);
            w.parties[last] = Party::new(
                Share::decode(&store[&name(second[0].group())]).unwrap(),
                keys::again(&on.0[last]),
            )
            .unwrap();
            w.short = true;
            w.sign(&mut Meter::new(p.n), p.arc(0, p.t), b"", b"approved")
                .map_or_else(|e| format!("no signature ({e:?})"), |_| "a signature".into())
        };
        format!(
            "{}: {passed} holders pass the first run ahead of the last one; if its host files shares by set-up and overwrites, the first T holders give {}; by kid {}",
            named(p),
            signs(&|g| g.setup),
            signs(&|g| g.kid),
        )
    };
    outcome("reports-late-pass", &each(&both(&[(3, 4, 1), (5, 7, 2)]), play));
}

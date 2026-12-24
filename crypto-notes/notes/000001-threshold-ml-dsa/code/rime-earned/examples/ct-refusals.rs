//! Refusing paths for the check of constant time (CT_EXAMPLE=ct-refusals bash ct.sh): changed messages in key
//! generation of each kind and in sessions, false stores, struck keys and sets, failed checks, a short mask and a wait.
#[path = "../tests/common/mod.rs"]
mod common;
#[path = "../tests/support/refusing.rs"]
mod refusing;

use common::Keys;
use common::fixed::Holder;
use common::steps::{self, ALL, keys};
use harness::Meter;
use harness::seed::Seeds;
use refusing::*;
use rime_earned as krate;
use rime_earned::groups::{probe, run};
use rime_earned::units::keygen;
use rime_earned::units::session::{spoil, spoil_row};
use rime_earned::{Abort, Row, Signer, fixed_set, groups, hooks, pieces, plays};

const SEEDS: Seeds = Seeds::Fixed("ct");

/// A load under a fault that strikes it, or from number 100 on under a failed draw.
fn struck(number: u64, load: impl Fn() -> Result<Signer, Abort>) -> Result<Signer, Abort> {
    if number < 100 {
        hooks::strike(number as u8);
    } else {
        hooks::fail_draw(number - 100);
    }
    let end = load();
    hooks::strike(0);
    hooks::fail_draw(u64::MAX);
    end
}
fn loads() {
    let Keys::Fixed(k) = keys(201, 0) else { panic!("a fixed set") };
    stores("201 recover", &k.data, |b| fixed_set::recover(&k.seeds[1], &k.description, b));
    faults("201 struck", &[1, 2, 4, 5], |x| {
        struck(x, || fixed_set::recover(&k.seeds[1], &k.description, &k.data))
    });
    let Keys::Pieces(k) = keys(203, 0) else { panic!("pieces") };
    let load = |b: &[u8]| pieces::load(&k.seeds[1], &k.description, b, &k.signatures);
    stores("203 load", &k.disks[1].store, load);
    faults("203 struck", &[1, 2, 5, 12, 100], |x| struck(x, || load(&k.disks[1].store)));
    let other = pieces::probe::under_other_mac(&public(k.seeds[1]), &k.disks[1].store, k.record.len(), 1);
    faults("203 mac", &[0], |_| load(&other));
    let Keys::Dealt(k) = keys(205, 0) else { panic!("a deal") };
    let load = |b: &[u8]| groups::load(&k.description, &k.kid, 3, b, &k.host_keys[3]);
    stores("205 load", &k.strings[3], load);
    faults("205 struck", &[1, 4, 9, 12, 14, 100], |x| struck(x, || load(&k.strings[3])));
    let bends = [probe::Bend::ZeroKey, probe::Bend::OwnSeed, probe::Bend::Drawn, probe::Bend::Wide];
    let bent =
        |x: u64| probe::bent_string(&k.description, 3, &k.strings[3], &k.host_keys[3], bends[x as usize]);
    faults("205 bent", &[0, 1, 2, 3], |x| load(&bent(x)));
    let bare = |x: &[u8]| x[..x.len() - 32].to_vec();
    stores("205 sealed", &bare(&k.strings[3]), |b| load(&probe::sealed(&k.host_keys[3], 2, b)));
    let Ok(Keys::Runs(k)) = Keys::with_no_dealer(&mut Meter::new(10), 206, SEEDS, 1) else { panic!("a run") };
    let (key, d) = (&k.host_keys[3], &k.description);
    let load = |b: &[u8]| run::load(d, &k.kid, 3, &run::probe::seal(key, 1, b), key, &k.certificate);
    stores("206 sealed", &bare(&k.strings[3]), load);
}
/// A failed key check on a fixed set and on pieces, and faults inside runs.
fn runs() {
    faults("201 check", &[0], |_| {
        let mut p = common::fixed::holders(&Row::find(201).expect("a row"), SEEDS).expect("parties");
        let mut relay = fixed_set::Relay::new(&p[0].description).expect("a relay");
        let start = |(i, p): (usize, &mut Holder)| p.start(&SEEDS.get("run", i, 0)).expect("a message");
        let mut sent: Vec<_> = p.iter_mut().enumerate().map(start).collect();
        sent.iter().for_each(|m| ct::open_slice(m));
        let replies = relay.round(&sent).expect("replies");
        let step = |(p, m): (&mut Holder, &Vec<u8>)| common::fixed::step(p, m, 1).expect("a message");
        sent = p.iter_mut().zip(&replies).map(step).collect();
        sent.iter().for_each(|m| ct::open_slice(m));
        let (run, reply) = (p.remove(0).run.expect("a run"), relay.round(&sent).expect("replies").remove(0));
        let Ok(fixed_set::Next::Check(search)) = run.reply(&reply) else { panic!("a check") };
        if keygen::fails(*search) == Ok(true) { Err("another draw") } else { Ok(()) }
    });
    let row = Row::find(203).expect("a row");
    let upto = |rounds: usize| {
        let mut p = common::pieces::holders(&row, SEEDS).expect("parties");
        let start = |(i, p)| common::pieces::start(p, &SEEDS.get("run", i, 0)).expect("an entry");
        let mut sent: Vec<_> = p.iter_mut().enumerate().map(start).collect();
        for _ in 1..rounds {
            sent.iter().for_each(|m| ct::open_slice(m));
            let reply = sent.concat();
            sent = p.iter_mut().map(|p| common::pieces::step(p, &reply, 1).expect("an entry")).collect();
        }
        sent.iter().for_each(|m| ct::open_slice(m));
        (p.remove(0).run.expect("a run"), sent.concat())
    };
    faults("203 check", &[0], |_| {
        let (run, reply) = upto(7);
        let Ok(pieces::Next::Check(search)) = run.reply(&reply) else { panic!("a check") };
        pieces::probe::check::fails(*search).map_or(Ok(()), Err)
    });
    faults("203 slip", &[3, 6], |rounds| {
        let (mut run, reply) = upto(rounds as usize);
        pieces::probe::slip(&mut run, u8::from(rounds > 3));
        run.reply(&reply).map(drop)
    });
    faults("203 draw", &[4, 7], |rounds| {
        let (run, reply) = upto(rounds as usize);
        hooks::fail_draw(0);
        let end = run.reply(&reply).map(drop);
        hooks::fail_draw(u64::MAX);
        end
    });
    faults("205 dealer", &[0, 1], |x| {
        probe::hook(0, if x == 0 { 3 } else { usize::MAX });
        hooks::fail_draw(if x == 0 { u64::MAX } else { 0 });
        let end = Keys::make(&mut Meter::new(10), 205, SEEDS, 1);
        probe::hook(0, usize::MAX);
        hooks::fail_draw(u64::MAX);
        end
    });
    let row = Row::find(206).expect("a row");
    faults("206 guard", &[0, 1, 2, 3], |which| {
        let (own, d) = common::runs::enrolled(&row, SEEDS);
        let mut relay = run::Relay::new(&d).expect("a relay");
        let start = |i: usize| run::KeyGen::start(&own[i], &d, 1, &SEEDS.get("run", i, 0)).expect("a run");
        let (mut all, mut sent): (Vec<_>, Vec<_>) = (0..own.len()).map(start).unzip();
        for round in 1..4 {
            sent.iter().for_each(|m| ct::open_slice(m));
            let replies = relay.round(&sent).expect("replies");
            match (round, which) {
                (2, 0) => run::probe::bend(&mut all[0], 1),
                (2, 3) => _ = hooks::fail_draw(0),
                (3, 1..3) => run::probe::fault(&mut all[0], which as u8),
                _ => (),
            }
            let mut next = (Vec::new(), Vec::new());
            for (k, m) in all.into_iter().zip(&replies) {
                let run::Next::Round(k, out) = k.reply(m)? else { panic!("a round") };
                next.extend([(k, out)]);
            }
            (all, sent) = next;
        }
        Ok::<_, Abort>(())
    });
}

fn no_nonce(g: &mut krate::Group) {
    plays::fail_coarse(g);
}
fn in_key_generation() {
    altered("201 key", 3, 1, unsigned(), |m| Keys::make(m, 201, SEEDS, 1));
    let p = common::pieces::holders(&Row::find(203).expect("a row"), SEEDS).expect("parties").remove(1);
    let (seed, d) = (public(p.seed), p.description);
    let sign = entries(move |got, body| pieces::probe::entry(&seed, &d, got, body));
    altered("203 key", 5, 1, (sign, "Party(2)"), |m| Keys::make(m, 203, SEEDS, 1));
    let c = common::groups::Committee::new(&Row::find(205).expect("a row"), SEEDS, 1);
    let (own, dealer, d, e) = (public(c.seeds[3]), public(c.dealer), c.description.clone(), c.description);
    let sign = deals(
        move |ek| probe::signed_ask(&own, &d, 3, ek),
        move |ask, body| probe::signed_parcel(&dealer, &e, 3, ask, body),
    );
    altered("205 deal", 10, 3, (sign, "Refused"), |m| Keys::make(m, 205, SEEDS, 1));
    altered("206 run", 10, 3, unsigned(), |m| Keys::with_no_dealer(m, 206, SEEDS, 1));
}
fn with_faults() {
    loads();
    runs();
}
fn in_sessions() {
    let (first, last) = (|s: &mut Signer| assert!(spoil(s, 1)), |s: &mut Signer| assert!(spoil(s, 4)));
    let row = |s: &mut Signer| spoil_row(s, 3);
    sessions(
        ALL[0],
        false,
        &Faults { keys: &[&first, &last, &row], short_mask: None, wide: Some(plays::widen), range: false },
    );
    sessions(
        ALL[2],
        true,
        &Faults { keys: &[&first, &last, &row], short_mask: None, wide: None, range: false },
    );
    let short = |_: &mut Signer| _ = hooks::fail_draw(0);
    sessions(
        ALL[4],
        true,
        &Faults { keys: &[&first, &last, &row], short_mask: Some(short), wide: None, range: true },
    );
}

fn main() {
    sections(in_key_generation, with_faults, in_sessions);
}

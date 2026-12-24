//! Rows of Glaze on a lasting key with six levers: the set-up of the store, and first signatures, each on a pool of its own.
//! cargo bench -p glaze-lasting-levers --bench rows [-- quick | rows=142 blocks=5 groups=2 signatures=100 setup=1 ...]
//!
//! The word rows= names one row (148, 147 and 142 by default), blocks= and groups= size a pool (5 and 2), tree=0 drops
//! the tree, ahead=0 opens all blocks at once, hashed=1 takes hashed projections (the class is the least that holds the
//! pool), signatures= counts first signatures (50), and keys= splits them over so many keys (5). A pool that gives no
//! signature is followed by another, and its cost counts. With setup=1 the parties make the store on the lattice
//! engine, and else it is dealt. With generated=1 they also make the signing key, in rows of its own and with no write,
//! and a row with no groups refuses the word. With disk= each party syncs each write to a folder under this path, the
//! parties run in turn, and the rows on the path hold the waits. With more= a pool gives up to that many more
//! signatures, which the rows on signing count. A quick run deals the key under the vectors' file.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;
#[path = "../../lasting/tests/support/held.rs"]
mod held;

use common::host::{BESIDE, Disk, Host, WRITES};
use common::keys::{Folders, Signing, Source, report, report_keys};
use common::run::{Counts, Desk};
use glaze::params::Format;
use glaze_joined::form::Form as Kind;
use glaze_lasting_levers::class::Class;
use glaze_lasting_levers::params::Form;
use glaze_lasting_levers::pool::{Levers, Request};
use harness::meter::Phase::{Keygen, Online};
use harness::meter::Tally;
use harness::seed::Seeds;
use harness::{Row, Setting, bench};
use moulin_mpc::engine::Lattice;
use std::sync::atomic::Ordering::Relaxed;

const DESIGN: &str = "glaze-lasting-levers";

fn word(name: &str) -> Option<String> {
    std::env::args().find_map(|a| Some(a.strip_prefix(name)?.strip_prefix('=')?.to_string()))
}

fn most(each: impl Iterator<Item = f64>) -> f64 {
    each.fold(0.0, f64::max)
}

fn main() {
    match word("rows") {
        Some(row) => one(row.parse().expect("a row")),
        None if bench::quick() => one(148),
        None => [148, 147, 142].into_iter().for_each(one),
    }
}

fn one(row: u8) {
    let quick = bench::quick();
    let number = |name: &str, or: usize| word(name).map_or(or, |x| x.parse().expect("a number"));
    let kind = Kind::PLAIN;
    let (blocks, groups, tree) = (number("blocks", 5), number("groups", 2), number("tree", 1) == 1);
    let (signatures, made) = (number("signatures", if quick { 2 } else { 50 }), number("setup", 0) == 1);
    let source = match (quick, number("generated", 0)) {
        (true, _) => Source::Quick,
        (_, 0) => Source::Dealt,
        _ => Source::Generated,
    };
    let count = number("keys", if quick { 1 } else { 5 }).clamp(1, signatures);
    let seeds = Vec::from_iter(
        (0..count as u64).map(|k| Seeds::Run(1000 * row as u64 + kind.kind as u64 + (k << 32))),
    );
    let keys = Signing::several(row, kind, source, &seeds);
    let core = keys[0].group.row.core;
    eprintln!("the signing keys and their files are made");
    let mut setting = Setting::new(core.t, core.n, core.t - 1)
        .with("row", row as usize)
        .with("format", if core.format == Format::MlDsa87 { 87 } else { 65 })
        .with("signers", core.signers)
        .with("blocks", blocks)
        .with("groups", groups)
        .with("tree", tree as usize)
        .with("ahead", number("ahead", 1))
        .with("hashed", number("hashed", 0))
        .with("more", number("more", 0))
        .with("setup", made as usize);
    if source == Source::Generated {
        setting = setting.with("generated", 1);
    }
    if word("disk").is_some() {
        setting = setting.with_text("disk", "synced");
    }
    let (mut setups, mut formed, mut loading, mut kept) = (Vec::new(), Vec::new(), Vec::new(), [0; 2]);
    let (mut alone, mut runs, mut signed, mut counted) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let (mut last, mut pooled) = ((Vec::new(), Vec::new()), Vec::new());
    // Each key is one repeat, with a file and a store of its own.
    for (k, (key, &seeds)) in keys.iter().zip(&seeds).enumerate() {
        let (group, folders) = (key.group.clone(), Folders::of(k));
        let disk = |i: usize| match folders.at(i) {
            Some(path) => Disk::folder(&path, [0; 2]).expect("a folder"),
            None => Disk::memory(),
        };
        let (members, mut disks) = (key.members(), Vec::from_iter((0..core.n).map(disk)));
        if made {
            let mut meter = common::meter(core.n).with_long_steps();
            common::made::<Lattice>(&mut meter, &members, &mut disks, Form::SAMPLES, seeds);
            setups.push(meter.of(Keygen).clone());
        } else {
            let stores =
                glaze_lasting_levers::deal::stores(Form::SAMPLES, &members, &seeds.get("stores", 0, 0)).0;
            for (disk, store) in disks.iter_mut().zip(stores) {
                disk.start_setup().and_then(|s| disk.keep(s, store)).expect("a store");
            }
        }
        eprintln!("the stores are written");
        let (own, time) = key.formed(0);
        formed.extend(time.map(|t| (t, 1)));
        disks.truncate(core.signers);
        // A meter times the loads as it times a call on the path.
        let mut clock = common::meter(0);
        let mut hosts: Vec<Host> = clock.coordinator(|| common::hosts(&group, disks, own));
        loading.push((clock.of(Keygen).wall / hosts.len() as f64, 1));
        let size = |name| hosts[0].disk.read(name).expect("a read").expect("a file").len();
        kept = [size("store"), BESIDE + size("marks") + size("counts") + key.stored()];
        let name = *hosts[0].loaded.name();
        let (ahead, hashed) = (number("ahead", 1) == 1, number("hashed", 0));
        let made = |&class| {
            Request::new(
                &group,
                &name,
                Form::SAMPLES,
                &key.sets[0],
                blocks,
                groups,
                Levers { class, tree, ahead },
            )
        };
        let classes = [[Class::A, Class::B, Class::C], [Class::HashedA, Class::HashedB, Class::HashedC]];
        let request = classes[hashed].iter().find_map(|c| made(c).ok()).expect("a request");
        // The session alone is timed on pools whose blocks are not used. An honest session may end early: its cost counts,
        // and another follows.
        for run in 0..if quick { 1 } else { 5u64.div_ceil(count as u64) } {
            let mut meter = common::meter(core.n);
            meter.begin(Online);
            let mut desk = Desk { meter: &mut meter, group: &group, hosts: &mut hosts, seeds };
            let mut whole = |t| {
                let mut open = desk.open(&request, 1 << 30 | run << 2 | t).ok()?;
                desk.finish(&mut open).ok().map(|()| open)
            };
            let mut open = (0..4).find_map(&mut whole).expect("a session");
            desk.settle(&mut open).expect("the last reply");
            alone.push((meter.of(Online).clone(), 1));
        }
        // With more above 0 a signer keeps a pool between signatures.
        if number("more", 0) > 0 {
            pooled.push((most(hosts.iter_mut().map(|h| held::freed(|| h.signer.end()) as f64)), 1));
        }
        // The signatures share one meter. A session that ends early counts, and another follows.
        let (mut meter, mut counts, writes) =
            (common::meter(core.n), Counts::default(), WRITES.load(Relaxed));
        meter.begin(Online);
        let mut desk = Desk { meter: &mut meter, group: &group, hosts: &mut hosts, seeds };
        for s in (k as u64..signatures as u64).step_by(count) {
            let mut one = |t| {
                let got = desk.first(&request, b"m", 32 * (4 * s + t), number("more", 0), &mut counts);
                got.inspect_err(|why| eprintln!("a pool ended: {why:?}")).ok()
            };
            last = (group.public.pk.clone(), (0..4).find_map(&mut one).expect("a signature"));
        }
        signed.push((meter.of(Online).clone(), counts.signed));
        counted.push((counts, WRITES.load(Relaxed) - writes));
        runs.push(meter);
    }
    if made {
        report(DESIGN, &setting, "setup", &setups);
        let tries = Vec::from_iter(setups.iter().map(|x| (x.begun as f64, 1)));
        Row::mean(DESIGN, &setting, "runs-setup", "count", &tries).print();
    }
    report_keys(DESIGN, &setting, &keys);
    let each = |all: &[(Tally, u64)], f: &dyn Fn(&Tally, usize) -> f64| {
        Vec::from_iter(all.iter().map(|(x, over)| (most((0..core.n).map(|i| f(x, i))), *over)))
    };
    // With more = 0 each signature is the first on its pool. Set-up, load and key of the set are left out.
    let first = if number("more", 0) == 0 { &signed[..] } else { &[] };
    for (what, all) in [("pool", &alone[..]), ("first", first)].into_iter().filter(|x| !x.1.is_empty()) {
        let name = |cost: &str| format!("{cost}-{what}");
        Row::mean(DESIGN, &setting, &name("bytes"), "B", &each(all, &|x, i| x.sent[i] as f64)).print();
        Row::mean(DESIGN, &setting, &name("in-bytes"), "B", &each(all, &|x, i| x.received[i] as f64)).print();
        Row::mean(DESIGN, &setting, &name("rounds"), "count", &each(all, &|x, _| x.rounds as f64)).print();
        Row::median(DESIGN, &setting, &name("cpu-party"), &each(all, &|x, i| x.cpu[i])).print();
        Row::median(DESIGN, &setting, &name("wall"), &each(all, &|x, _| x.wall)).print();
    }
    let mean = |what: &str, a: fn(&Counts) -> u64, b: fn(&Counts) -> u64| {
        let each = counted.iter().map(|(c, _)| (a(c) as f64, b(c)));
        Row::mean(DESIGN, &setting, what, "count", &Vec::from_iter(each)).print()
    };
    mean("pools", |c| c.pools, |c| c.signed);
    mean("blocks", |c| c.blocks, |c| c.signed);
    mean("format-pass", |c| c.signed, |c| c.calls);
    let writes = counted.iter().map(|(c, writes)| (*writes as f64 / core.signers as f64, c.signed));
    Row::mean(DESIGN, &setting, "writes", "count", &Vec::from_iter(writes)).print();
    Row::exact(DESIGN, &setting, "store-engine", kept[0], "B").print();
    Row::exact(DESIGN, &setting, "store", kept[0] + kept[1], "B").print();
    if !pooled.is_empty() {
        Row::mean(DESIGN, &setting, "store-pool", "B", &pooled).print();
    }
    Row::median(DESIGN, &setting, "wall-load", &loading).print();
    if !formed.is_empty() {
        Row::median(DESIGN, &setting, "wall-new-set", &formed).print();
    }
    Row::exact(DESIGN, &setting, "verify-bytes", last.1.len(), "B").print();
    Row::time(DESIGN, &setting, "verify-time", || harness::stock::ml_dsa(&last.0, b"", b"m", &last.1))
        .print();
    let rows = bench::rows(DESIGN, &setting, &runs);
    rows.iter().filter(|r| !r.what.contains("first")).for_each(Row::print);
}

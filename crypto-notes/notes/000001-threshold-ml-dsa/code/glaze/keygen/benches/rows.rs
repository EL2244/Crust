//! Benchmark rows of Glaze with no dealer: key generation, the keys of one signer set, the file of a centred row, and
//! signing on the engine's coins until a pool is used up.
//! cargo bench -p glaze-keygen --bench rows [-- quick | row=25 sets=all | row=26 sets=11 ...]
//!
//! The word row= names a centred row of specs/glaze-centred.md with N > T (1 by default), and sets= is all or a number of
//! listed sets, each T' parties in a ring. The words keys=, blocks= (of the pool of each key; 0 for none) and inside=
//! (threads inside a party, which then run one after another) size a run. A quick run signs on the plain row 101.
//! Under the feature joined, kind= (1, 2 or 3) runs version 4 on a row of the joined form at level 192, with no signing.
//! Under the feature groups, groups= names a row on small groups: version 3, the key of one set, and pools= first
//! signatures, each on a new pool of blocks= blocks on squares, in the form kind= (1 or 4).
//!
//! Rows of steps that ran on threads inside a party name their count under threads. The row store holds the file and the
//! kept pass of its test, store-entry the rest alone, and store-pool a ready pool in memory with its stock of committed
//! blocks (stock=, 4 by default). A Commit after the stock has run out counts as online, and rounds-commit counts the
//! others. A message that outlasts the pool goes on with a spare one, whose used blocks count at the price of the first.
//! Rows on a first signature come from runs of their own (firsts=, 3 by default) on pools of six blocks with a stock of
//! 1, and under the feature groups from the runs of pools=. There a session that ends early and a pool that gives no
//! signature count, and the next pool counts as made ahead of the message. In the rows on a later signature a session
//! that ends early counts unless it is a spare one. Party 0 makes the file on one thread and sends it in a round of its
//! own to all other parties, which test it, as the coordinator does. The rows that end in -file count this, and those
//! that end in -first-file add it to a first signature.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;
#[cfg(feature = "groups")]
#[allow(dead_code)]
#[path = "../tests/common/groups.rs"]
mod groups;

#[cfg(feature = "groups")]
#[allow(dead_code)]
#[path = "../../joined/tests/support/stored.rs"]
mod stored;

use common::{Threads, glaze_run};
use glaze::centred::{FILE_BYTES, Passed};
use glaze::list;
use glaze::params::Format;
use glaze::session::{Group, Signer};
use glaze_keygen::{Alone, Workers, store};
use harness::meter::{Tally, thread_time};
use harness::seed::Seeds;
use harness::{Meter, Phase, Row, Setting, bench, stock};
use std::sync::Arc;

const DESIGN: &str = "glaze-keygen";
/// The blocks of a pool for a first signature.
const FIRST: usize = 6;

fn word(name: &str) -> Option<String> {
    std::env::args().find_map(|a| Some(a.strip_prefix(name)?.strip_prefix('=')?.to_string()))
}

/// The setting of the steps that take workers.
fn threaded(setting: &Setting, inside: usize) -> Setting {
    if inside > 1 { setting.clone().with("threads", inside) } else { setting.clone() }
}

/// The rows of key generation, for a key with or without a file.
fn report_keys(design: &str, setting: &Setting, meters: &[Meter], filed: bool) {
    for row in bench::rows(design, setting, meters) {
        if filed && row.what == "store" {
            let more = (FILE_BYTES + size_of::<Passed>()) as f64;
            Row { value: row.value + more, low: row.low + more, high: row.high + more, ..row.clone() }
                .print();
            Row { what: "store-entry".into(), ..row }.print();
        } else {
            row.print();
        }
    }
}

/// Seconds of one thread for a file: its making, all tests by its maker and the test that passed, with the count of tests.
#[derive(Clone, Copy, Default)]
struct File {
    making: f64,
    tests: f64,
    install: f64,
    tried: usize,
}

impl File {
    fn make(public: &glaze::fips::Public, seed: u8, mut passes: impl FnMut(&[u8]) -> bool) -> File {
        let mut file = File::default();
        let (made, whole) = thread_time(|| {
            let mut basis = glaze_centred::Basis::make(public, &glaze_centred::Alone).expect("a basis");
            basis.file(&[seed; 32], &glaze_centred::Alone, |bytes| {
                let (good, spent) = thread_time(|| passes(bytes));
                (file.install, file.tests, file.tried) = (spent, file.tests + spent, file.tried + 1);
                good
            })
        });
        made.expect("a file passes");
        file.making = whole - file.tests;
        file
    }

    /// The making, the hand-out to n - 1 parties and the tests, in a tally of so many places. The coordinator tests
    /// the file while the parties do.
    fn tally(&self, places: usize, n: usize) -> Tally {
        let mut x = Meter::new(places).of(Phase::Offline).clone();
        x.received.fill(FILE_BYTES as u64);
        x.cpu.fill(self.install);
        (x.sent[0], x.received[0], x.cpu[0]) = (FILE_BYTES as u64, 0, self.making + self.tests);
        (x.rounds, x.wall) = (1, self.making + self.tests + self.install);
        (x.coordinator_sent, x.coordinator_cpu) = (((n - 1) * FILE_BYTES) as u64, self.install);
        x
    }

    fn report(design: &str, setting: &Setting, files: &[File]) {
        let each = |f: &dyn Fn(&File) -> f64| files.iter().map(|x| (f(x), 1)).collect::<Vec<_>>();
        Row::exact(design, setting, "file-bytes", FILE_BYTES, "B").print();
        Row::mean(design, setting, "files-tried", "count", &each(&|x| x.tried as f64)).print();
        Row::median(design, setting, "wall-make", &each(&|x| x.making)).print();
        Row::median(design, setting, "wall-install", &each(&|x| x.install)).print();
    }
}

/// The sum of tallies, party by party.
fn sum(parts: &[&Tally]) -> Tally {
    let mut x = parts[0].clone();
    for part in &parts[1..] {
        for i in 0..x.sent.len() {
            x.sent[i] += part.sent[i];
            x.received[i] += part.received[i];
            x.cpu[i] += part.cpu[i];
        }
        (x.rounds, x.wall) = (x.rounds + part.rounds, x.wall + part.wall);
        x.coordinator_cpu += part.coordinator_cpu;
        x.coordinator_sent += part.coordinator_sent;
    }
    x
}

/// The rows of one part of the work, from its tallies under each key. A time is a mean under one key.
fn report_part(design: &str, setting: &Setting, part: &str, keys: &[Vec<Tally>]) {
    let most = |x: &[u64]| x.iter().copied().max().unwrap_or(0) as f64;
    let mean = |what: &str, unit, f: &dyn Fn(&Tally) -> f64| {
        let each: Vec<_> = keys.iter().flatten().map(|x| (f(x), 1)).collect();
        Row::mean(design, setting, &format!("{what}-{part}"), unit, &each).print()
    };
    let median = |what: &str, f: &dyn Fn(&Tally) -> f64| {
        let each: Vec<_> = keys.iter().map(|k| (k.iter().map(f).sum(), k.len() as u64)).collect();
        Row::median(design, setting, &format!("{what}-{part}"), &each).print()
    };
    mean("bytes", "B", &|x| most(&x.sent));
    mean("in-bytes", "B", &|x| most(&x.received));
    median("cpu-party", &|x| x.cpu.iter().copied().fold(0.0, f64::max));
    median("wall", &|x| x.wall);
    mean("coordinator-bytes", "B", &|x| x.coordinator_sent as f64);
    median("cpu-coordinator", &|x| x.coordinator_cpu);
    mean("rounds", "count", &|x| x.rounds as f64);
}

/// The rows of a verifier. One that meets a new key reads its record and certificate against the description.
fn report_verifier(
    design: &str,
    setting: &Setting,
    [pk, message, sig]: [&[u8]; 3],
    strings: &[Vec<u8>; 2],
    certified: impl Fn() -> bool,
) {
    let verify = || stock::ml_dsa(pk, b"", message, sig);
    let first = || certified() && verify();
    assert!(first());
    Row::exact(design, setting, "verify-bytes", sig.len(), "B").print();
    Row::time(design, setting, "verify-time", verify).print();
    let bytes = strings[0].len() + strings[1].len() + sig.len();
    Row::exact(design, setting, "verify-bytes-first", bytes, "B").print();
    Row::time(design, setting, "verify-time-first", first).print();
}

/// Rows of version 4.
#[cfg(feature = "joined")]
fn formed(kind: u8) {
    let number = |name: &str, or: usize| word(name).map_or(or, |x| x.parse().expect("a number"));
    let at = number("row", 201) as u8;
    let row = glaze_joined::rows::row(at).expect("a row").core;
    let listed = word("sets").filter(|x| x != "all").map_or(0, |x| x.parse().expect("a number"));
    let ring = |x: usize| (0..row.signers).map(|p| 1u32 << ((x * row.n / listed + p) % row.n)).sum();
    let mut sets: Vec<u32> = (0..listed).map(ring).collect();
    sets.sort();
    let (keys, inside, set) = (number("keys", 3), number("inside", 1), (0..row.signers).collect::<Vec<_>>());
    let workers: &dyn Workers = if inside > 1 { &Threads(inside) } else { &Alone };
    let meter = || if inside > 1 { Meter::new(row.n).with_threaded_parties() } else { Meter::new(row.n) };
    let (mut meters, mut taken, mut runs) = (Vec::new(), Vec::new(), Vec::new());
    for k in 0..keys {
        let (seeds, mut m) = (Seeds::Run(1000 * at as u64 + k as u64), meter());
        let enrolled = common::enrolled_formed((kind, 192), &[at], &sets, seeds);
        let one = |run| Some((run, common::generate_formed(&mut m, &enrolled, seeds, run, workers).ok()?));
        let (tried, made) = (1..5).find_map(one).expect("one of four runs passes");
        runs.push((tried as f64, 1));
        let (mut apart, mut stores) = (meter(), made.stores.iter().collect::<Vec<_>>());
        apart.begin(Phase::Keygen);
        let own = apart.local(&set, &mut stores, |_, s| s.joined_keys(&[(at, &set)], workers)?.take(0));
        assert!(own.iter().all(|x| x.is_ok()));
        taken.push((apart.of(Phase::Keygen).cpu.iter().copied().fold(0.0, f64::max), 1));
        meters.push(m);
    }
    let setting = Setting::new(row.t, row.n, row.t - 1)
        .with("row", at as usize)
        .with("format", if row.format == Format::MlDsa87 { 87 } else { 65 })
        .with("kind", kind as usize)
        .with_text("sets", &word("sets").unwrap_or("all".into()))
        .with("keys", keys);
    let setting = threaded(&setting, inside);
    report_keys(DESIGN, &setting, &meters, true);
    Row::mean(DESIGN, &setting, "runs-keygen", "count", &runs).print();
    Row::median(DESIGN, &setting, "cpu-party-set", &taken).print();
}

/// Rows of version 3, up to a first signature.
#[cfg(feature = "groups")]
fn grouped(at: u8) {
    use glaze_joined::pool::{Family, Request};
    use groups::steps::{pool, run};
    use moulin_mpc::engine::Lattice;
    let number = |name: &str, or: usize| word(name).map_or(or, |x| x.parse().expect("a number"));
    let row = glaze_joined::rows::row(at).expect("a row").core;
    let listed = word("sets").filter(|x| x != "all").map_or(0, |x| x.parse().expect("a number"));
    let ring = |x: usize| (0..row.signers).map(|p| 1u32 << ((x * row.n / listed + p) % row.n)).sum();
    let mut sets: Vec<u32> = (0..listed).map(ring).collect();
    sets.sort();
    let form = glaze_joined::form::Form { kind: number("kind", 1) as u8, level: 192 };
    let (class, inside) = (groups::steps::class_in(form, &[at], &sets), number("inside", 1));
    let (set, blocks, seeds) =
        ((0..row.signers).collect::<Vec<_>>(), number("blocks", 5), Seeds::Run(at as u64));
    let workers: &dyn Workers = if inside > 1 { &Threads(inside) } else { &Alone };
    let mut first = if inside > 1 { Meter::new(row.n).with_threaded_parties() } else { Meter::new(row.n) };
    let made = groups::passing(&mut first, &class, seeds, workers);
    let (mut apart, mut stores) = (Meter::new(row.n), made.stores.iter().collect::<Vec<_>>());
    apart.begin(Phase::Keygen);
    let keys = apart.local(&set, &mut stores, |_, s| s.drawn().and_then(|d| d.key(at, &set)));
    let mut keys: Vec<_> = keys.into_iter().collect::<Result<_, _>>().expect("keys");
    let (mut group, public) = (None, made.record.public());
    let file = File::make(&public, 1, |bytes| {
        group = made.record.group(at, bytes, None).ok();
        group.is_some()
    });
    let group = Arc::new(group.expect("a group").0);
    let request = Request::of(&group, &set, blocks, Family::Squares);
    let (design, setting) = (
        "glaze-groups-keygen",
        Setting::new(row.t, row.n, row.t - 1)
            .with("row", at as usize)
            .with("h", class.h())
            .with("kind", form.kind as usize)
            .with_text("sets", &word("sets").unwrap_or("all".into()))
            .with("blocks", blocks)
            .with("stock", 1),
    );
    report_keys(design, &threaded(&setting, inside), &[first], true);
    let (mut parts, mut counts): ([Vec<Tally>; 5], run::Counts) = Default::default();
    let (mut starts, mut pools, mut last) = (0, 0, Vec::new());
    let (signatures, filing) = (number("pools", 10), file.tally(row.signers, row.n));
    assert!(signatures > 0, "pools= takes 1 or more");
    for _ in 0..signatures {
        let [mut ahead, mut after] = [(); 2].map(|()| Meter::new(row.signers));
        ahead.begin(Phase::Offline);
        let crs =
            common::expanded(&mut ahead, &set, |crs| request.expand(crs).is_ok()).expect("within the caps");
        for turn in 0.. {
            assert!(turn < 32, "no pool signs");
            // An honest session ends early by chance, and the next one counts beside it.
            let session = |_| {
                starts += 1;
                let made = pool::session::<Lattice>(&mut ahead, &crs, &keys, &request, seeds, starts);
                made.inspect_err(|why| eprintln!("session {starts} ended early: {why:?}")).ok()
            };
            let (ready, made) = (0..3).find_map(session).expect("a pool");
            pools += 1;
            let (mut signers, stock) =
                (run::signers(&group, keys, ready), (&mut run::Stock::new(1), turn == 0));
            let on = (&*group, &made);
            let sig = run::sign_ahead(&mut after, on, &mut signers, stock, (b"m", seeds), &mut counts);
            keys = signers.into_iter().map(glaze_joined::sign::Signer::into_key).collect();
            match sig {
                Ok(sig) => {
                    last = sig;
                    break;
                }
                Err(run::Fail::Exhausted) => {}
                Err(why) => panic!("{why:?}"),
            }
        }
        stock::assert_verifies(&group.public.pk, &[], b"m", &last);
        let (pool, online) = (ahead.of(Phase::Offline).clone(), after.of(Phase::Online).clone());
        let signature = sum(&[after.of(Phase::Offline), &online]);
        let whole = sum(&[&pool, &signature]);
        let all = [pool, signature, online, sum(&[&whole, &filing]), whole];
        parts.iter_mut().zip(all).for_each(|(list, x)| list.push(x));
    }
    let taken = [(apart.of(Phase::Keygen).cpu.iter().copied().fold(0.0, f64::max), 1)];
    Row::median(design, &setting, "cpu-party-set", &taken).print();
    File::report(design, &setting, &[file]);
    let held = stored::pool_bytes(form, &row, blocks) + stored::committed_bytes(&group);
    Row::exact(design, &setting, "store-pool", held, "B").print();
    for (x, part) in ["pool", "signature", "online", "first-file", "first"].iter().enumerate() {
        report_part(design, &setting, part, &parts[x..x + 1]);
    }
    report_part(design, &setting, "file", &[vec![filing]]);
    let count =
        |what, of: u64, over: u64| Row::mean(design, &setting, what, "count", &[(of as f64, over)]).print();
    Row::exact(design, &setting, "pools-empty", pools - signatures, "count").print();
    count("sessions", starts, pools as u64);
    count("blocks", counts.blocks, signatures as u64);
    count("accept", counts.passes, counts.blocks * row.per_block as u64);
    count("format-pass", signatures as u64, counts.calls);
    let kid = store::kid(&made.strings[0]);
    report_verifier(design, &setting, [&group.public.pk, b"m", &last], &made.strings, || {
        glaze_keygen::run::groups::verify(&made.description, &kid, &made.strings[0], &made.strings[1]).is_ok()
    });
}

/// What a run of signing leaves.
struct Signed {
    meter: Meter,
    counts: glaze_run::Counts,
    made: u64,
    sessions: u64,
    /// The making of the first pool, and its sessions.
    pool: (Tally, u64),
    /// The last message and its signature.
    last: [Vec<u8>; 2],
}

/// Signs on new pools until one has signed, with this stock: as often as most says, or until the pool is used up and
/// a spare pool has served its last message.
fn sign(
    group: &Arc<Group>,
    signers: &mut [Signer],
    [blocks, stock]: [usize; 2],
    most: u64,
    seeds: Seeds,
) -> Signed {
    let set: Vec<usize> = (0..group.row().signers).collect();
    // Signing starts no thread inside a party.
    let (mut s, request) = (Meter::new(group.row().n), glaze_engine::Request::new(group, &set, blocks));
    s.begin(Phase::Offline);
    let crs = common::expanded(&mut s, &set, |crs| request.expand(crs).is_ok()).expect("within the caps");
    let (mut counts, mut made, mut sessions, mut ended) = (glaze_run::Counts::default(), 0, 0, 0);
    let (mut pool, mut last) = (None, Default::default());
    counts.stock = stock;
    let (mut beside, small) = (Meter::new(group.row().n), blocks.min(glaze_run::SPARE));
    let (asked, mut string) = (glaze_engine::Request::new(group, &set, small), None);
    while made == 0 || counts.waits() {
        assert!(sessions < 32, "no pool signs");
        let spare = counts.waits() && most > 1;
        beside.begin(Phase::Offline);
        if spare && string.is_none() {
            string = common::expanded(&mut beside, &set, |crs| asked.expand(crs).is_ok());
        }
        let (meter, size, on) = match &string {
            Some(string) => (&mut beside, small, (&asked, string)),
            None => (&mut s, blocks, (&request, &crs)),
        };
        meter.restart(Phase::Offline);
        // An honest session ends early by chance. It counts, and enters the price, unless it is a spare one.
        let at = sessions;
        sessions += 1;
        let id = match common::coins(meter, on, signers, &set, seeds, at) {
            Ok(id) => id,
            Err(why) => {
                eprintln!("session {at} ended early: {why}");
                ended += 1;
                assert!(ended < 3, "three sessions ended early");
                continue;
            }
        };
        let pre = glaze_run::pool_rounds(meter, signers, &set, id, size, seeds, at).expect("a pool");
        let mut next = 0;
        ended = 0;
        pool.get_or_insert_with(|| (s.of(Phase::Offline).clone(), sessions));
        while next < size && made < most && (counts.waits() || !spare) {
            let msg = format!("message {made}").into_bytes();
            match glaze_run::sign_counting(
                &mut s,
                group,
                signers,
                &set,
                &pre,
                &mut next,
                &msg,
                seeds,
                at,
                &mut counts,
            ) {
                Ok(sig) => {
                    s.signed_stock(&group.public().pk, &[], &msg, &sig);
                    (made, last) = (made + 1, [msg, sig]);
                }
                Err(glaze_run::Fail::Exhausted) => {}
                Err(why) => panic!("{why:?}"),
            }
        }
        counts.spare += if spare { next as u64 } else { 0 };
    }
    let pool = pool.expect("a pool");
    counts.made = (pool.0.clone(), blocks);
    Signed { meter: s, counts, made, sessions, pool, last }
}

fn main() {
    #[cfg(feature = "groups")]
    if let Some(row) = word("groups") {
        return grouped(row.parse().expect("a number"));
    }
    #[cfg(feature = "joined")]
    if let Some(kind) = word("kind") {
        return formed(kind.parse().expect("a number"));
    }
    let quick = bench::quick();
    let number = |name: &str, or: usize| word(name).map_or(or, |x| x.parse().expect("a number"));
    let at = number("row", if quick { 101 } else { 1 }) as u8;
    let row = list::row(at).expect("a row");
    let listed = word("sets").filter(|x| x != "all").map_or(0, |x| x.parse().expect("a number"));
    let ring = |x: usize| (0..row.signers).map(|p| 1u32 << ((x * row.n / listed + p) % row.n)).sum();
    let mut sets: Vec<u32> = (0..listed).map(ring).collect();
    sets.sort();
    let list = common::list(if quick { &[1, 101] } else { core::slice::from_ref(&at) }, &sets);
    let (keys, inside) = (number("keys", if quick { 1 } else { 3 }), number("inside", 1));
    let (blocks, stock) = (number("blocks", if quick { 6 } else { 100 }), number("stock", 4));
    let starts = number("firsts", if quick { 1 } else { 3 }) as u64;
    assert!(stock > 0, "stock= takes 1 or more");
    let set: Vec<usize> = (0..row.signers).collect();
    // The meter reads the clock of a party's own thread, unless it is told that parties start threads.
    let workers: &dyn Workers = if inside > 1 { &Threads(inside) } else { &Alone };
    let (mut meters, mut signing, mut taken, mut runs) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let (mut files, mut firsts, mut begun, mut held, mut key) = (Vec::new(), Vec::new(), Vec::new(), 0, None);
    for k in 0..keys {
        let meter = || if inside > 1 { Meter::new(row.n).with_threaded_parties() } else { Meter::new(row.n) };
        let (seeds, mut m, mut tried) = (Seeds::Run(1000 * at as u64 + k as u64), meter(), 0);
        let made = loop {
            tried += 1;
            match common::generate(&mut m, &list, seeds, tried, workers) {
                Ok(made) => break made,
                Err(why) if tried < 4 => eprintln!("key {k}, run {tried}: {why}"),
                Err(why) => panic!("four runs failed: {why}"),
            }
        };
        runs.push((tried as f64, 1));
        let spent = m.of(Phase::Keygen).cpu.iter().copied().fold(0.0, f64::max);
        let kid: String = made.record.kid()[..16].iter().map(|b| format!("{b:02x}")).collect();
        eprintln!("key {k}: kid {kid}, {spent:.1} s of processor time at the busiest party");
        // A signer takes its key for the set from its store.
        let (mut apart, mut stores) = (meter(), made.stores.iter().collect::<Vec<_>>());
        apart.begin(Phase::Keygen);
        let own = apart.local(&set, &mut stores, |_, s| s.keys(&[(at, &set)], workers));
        taken.push((apart.of(Phase::Keygen).cpu.iter().copied().fold(0.0, f64::max), 1));
        if blocks > 0 {
            let own = own.into_iter().map(|x| x.expect("keys")).collect();
            let (public, mut installed) = (made.record.public(), None);
            if row.centred() {
                files.push(File::make(&public, at, |bytes| {
                    installed = glaze::centred::install(&public, &list, at, bytes, None).ok();
                    installed.is_some()
                }));
            }
            let group = made.record.group(at, installed).expect("a group");
            let mut signers = common::signers(&group, own);
            // A new pool drops the old one on the meter, so the short runs come first.
            let first = |x: u64| {
                let seeds = Seeds::Run(1000 * at as u64 + k as u64 + ((x + 1) << 32));
                let short = sign(&group, &mut signers, [FIRST, 1], 1, seeds);
                begun.push((short.sessions as f64, 1));
                sum(&[short.meter.of(Phase::Offline), short.meter.of(Phase::Online)])
            };
            firsts.push((0..starts).map(first).collect::<Vec<_>>());
            let long = sign(&group, &mut signers, [blocks, stock], u64::MAX, seeds);
            eprintln!("key {k}: {} signatures from {blocks} blocks", long.made);
            signing.push(long);
            held = glaze_run::pool_bytes(&group, blocks, stock);
        }
        key = Some(made);
        meters.push(m);
    }
    let setting = Setting::new(row.t, row.n, row.t - 1)
        .with("row", at as usize)
        .with("format", if row.format == Format::MlDsa87 { 87 } else { 65 })
        .with_text("sets", &word("sets").unwrap_or("all".into()))
        .with("keys", keys);
    let keyed = threaded(&setting, inside);
    report_keys(DESIGN, &keyed, &meters, row.centred());
    Row::mean(DESIGN, &keyed, "runs-keygen", "count", &runs).print();
    Row::median(DESIGN, &keyed, "cpu-party-set", &taken).print();
    if blocks > 0 {
        let setting =
            setting.with("pool", blocks * row.per_block).with_text("coins", "engine").with("stock", stock);
        let mean = |what, f: &dyn Fn(&Signed) -> (u64, u64)| {
            let each: Vec<_> = signing.iter().map(f).map(|(of, over)| (of as f64, over)).collect();
            Row::mean(DESIGN, &setting, what, "count", &each).print()
        };
        mean("attempts", &|x| (x.counts.attempts, x.made));
        mean("blocks", &|x| (x.counts.blocks, x.made));
        mean("format-pass", &|x| (x.made, x.counts.passes));
        mean("sessions", &|x| (x.pool.1, 1));
        mean("rounds-commit", &|x| (x.counts.ahead, x.made));
        Row::exact(DESIGN, &setting, "store-pool", held, "B").print();
        let pools: Vec<_> = signing.iter().map(|x| vec![x.pool.0.clone()]).collect();
        report_part(DESIGN, &setting, "pool", &pools);
        let filing: Vec<_> = files.iter().map(|f| vec![f.tally(row.n, row.n)]).collect();
        if starts > 0 {
            Row::mean(DESIGN, &setting, "sessions-first", "count", &begun).print();
            report_part(DESIGN, &setting, "first", &firsts);
        }
        if starts > 0 && row.centred() {
            let both =
                |(own, file): (&Vec<Tally>, &Vec<Tally>)| own.iter().map(|x| sum(&[x, &file[0]])).collect();
            report_part(
                DESIGN,
                &setting,
                "first-file",
                &firsts.iter().zip(&filing).map(both).collect::<Vec<_>>(),
            );
        }
        if row.centred() {
            report_part(DESIGN, &setting, "file", &filing);
            File::report(DESIGN, &setting, &files);
        }
        let (made, [message, sig]): (common::Made, _) = (key.expect("a key"), &signing[keys - 1].last);
        let pk = made.record.public().pk;
        report_verifier(DESIGN, &setting, [&pk, message, sig], &made.strings, || {
            store::verify(&made.description, made.record.kid(), &made.strings[0], &made.strings[1])
                .is_ok_and(|record| record.public().pk == pk)
        });
        let (meters, counts): (Vec<_>, Vec<_>) =
            signing.into_iter().map(|x| (x.meter, (x.counts, x.made))).unzip();
        let counts: Vec<_> = counts.iter().map(|c| (&c.0, c.1)).collect();
        glaze_run::long_rows(DESIGN, &setting, &meters, &counts).iter().for_each(Row::print);
    }
}

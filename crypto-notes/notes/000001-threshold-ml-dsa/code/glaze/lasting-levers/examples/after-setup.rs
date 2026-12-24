//! The first session on a new store against later sessions of its size, as the benchmark times them: no block is used,
//! and the time is that of the busiest signer. Beside it stand the mean over the signers, the pages that the process
//! takes from the system (Linux), the change of its resident memory and the time that the system spends on it.
//! RUSTFLAGS="-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false" taskset -c 0-7
//! cargo run --release -p glaze-lasting-levers --example after-setup -- rows=142 blocks=5 groups=2 setup=1
//! These are the flags and the eight processors of the stored rows, which took the allocator's default settings.
//! The words are those of the benchmark, with keys= (5) and sessions= for each key (6). With setup=0 stores are dealt.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use common::host::Disk;
use common::keys::{Signing, Source};
use common::run::Desk;
use glaze_joined::form::Form as Kind;
use glaze_lasting_levers::params::Form;
use glaze_lasting_levers::pool::Request;
use harness::meter::{Meter, Phase::Online};
use harness::seed::Seeds;
use moulin_mpc::engine::Lattice;

const NAMES: [&str; 5] =
    ["ms of the busiest", "ms in the mean", "new pages", "MB gained", "ms in the system"];

fn number(name: &str, or: u64) -> u64 {
    let word = std::env::args().find_map(|a| Some(a.strip_prefix(name)?.strip_prefix('=')?.to_string()));
    word.map_or(or, |x| x.parse().expect("a number"))
}

/// Page faults with no read from disk, resident pages of 4 KiB, and ticks of 10 ms in the system.
fn counts() -> [f64; 3] {
    let text = std::fs::read_to_string("/proc/self/stat").expect("Linux");
    let fields = Vec::from_iter(text.rsplit(')').next().expect("a name").split_whitespace());
    [7, 21, 12].map(|i| fields[i].parse().expect("a number"))
}

fn median(mut x: Vec<f64>) -> f64 {
    x.sort_by(f64::total_cmp);
    (x[x.len() / 2] + x[(x.len() - 1) / 2]) / 2.0
}

fn main() {
    let (row, kind, made) = (number("rows", 142), Kind::PLAIN, number("setup", 1) == 1);
    let (blocks, groups) = (number("blocks", 5) as usize, number("groups", 2) as usize);
    let source = if number("generated", 0) == 1 { Source::Generated } else { Source::Dealt };
    let seeds =
        Vec::from_iter((0..number("keys", 5)).map(|k| Seeds::Run(1000 * row + kind.kind as u64 + (k << 32))));
    let keys = Signing::several(row as u8, kind, source, &seeds);
    let core = keys[0].group.row.core;
    let mut all = Vec::new();
    println!("key | for each session in turn: {}", NAMES.join(", "));
    for (k, (key, &seeds)) in keys.iter().zip(&seeds).enumerate() {
        let (group, members) = (key.group.clone(), key.members());
        let mut disks = if made {
            let mut disks = Vec::from_iter((0..core.n).map(|_| Disk::memory()));
            let mut meter = Meter::new(core.n).with_long_steps();
            common::made::<Lattice>(&mut meter, &members, &mut disks, Form::SAMPLES, seeds);
            disks
        } else {
            common::dealt(Form::SAMPLES, &members, &seeds.get("stores", 0, 0))
        };
        disks.truncate(core.signers);
        let mut hosts = common::hosts(&group, disks, key.formed(0).0);
        let name = *hosts[0].loaded.name();
        let request =
            Request::new(&group, &name, Form::SAMPLES, &key.sets[0], blocks, groups, common::LEVERS)
                .expect("a request");
        let mut sessions = Vec::new();
        for run in 0..number("sessions", 6) {
            let (mut meter, before) = (Meter::new(core.n), counts());
            meter.begin(Online);
            let mut desk = Desk { meter: &mut meter, group: &group, hosts: &mut hosts, seeds };
            // An honest session may end early. It is named, its cost counts, and another follows.
            let mut whole = |t| {
                let open = desk.open(&request, 1 << 30 | run << 2 | t);
                let open = open.and_then(|mut open| desk.finish(&mut open).map(|()| open));
                open.inspect_err(|why| println!("{k} | session {run} ended early: {why:?}")).ok()
            };
            let mut open = (0..4).find_map(&mut whole).expect("a session");
            desk.settle(&mut open).expect("the last reply");
            let (after, times) = (counts(), &meter.of(Online).cpu);
            let [pages, kept, ticks] = std::array::from_fn(|i| after[i] - before[i]);
            let (busiest, sum) = (times.iter().copied().fold(0.0, f64::max), times.iter().sum::<f64>());
            sessions.push([
                1e3 * busiest,
                1e3 * sum / core.signers as f64,
                pages,
                kept * 4096e-6,
                10.0 * ticks,
            ]);
        }
        let shown = sessions.iter().map(|s| s.map(|x| format!("{x:.0}")).join(", "));
        println!("{k} | {}", Vec::from_iter(shown).join("; "));
        all.push(sessions);
    }
    let first = |i: usize| median(all.iter().map(|s| s[0][i]).collect());
    let later = |s: &Vec<[f64; 5]>, i: usize| median(s[1..].iter().map(|x| x[i]).collect());
    for (i, what) in NAMES.into_iter().enumerate() {
        let rest = median(all.iter().map(|s| later(s, i)).collect());
        println!("{what}, median over keys: first {:.1}, later {rest:.1}", first(i));
    }
    let mut more = Vec::from_iter(all.iter().map(|s| 100.0 * (s[0][0] / later(s, 0) - 1.0)));
    more.sort_by(f64::total_cmp);
    let (least, most) = (more[0], more[more.len() - 1]);
    println!("the first session takes {:.0}% longer ({least:.0} to {most:.0} over the keys)", median(more));
}

//! Rows of benchmarks/commonware.md. group=NAME picks costs, table, stress, loss, late, timed, locked, real or
//! single.
//! 17-of-25 keeps the cells of that size and only=FORM one form beside BLS, but the costs always run whole.
//! block=1000 replaces the block sizes of each part that names any, and skips parts on the default, 100000.
//! With no group all run, which takes many hours, and the word quick makes one small run.
use chain_sim::report::command;
use harness::Row;

const BLS: &str = "threshold-bls-seed";
const MAIN: &str = "threshold-bls-seed,list-certificate,list-certificate+";
const ALL: &str = "threshold-bls-seed,bls-threshold,bls-aggregate,ed25519-list,list-certificate,\
                   list-certificate+,prepared-lists+";

/// The sizes of committee and the other words of each part of a group.
fn parts(group: &str) -> Vec<(&'static [usize], String)> {
    let faults = "warm=8 seconds=20 fault=silent-spread,silent-row";
    let window = "window=linux warm=10 seconds=30";
    // Windows that are seldom full settle slowly under rare losses.
    let loss = "loss=1000,10000 warm=120 seconds=60";
    match group {
        "table" => vec![
            (&[4, 10, 25, 37, 64, 100], format!("form={ALL} block=1000,100000")),
            (&[25, 64], format!("form={MAIN} block=1000,100000 mbit=100 seconds=20")),
            (&[25, 37, 64], format!("form={BLS},bls-threshold,list-certificate+ {faults}")),
            (
                &[50],
                format!("form={MAIN},bls-aggregate regions=5 block=1000,100000 mbit=1000,10000 seconds=20"),
            ),
            (&[50], format!("form={MAIN} regions=5 mbit=10000 library=ml-dsa seconds=20")),
            (&[25, 64, 100], format!("form={BLS},list-certificate+ library=ml-dsa")),
            (&[25, 64], format!("form={MAIN} cores=1,4")),
            (&[25, 64], format!("form={BLS},list-certificate+ slow=0,2,5")),
        ],
        "stress" => vec![
            (
                &[25, 37, 64],
                format!("form={MAIN},bls-threshold,prepared-lists+ warm=8 seconds=30 fault=one-holder,stop"),
            ),
            (
                &[25, 37, 64],
                format!("form={MAIN},bls-threshold,prepared-lists+ warm=8 seconds=60 fault=mute"),
            ),
            (
                &[25, 37, 64],
                format!(
                    "form={BLS},bls-threshold,list-certificate+,prepared-lists+ warm=8 seconds=60 fault=flood"
                ),
            ),
            (&[64], format!("form={BLS} block=80000 warm=8 seconds=60 fault=flood")),
            (&[25], format!("form={MAIN} {window}")),
            (&[50], format!("form={MAIN} regions=5 mbit=10000 block=1000,100000 {window}")),
            (
                &[50],
                format!(
                    "form={BLS},list-certificate+ regions=5 mbit=10000 window=linux idle=90 warm=150 seconds=30"
                ),
            ),
        ],
        "loss" => vec![
            (&[25, 37, 64], format!("form={MAIN} block=1000 window=linux warm=20 seconds=20")),
            (&[25, 37, 64], format!("form={MAIN} block=1000 window=linux {loss}")),
            // Windows open for large blocks once each validator has led.
            (&[25, 37], format!("form={MAIN} block=100000 window=kept warm=60 seconds=20")),
            (&[25, 37], format!("form={MAIN} block=100000 window=kept {loss}")),
        ],
        "late" => {
            let forms = format!("form={BLS},list-certificate+");
            vec![(&[25, 37, 64], format!("{forms} block=1000,100000 fault=late warm=60 seconds=40"))]
        }
        "timed" => vec![
            // This part comes first, since a run fails if the root is too slow, and the group with it.
            (&[10, 25], format!("form={BLS},rooted-side-signer+ clock=timed warm=4 seconds=20")),
            (
                &[4, 10, 25, 37],
                format!("form={MAIN},side-signer+,side-signer-spread+,pq-identity+ clock=timed warm=4"),
            ),
            (
                &[64],
                format!("form={BLS},list-certificate+,side-signer+,side-signer-spread+ clock=timed warm=4"),
            ),
            (&[25, 37], format!("form={BLS},side-signer+,side-signer-spread+ clock=timed {faults},mute")),
        ],
        "locked" => vec![
            (
                &[4, 10, 25, 37, 64, 100],
                format!("form={BLS},list-certificate+,freshet+ clock=timed warm=4 block=1000,100000"),
            ),
            (&[25, 37], format!("form={BLS},list-certificate+,freshet+ clock=timed {faults},one-holder")),
            (&[25, 37], format!("form={BLS},freshet-liars+ clock=timed warm=4")),
            (&[50], format!("form={BLS},list-certificate+,freshet+ clock=timed regions=5 seconds=20")),
        ],
        "real" => vec![
            (&[4, 10, 25, 37], format!("form={MAIN},pq-identity+ clock=real")),
            (&[25], format!("form={MAIN} clock=real block=1000")),
            (&[25], format!("form={BLS},list-certificate+ clock=real slow=0,5")),
            (&[25], format!("form={BLS},list-certificate+ clock=real {faults},flood")),
        ],
        "single" => vec![(&[25], format!("form={MAIN} clock=real,timed,table cores=1 block=1000,100000"))],
        "small" => vec![(&[4], format!("form={MAIN} seconds=3"))],
        "costs" => Vec::new(),
        _ => panic!("no group is named {group}"),
    }
}

fn main() {
    let words: Vec<String> = std::env::args().collect();
    let all = "costs,table,stress,loss,late,timed,locked,real,single";
    let all = if harness::bench::quick() { "small" } else { all };
    let groups = words.iter().find_map(|word| word.strip_prefix("group=")).unwrap_or(all);
    groups.split(',').for_each(|group| run(group, &words));
}

fn run(group: &str, words: &[String]) {
    let sizes: Vec<usize> = words.iter().filter_map(|word| word.split_once("-of-")?.1.parse().ok()).collect();
    let block = words.iter().find(|word| word.starts_with("block=")).map_or("", String::as_str);
    let only = words.iter().find_map(|word| word.strip_prefix("only="));
    let processors = std::thread::available_parallelism().map_or(1, |count| count.get());
    let threads = std::env::var("METER_THREADS").map_or(processors, |count| count.parse().expect("a number"));
    let rows = |words: String| command(&words.split_whitespace().map(String::from).collect::<Vec<_>>());
    let mut seen = Vec::new();
    if group == "costs" {
        let file = std::env::temp_dir().join(format!("chain-sim-costs-{}", std::process::id()));
        seen = rows(format!("n=4,10,25,37,50,64,100 repeats=0 threads={threads} costs={}", file.display()));
        std::fs::remove_file(file).expect("the table was written");
    }
    let repeats = if group == "small" { 1 } else { 3 };
    for (all, words) in parts(group) {
        if !words.contains("block=") && !["", "block=100000"].contains(&block) {
            continue;
        }
        if only.is_some_and(|form| !words.split([',', ' ', '=']).any(|word| word == form)) {
            continue;
        }
        let forms = only.map_or(String::new(), |form| format!("form={BLS},{form}"));
        for n in all.iter().filter(|n| sizes.is_empty() || sizes.contains(n)) {
            // A run holds up to 1 MB for each pair of validators, or 5 MB if it keeps all blocks, and all runs
            // together stay under 32 GB. Timed runs share the machine with at most three others.
            let most = if words.contains("clock=timed") { 4 } else { threads };
            let pair = if words.contains("fault=late") { 5 } else { 1 };
            let threads = threads.min(most).min(32_000 / (pair * n * n));
            seen.extend(rows(format!("n={n} {words} repeats={repeats} threads={threads} {block} {forms}")));
        }
    }
    // A cell that two parts share gives its rows once.
    let mut printed = std::collections::HashSet::new();
    for row in seen {
        let line = Row { setting: row.setting.clone().with_text("group", group), ..row }.json();
        if printed.insert(line[..line.find(",\"value\"").expect("a value")].to_string()) {
            println!("{line}");
        }
    }
}

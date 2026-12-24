//! Memory and time of one party in key generation (proofs/glaze-keygen.md, section 5). Each party is a process of its
//! own, which holds its run and the message at hand, and this process relays.
//! cargo run --release -p glaze-keygen --example party -- row=26 sets=all threads=32 alone=1   (Linux; 23 GB)
//!
//! The words row= and sets= are those of the benchmark, threads= are those of each party, and run= picks the seeds.
//! All parties run the five rounds and Load, or with alone=1 rounds 1 and 2, and then party 0 alone makes round 3,
//! which holds the key check. The first line gives the most bytes of the heap and the peak of resident bytes, each at
//! the party that holds most. The next gives the heap of party 0 at the start and at the peak of each part of round 3
//! that its threads share. With times=1 a last line gives its processor time in these parts, which is meant for the
//! RUSTFLAGS of bench.sh.
#[path = "../../core/tests/common/heap.rs"]
mod heap;

use glaze::list::{self, List};
use glaze_keygen::run::{KeyGen, Next, Relay};
use glaze_keygen::{Job, Workers, store};
use harness::meter::measured;
use harness::seed::Seeds;
use std::io::{Read, Write};
use std::process::{Command, Stdio};
use std::sync::Mutex;

fn word(name: &str) -> Option<String> {
    std::env::args().find_map(|a| Some(a.strip_prefix(name)?.strip_prefix('=')?.to_string()))
}

fn number(name: &str, or: usize) -> usize {
    word(name).map_or(or, |x| x.parse().expect("a number"))
}

fn put(to: &mut impl Write, bytes: &[u8]) {
    to.write_all(&(bytes.len() as u64).to_le_bytes()).and_then(|()| to.write_all(bytes)).expect("a pipe");
    to.flush().expect("a pipe");
}

/// The next string, or None if the pipe is closed.
fn get(from: &mut impl Read) -> Option<Vec<u8>> {
    let mut length = [0; 8];
    from.read_exact(&mut length).ok()?;
    let mut out = vec![0; u64::from_le_bytes(length) as usize];
    from.read_exact(&mut out).expect("a pipe");
    Some(out)
}

/// Runs each job on a thread of its own. It notes the peak of the heap outside its calls, and for each call the heap
/// at its start and peak and the processor time.
struct Noting(usize, Mutex<(usize, Vec<[f64; 3]>)>);

impl Workers for Noting {
    fn count(&self) -> usize {
        self.0
    }

    fn run(&self, jobs: Vec<Job<'_>>) {
        let (before, start) = (heap::most(), heap::held());
        let spent =
            measured(|| std::thread::scope(|s| jobs.into_iter().for_each(|job| drop(s.spawn(job))))).1;
        let (mut noted, most) = (self.1.lock().expect("a lock"), heap::most());
        noted.0 = noted.0.max(before).max(most);
        noted.1.push([start as f64, most as f64, spent.0]);
    }
}

/// A party. Its last string holds the peaks of heap and resident bytes, the processor and elapsed time of round 3 and
/// of all its calls, and three numbers for each part of round 3.
fn party(i: usize, seeds: Seeds) {
    let (mut from, mut to) = (std::io::stdin().lock(), std::io::stdout().lock());
    let workers = Noting(number("threads", 1), Mutex::new((0, Vec::with_capacity(3))));
    let description = get(&mut from).expect("a description");
    let start = || KeyGen::start(&seeds.get("party", i, 0), i, &description, 1, &seeds.get("run", i, 0));
    let (started, mut all) = measured(start);
    let (run, message) = started.expect("a start");
    put(&mut to, &{ message });
    let (mut run, mut kept, mut third) = (Some(run), None, (0.0, 0.0));
    for round in 2..7 {
        let Some(reply) = get(&mut from) else { break };
        let Some(own) = run.take() else {
            let (kid, stored): (_, zeroize::Zeroizing<Vec<u8>>) = kept.take().expect("a string");
            let (loaded, spent) = measured(|| store::load(&description, (&kid, i), &stored, &reply));
            all = (all.0 + spent.0, all.1 + spent.1);
            loaded.expect("a store");
            break;
        };
        let (next, spent) = measured(|| own.reply(&reply, &workers));
        all = (all.0 + spent.0, all.1 + spent.1);
        third = if round == 3 { spent } else { third };
        match next.expect("a round that passes") {
            Next::Send(next, message) => (run = Some(*next), put(&mut to, &message)).0,
            Next::Certify { record, stored, message } => {
                (kept = Some((store::kid(&record), stored)), put(&mut to, &message)).0
            }
        }
    }
    let (heap, status) = (heap::most(), std::fs::read_to_string("/proc/self/status").expect("Linux"));
    let line = status.lines().find_map(|l| l.strip_prefix("VmHWM:")).expect("a peak");
    let resident = 1024.0 * line.trim_end_matches("kB").trim().parse::<f64>().expect("a number");
    let noted = workers.1.into_inner().expect("a lock");
    let head = [noted.0.max(heap) as f64, resident, third.0, third.1, all.0, all.1];
    put(&mut to, &Vec::from_iter(head.iter().chain(noted.1.as_flattened()).flat_map(|x| x.to_le_bytes())));
}

fn choose(n: usize, k: usize) -> usize {
    (0..k).fold(1, |x, j| x * (n - j) / (j + 1))
}

fn main() {
    let seeds = Seeds::Run(number("run", 1) as u64);
    if let Some(i) = word("party") {
        return party(i.parse().expect("a number"), seeds);
    }
    heap::control();
    let (at, alone) = (number("row", 1) as u8, number("alone", 0) == 1);
    let row = list::row(at).expect("a row");
    let listed = word("sets").filter(|x| x != "all").map_or(0, |x| x.parse().expect("a number"));
    let ring = |x: usize| (0..row.signers).map(|p| 1u32 << ((x * row.n / listed + p) % row.n)).sum();
    let mut sets: Vec<u32> = (0..listed).map(ring).collect();
    sets.sort();
    let keys = Vec::from_iter((0..row.n).map(|i| store::enrol(&seeds.get("party", i, 0))));
    let description =
        store::describe(&List::new(&row, &[at], &sets).expect("a list"), 192, &keys).expect("a description");
    let start = |i: usize| {
        let mut call = Command::new(std::env::current_exe().expect("a path"));
        call.args(std::env::args().skip(1)).arg(format!("party={i}"));
        let mut child = call.stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().expect("a process");
        let ends = (child.stdin.take(), child.stdout.take().expect("a pipe"));
        (child, ends.0, ends.1)
    };
    let (mut parties, mut relay) =
        (Vec::from_iter((0..row.n).map(start)), Relay::new(&description).expect("a relay"));
    let mut replies = vec![description; row.n];
    for round in 1..7 {
        if alone && round == 3 {
            // A closed pipe ends a party.
            parties[1..].iter_mut().for_each(|p| p.1 = None);
            replies.truncate(1);
        }
        parties.iter_mut().zip(&replies).for_each(|(p, m)| put(p.1.as_mut().expect("a pipe"), m));
        if round == 6 {
            break;
        }
        let sent = parties.iter_mut().take(replies.len()).map(|p| get(&mut p.2).expect("a message"));
        let sent = Vec::from_iter(sent);
        if sent.len() < row.n {
            parties[0].1 = None;
            break;
        }
        replies = relay.round(&sent).expect("replies");
    }
    let read = |b: &[u8]| f64::from_le_bytes(b.try_into().expect("eight bytes"));
    let said = parties.iter_mut().map(|p| get(&mut p.2).expect("a report").chunks(8).map(read).collect());
    let said: Vec<Vec<f64>> = said.collect();
    assert!(parties.iter_mut().all(|p| p.0.wait().expect("an end").success()));
    let mb = |x: f64| format!("{:.*} MB", if x < 1e8 { 2 } else { 0 }, x / 1e6);
    let most = |x: usize| mb(said.iter().map(|s| s[x]).fold(0.0, f64::max));
    println!("{} of {}, row {at}: heap {}, resident {}", row.t, row.n, most(0), most(1));
    // Sums over subsets take three parts. Direct sums are formed beside the draws.
    let (own, parts) = (&said[0], said[0][6..].chunks(3));
    let names =
        if parts.len() == 3 { &["draws", "sums", "check"][..] } else { &["draws with sums", "check"] };
    let each = |f: &dyn Fn(&[f64]) -> String| {
        Vec::from_iter(names.iter().zip(parts.clone()).map(|(name, p)| format!("{name} {}", f(p)))).join(", ")
    };
    let draws = (0..row.n - row.t + 1).map(|a| choose(row.n - 1, a)).sum::<usize>();
    let own_sets = sets.iter().filter(|&s| s & 1 == 1).count();
    let rests = if listed == 0 { choose(row.n - 1, row.signers - 1) } else { own_sets };
    println!(
        "  {draws} draws, {rests} rests; heap in {}",
        each(&|p| format!("{} to {}", mb(p[0]), mb(p[1])))
    );
    if number("times", 0) == 1 {
        let (drawing, left) = (own[8], own[2] - own[8]);
        println!(
            "  round 3 {:.2} s ({:.2} s elapsed) of {:.2} s: {}; {:.3} ms a draw; the others of round 3 {:.3} ms a \
             rest, {:.1}% of all",
            own[2],
            own[3],
            own[4],
            each(&|p| format!("{:.2} s", p[2])),
            1e3 * drawing / draws as f64,
            1e3 * left / rests as f64,
            100.0 * left / own[4]
        );
    }
}

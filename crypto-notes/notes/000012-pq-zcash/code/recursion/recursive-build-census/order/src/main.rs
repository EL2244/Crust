//! order DIR [REMOVALS]: tests the circuit files DIR/c.ID, then plants faults and removes constraints one at a time.
//! It fails if a file has a fault, or if a planted fault or a removal passes.
mod check;
mod format;
mod system;
use check::*;
use system::*;

const IDS: [(u64, &str); 16] = [
    (1, "hs"),
    (2, "up"),
    (3, "hv"),
    (4, "bd"),
    (5, "pay"),
    (6, "mg"),
    (7, "mv"),
    (8, "null"),
    (9, "sgx"),
    (10, "val"),
    (11, "rl"),
    (16, "wr"),
    (17, "wc"),
    (18, "dn"),
    (19, "imp"),
    (65, "seal"),
];

fn run() {
    let a: Vec<String> = std::env::args().collect();
    let removals: usize = a.get(2).map_or(0, |x| x.parse().unwrap());
    let (mut entries, mut stored, mut removed, mut missed, mut wrong) = (0, 0, 0, 0, 0);
    for (id, name) in IDS {
        let c = Circuit::read(&format!("{}/c.{id}", a[1]));
        let r = check(&c);
        (entries, stored) = (entries + c.entries, stored + c.stored);
        let kids = r.children.first().map_or("none".into(), |k| {
            format!("{} {}, {} steps, first challenge from step {}", r.children.len(), k.0, k.1, k.2)
        });
        let fold = r.fold.map_or("none".into(), |f| {
            format!("{} steps, first challenge from step {}, {} words of hints", f.0, f.1, r.hints)
        });
        println!(
            "{name} ({id}): entries {}, stored {}, rows {:?}; calls for keys, steps, trees, headers and pads, the rest {:?}",
            c.entries, c.stored, c.rows, r.calls
        );
        println!("  children {kids}; fold {fold}; faults {}", r.faults.len());
        r.faults.iter().for_each(|(f, (n, at))| println!("  {f}: {n}, first at {at}"));
        wrong += r.faults.len();
        if removals > 0 && r.fold.is_some() {
            wrong += plant(&c, &r);
            let x = remove(&c, &r, if c.cap > 20000 { removals / 10 } else { removals });
            (removed, missed) = (removed + x.0, missed + x.1);
        }
    }
    println!("all circuits: entries {entries}, stored {stored}; ties removed {removed}, not flagged {missed}");
    std::process::exit((wrong + missed > 0) as i32);
}

/// Plants faults one at a time, and counts those that pass.
fn plant(c: &Circuit, r: &Report) -> usize {
    let one = |w: u32| vec![(w, [1, 0, 0])];
    let try_one = |what: &str, change: &dyn Fn(&mut Vec<Eq>)| {
        let mut d = c.clone();
        change(&mut d.eqs);
        let found: Vec<_> = check(&d).faults.into_keys().collect();
        println!("  planted {what}: {found:?}");
        found.is_empty() as usize
    };
    let read = |what, w: Option<u32>| {
        w.map_or(0, |w| try_one(what, &|e| e.push(Eq { ps: vec![(one(w), one(w))], c: one(w), k: true })))
    };
    let tie = |what, w: Option<u32>| {
        w.map_or(0, |w| {
            try_one(what, &|e| e.push(Eq { ps: vec![], c: [one(w), one(r.challenge.unwrap())].concat(), k: true }))
        })
    };
    let free = |what, w: u32| try_one(what, &|e| e.retain(|x| x.words().all(|y| y != w)));
    read("read of the first step", r.silent)
        + read("read of its upper half", r.upper)
        + read("read of a hash key", r.key)
        + tie("challenge in an earlier step", r.early)
        + tie("challenge in the application", r.plain)
        + free("index bits apart from their test", r.test.unwrap())
        + free("id apart from the header", c.word(c.zb, 173))
}

/// Removes single equations over K that tie an input of a call of the verifier, the fold or a header.
fn remove(c: &Circuit, r: &Report, n: usize) -> (usize, usize) {
    let ties: Vec<usize> = (0..c.eqs.len())
        .filter(|&i| c.eqs[i].ps.is_empty() && c.eqs[i].words().any(|w| r.inputs.contains(&w)))
        .collect();
    let mut x = 0x9e3779b97f4a7c15u64 ^ c.id;
    let picks: Vec<usize> = (0..n.min(ties.len()))
        .map(|i| {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let (lo, hi) = (i * ties.len() / n.min(ties.len()), (i + 1) * ties.len() / n.min(ties.len()));
            ties[lo + (x >> 33) as usize % (hi - lo)]
        })
        .collect();
    let missed: Vec<usize> = std::thread::scope(|s| {
        let work = |p: &[usize]| -> Vec<usize> {
            let pass = |&&i: &&usize| {
                let mut d = c.clone();
                d.eqs.swap_remove(i);
                check(&d).faults.is_empty()
            };
            p.iter().filter(pass).copied().collect()
        };
        let jobs: Vec<_> = picks
            .chunks(picks.len().div_ceil(6))
            .map(|p| std::thread::Builder::new().stack_size(1 << 28).spawn_scoped(s, move || work(p)).unwrap())
            .collect();
        jobs.into_iter().flat_map(|j| j.join().unwrap()).collect()
    });
    println!("  ties {}, removed {}, not flagged {}", ties.len(), picks.len(), missed.len());
    for &i in &missed {
        println!("    {:?}", c.eqs[i].c.iter().map(|e| (c.place(e.0), e.1[0])).collect::<Vec<_>>());
    }
    (picks.len(), missed.len())
}

fn main() {
    std::thread::Builder::new().stack_size(1 << 28).spawn(run).unwrap().join().unwrap();
}

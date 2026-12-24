//! evaluate MODULE [I N]: evaluates the compiled evaluations of a module (the I-th of N parts of them) from the terms that the kernel
//! has checked, with nothing of Lean's compiler or run time.  See README.md.
//! For work on this program: ONLY=text selects axioms, TRACE=text prints the code of functions, SAMPLE=seconds tells where the time goes,
//! ROOM=GiB bounds the stacks (32).
mod code;
mod heap;
mod num;
mod occur;
mod olean;
mod place;
mod prim;
mod run;
mod simp;
mod term;
use {heap::*, olean::*, std::io::Write};
fn work() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (i, n): (usize, usize) = if args.len() == 3 { (args[1].parse().unwrap(), args[2].parse().unwrap()) } else { (1, 1) };
    let t0 = std::time::Instant::now();
    let mut env = Env::new(&std::env::var("LEAN_PATH").unwrap());
    let m = env.load(&args[0]);
    assert!(env.modules.contains_key("Init"), "the primitives are those of Lean's library");
    let mut g = code::Gen::default();
    g.s.tm.consts = env.consts;
    g.s.tm.late = env.late;
    g.s.tm.spans = env.spans;
    g.consts.push(imm(0));
    if let term::T::Val(v) = *g.s.tm.none() {
        g.consts.push(v);
    }
    g.trace = std::env::var("TRACE").ok();
    g.s.tm.rules.insert("WellFounded.Nat.fix".into(), "WellFounded.Nat.fix_eq".into());
    g.s.tm.rules.insert("Isa.Strict.checkOrderAt".into(), "Isa.Strict.checkOrderAt_fast".into());
    let sp = unsafe { mmap(0, room() << 1, 3, 0x4022, -1, 0) } as *mut V;
    let end = sp as usize + (room() << 1) - (1 << 24); // beyond it the machine's stack cannot be written
    assert!(unsafe { mmap(end, 1 << 24, 0, 0x32, -1, 0) } == end);
    let all: Vec<(O, O)> = arr(fld(m, 2))
        .iter()
        .filter_map(|&c| {
            let (x, (eq, a)) = (term::cv(c, 0), term::spine(term::cv(c, 2)));
            let is = |e: O, s: &str| tag(e) == 4 && name(fld(e, 0)) == s;
            (tag(c) == 0
                && name(x).split('.').rev().nth(2) == Some("_native")
                && is(eq, "Eq")
                && a.len() == 3
                && is(a[0], "Bool")
                && is(a[2], "Bool.true"))
            .then(|| (x, a[1]))
        })
        .collect();
    if let Ok(s) = std::env::var("SAMPLE") {
        std::thread::spawn(move || {
            let mut c: Map<usize, u64> = Map::default();
            for _ in 0..s.parse::<u64>().unwrap() * 500 {
                std::thread::sleep(std::time::Duration::from_millis(2));
                *c.entry(unsafe { std::ptr::read_volatile(&raw const run::NOW) } as usize).or_default() += 1;
            }
            let mut p: Vec<_> = c.into_iter().filter(|x| x.0 != 0).map(|x| (x.1, x.0)).collect();
            p.sort();
            for x in p.iter().rev().take(30) {
                let f = unsafe { &*(x.1 as *const code::Fun) };
                eprintln!("{} f{} {} calls {} frame {}", x.0, f.id, f.name, f.calls, f.frame);
            }
            eprintln!("{} calls, {} copied", unsafe { run::STEPS }, unsafe { COPIED });
            std::process::exit(4)
        });
    }
    println!("MODULE {} {} {}", args[0], all.len(), t0.elapsed().as_millis());
    for (j, &(x, e)) in all.iter().enumerate() {
        if j % n != i - 1 || std::env::var("ONLY").map_or(false, |s| !name(x).contains(&s)) {
            continue;
        }
        let t0 = std::time::Instant::now();
        let c = g.s.tm.anon(e);
        let f = g.instance(c, vec![]);
        let v = g.once(f, sp);
        let r = if v == imm(1) {
            "true".into()
        } else if v == imm(0) {
            "false".into()
        } else {
            format!("stuck {}", g.s.tm.why[*w(v, 0)])
        };
        println!("AXIOM {} {} {}", name(x), t0.elapsed().as_millis(), r);
        std::io::stdout().flush().unwrap();
    }
    for u in &g.s.tm.used {
        println!("USED {u}");
    }
    println!("END");
}
fn room() -> usize { std::env::var("ROOM").map_or(32, |s| s.parse().unwrap()) << 30 }
fn main() { std::thread::Builder::new().stack_size(room()).spawn(work).unwrap().join().unwrap_or_else(|_| std::process::exit(3)) }

//! final base|v3|v4 PASSES PART [FILTER]: one line per case and pass: name, checksum, peak heap, calibration, samples (microseconds).
//! With PASSES = profile: samples of the program counter during the cases. With SSBD=1: each call runs under `ssbd`, and a last case is empty.
mod profile;
use std::time::Instant;
use sylvanite::{ssbd, ssbd_is_on};
use sylvanite_final::*;
use sylvanite_ct::cpu::{Level, level, limit};

fn timed<R>(f: impl FnOnce() -> R) -> f64 {
    let t = Instant::now();
    std::hint::black_box(f());
    t.elapsed().as_secs_f64() * 1e6
}

/// Runs the calls of sample i at a place in the stack's page that depends on i alone: the place changes the time of AVX2 code.
fn placed(i: u32, calls: Vec<Call>) {
    extern "C" fn go(calls: *mut Option<Vec<Call>>) {
        // SAFETY: the pointer comes from below.
        std::hint::black_box(run(unsafe { &mut *calls }.take().unwrap()));
    }
    let (p, down) = (&mut Some(calls) as *mut Option<Vec<Call>>, 4096 + (i as usize * 37 * 16) % 4096);
    // SAFETY: the stack pointer moves down by less than three pages, stays aligned to 16 bytes and is restored.
    #[cfg(target_arch = "x86_64")]
    unsafe {
        std::arch::asm!("mov r12, rsp", "and rsp, -4096", "sub rsp, {d}", "call {f}", "mov rsp, r12",
            d = in(reg) down, f = sym go, in("rdi") p, out("r12") _, clobber_abi("C"))
    };
    #[cfg(target_arch = "aarch64")]
    unsafe {
        std::arch::asm!("mov x20, sp", "and x9, x20, -4096", "sub sp, x9, {d}", "bl {f}", "mov sp, x20",
            d = in(reg) down, f = sym go, in("x0") p, out("x20") _, out("x9") _, clobber_abi("C"))
    };
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    limit(match a[1].as_str() {
        "v4" => Level::V4,
        "v3" => Level::V3,
        _ => Level::Base,
    });
    eprintln!("level {:?}", level());
    let mut cases = Vec::new();
    for g in (0..GROUPS.len()).filter(|&g| wanted(g, &a[3])) {
        let (list, sizes, _) = group(g);
        if a[2] != "profile" {
            print!("{sizes}");
        }
        let slow = |c: &Case| g < 4 && c.name.ends_with("keygen") || c.name.ends_with("keys");
        cases.extend(list.into_iter().filter(|c| a.get(4).is_none_or(|f| c.name.ends_with(f))).map(|c| (heap(&c), slow(&c), c)));
    }
    if std::env::var("SSBD").is_ok_and(|x| x == "1") {
        assert!(!ssbd_is_on() && ssbd(ssbd_is_on), "this system leaves no choice of SSBD to a thread");
        cases.push(((0, 0), false, Case { name: "empty".into(), samples: 9, reps: 256, prepare: Box::new(|_| Box::new(|| 0)) }));
        for (_, _, c) in &mut cases {
            let prepare = std::mem::replace(&mut c.prepare, Box::new(|_| unreachable!()));
            c.prepare = Box::new(move |k| {
                let call = prepare(k);
                Box::new(|| ssbd(call))
            });
        }
    }
    if a[2] == "profile" {
        let all: Vec<_> = (0..4).flat_map(|_| &cases).flat_map(|(_, _, c)| (0..c.samples).map(|i| (i, calls(c, i)))).collect();
        return profile::profile(|| all.into_iter().for_each(|(i, c)| placed(i, c)));
    }
    let mut quiet = f64::MAX;
    for pass in 0..a[2].parse().unwrap() {
        // Key generation is slow: one pass.
        for ((check, peak), _, c) in cases.iter().filter(|c| pass < 1 || !c.1) {
            let (mut t, mut cal) = (Vec::new(), Vec::new());
            for i in 0..c.samples {
                let calls = calls(c, i);
                let first = timed(calibrate);
                cal.push(format!("{first:.1}"));
                // Wait a little for a quiet moment.
                let mut now = first;
                for _ in 0..60 {
                    quiet = quiet.min(now);
                    if now < 1.1 * quiet {
                        break;
                    }
                    now = timed(calibrate);
                }
                t.push(format!("{:.2}", timed(|| placed(i, calls)) / c.reps as f64));
            }
            println!("{}\t{check:016x}\t{peak}\t{}\t{}", c.name, cal.join(","), t.join(","));
        }
    }
}

//! libFuzzer in the place of a campaign's fixed list of changes.
//!
//! An input identifies one message of the honest run and a list of edits to it. The honest run is played a single time,
//! leaving paused copies of the process along the way. For each input the nearest copy forks a worker that resumes from
//! that point, edits the message, plays the run to its end and comes back to the test with a report on that case alone,
//! so the test's checks apply. Coverage counters from the worker reach libFuzzer through shared memory.
//!
//! FUZZ_CAMPAIGN selects a campaign of the test by its number; FUZZ_ARGS holds libFuzzer's arguments; FUZZ_SINGLE limits
//! each input to one message.
#![allow(unsafe_code)]
use super::*;
use edit::{edit, mutate};
use std::ffi::{CString, c_char};
use std::io::{PipeReader, PipeWriter, Read, pipe};
use std::sync::OnceLock;

mod edit;

unsafe extern "C" {
    fn fork() -> i32;
    fn waitpid(process: i32, status: *mut i32, options: i32) -> i32;
    fn _exit(code: i32) -> !;
    fn alarm(seconds: u32) -> u32;
    fn atexit(call: extern "C" fn()) -> i32;
    fn mmap(at: *mut u8, len: usize, protection: i32, flags: i32, file: i32, offset: i64) -> *mut u8;
    fn LLVMFuzzerRunDriver(
        argc: *mut i32,
        argv: *mut *mut *mut c_char,
        test: extern "C" fn(*const u8, usize) -> i32,
    ) -> i32;
    fn LLVMFuzzerMutate(data: *mut u8, len: usize, most: usize) -> usize;
    static mut __start___sancov_cntrs: u8;
    static mut __stop___sancov_cntrs: u8;
}

/// The longest input, and the number of paused copies that a run leaves at most.
const INPUT: usize = 256;
const COPIES: u32 = 64;

/// Memory shared by all processes. They run one at a time.
struct Shared {
    len: usize,
    input: [u8; INPUT],
    /// Cases that were refused, that were borne, and that changed nothing.
    ends: [u64; 3],
}

static SHARED: AtomicUsize = AtomicUsize::new(0);
static WORKER: AtomicBool = AtomicBool::new(false);
/// The number of messages, the paused copies by the message at which they wait, and the pipe for their answers.
type Paused = (usize, Vec<(usize, PipeWriter)>, PipeReader);
static PAUSED: OnceLock<Paused> = OnceLock::new();

fn shared() -> &'static mut Shared {
    // SAFETY: drive maps this memory before any other use, and each caller drops the reference immediately.
    unsafe { &mut *(SHARED.load(Relaxed) as *mut Shared) }
}

/// This process's counters and their location in shared memory.
fn counters() -> (*mut u8, *mut u8, usize) {
    let (from, to) = (&raw mut __start___sancov_cntrs, &raw mut __stop___sancov_cntrs);
    (from, (SHARED.load(Relaxed) + size_of::<Shared>()) as *mut u8, to as usize - from as usize)
}

/// A field of the report. A worker ends where the test drops its report, after the checks on it.
#[derive(Debug, Default)]
pub struct End;

impl Drop for End {
    fn drop(&mut self) {
        if WORKER.load(Relaxed) {
            if std::thread::panicking() {
                std::process::abort();
            }
            let (own, common, len) = counters();
            // SAFETY: both places hold len bytes.
            unsafe {
                common.copy_from(own, len);
                _exit(0)
            }
        }
    }
}

/// Bytes 0 and 1 of an input give the number of the message.
fn place(input: &[u8], messages: usize) -> usize {
    u16::from_le_bytes([input[0], input[1]]) as usize % messages
}

/// A paused copy; it returns the input, and only in a worker.
fn serve(mut asked: PipeReader, mut answer: &PipeWriter, seconds: u32) -> Vec<u8> {
    while asked.read_exact(&mut [0]).is_ok() {
        let mut status = 0;
        // SAFETY: in the child, this thread is the only one. A run that waits for another thread hits the time limit.
        unsafe {
            match fork() {
                0 => {
                    alarm(seconds);
                    WORKER.store(true, Relaxed);
                    let Shared { len, input, .. } = *shared();
                    return input[..len].to_vec();
                }
                worker if worker > 0 && waitpid(worker, &mut status, 0) == worker => {}
                _ => status = 255,
            }
        }
        if answer.write_all(&status.to_le_bytes()).is_err() {
            break;
        }
    }
    // SAFETY: the call has no condition.
    unsafe { _exit(0) }
}

extern "C" fn one(data: *const u8, len: usize) -> i32 {
    if !(3..=INPUT).contains(&len) {
        return -1;
    }
    // SAFETY: libFuzzer hands over len bytes.
    let input = unsafe { std::slice::from_raw_parts(data, len) };
    let (messages, paused, answers) = PAUSED.get().unwrap();
    shared().len = len;
    shared().input[..len].copy_from_slice(input);
    let mut nearest = &paused.iter().rfind(|copy| copy.0 <= place(input, *messages)).unwrap().1;
    let (mut status, before) = ([0; 4], shared().ends);
    nearest.write_all(&[0]).and_then(|()| { answers }.read_exact(&mut status)).unwrap();
    if status != [0; 4] || shared().ends == before {
        eprintln!("fault: the worker ended with status {} (6 is a panic, 14 the time limit)", status[0]);
        std::process::abort();
    }
    let (own, common, len) = counters();
    // SAFETY: both places hold len bytes.
    unsafe { own.copy_from(common, len) };
    0
}

#[unsafe(no_mangle)]
extern "C" fn LLVMFuzzerCustomMutator(data: *mut u8, len: usize, most: usize, seed: u32) -> usize {
    // SAFETY: libFuzzer hands over room for most bytes.
    unsafe {
        let own = mutate(std::slice::from_raw_parts_mut(data, most), len, 3, seed);
        own.unwrap_or_else(|| LLVMFuzzerMutate(data, len, most))
    }
}

extern "C" fn counts() {
    let [refused, borne, same] = shared().ends;
    eprintln!("ends: {refused} refused, {borne} borne, {same} unchanged");
}

pub fn drive<T, E: Debug>(
    meter: impl Fn() -> Meter,
    run: impl Fn(&mut Meter, Seeds) -> Result<T, E>,
) -> Report {
    static SEEN: AtomicUsize = AtomicUsize::new(0);
    if WORKER.load(Relaxed) {
        drop(End);
    }
    let honest = |label, keep: bool| {
        let (log, mut meter, start) = (Rc::new(RefCell::new(Log::new())), meter(), Instant::now());
        let kept = log.clone();
        meter.tamper(move |hop, message| {
            kept.borrow_mut().push((hop, if keep { message.clone() } else { Vec::new() }));
            Some(message)
        });
        LARGEST.set(0);
        HELD.set((0, 0));
        run(&mut meter, Seeds::Fixed(label)).expect("the honest run passes");
        (log.take(), LARGEST.get(), HELD.get().1, start.elapsed())
    };
    let campaign = SEEN.fetch_add(1, Relaxed);
    if number("FUZZ_CAMPAIGN") != Some(campaign) {
        eprintln!("campaign {campaign} passed over");
        return Report { messages: honest("hostile/first", false).0.len(), ..Report::default() };
    }
    // Making this thread the pool's only worker keeps parallel loops from needing any thread that a fork does not copy.
    std::mem::forget(rayon::ThreadPoolBuilder::new().num_threads(1).use_current_thread().build());
    // The bounds are those of a campaign, from a second run.
    let (other, log) = (honest("hostile/second", true).0, honest("hostile/first", true).0);
    let (_, largest, peak, time) = honest("hostile/first", false);
    let (memory_bound, peak_bound) = (4 * largest + (1 << 20), 4 * peak + (1 << 20));
    let (seconds, messages) = ((20.0 * time.as_secs_f64()) as u32 + 20, log.len());
    assert!(largest > 0 && messages <= 1 << 16, "the test installs Watch, and two bytes name a message");

    // libFuzzer starts from one changed byte in the first message of each step, way and length.
    let words = std::env::var("FUZZ_ARGS").unwrap_or_default();
    let (mut kinds, mut seeds) = (Vec::new(), Vec::new());
    for (k, (hop, message)) in log.iter().enumerate() {
        let kind = (Hop { party: 0, ..*hop }, message.len());
        if !kinds.contains(&kind) {
            kinds.push(kind);
            seeds.push([k as u8, (k >> 8) as u8, 0, 2, 0, 0, 0, 1, 1]);
        }
    }
    if let Some(corpus) = words.split(' ').find(|word| std::path::Path::new(word).is_dir()) {
        seeds
            .iter()
            .for_each(|s| std::fs::write(format!("{corpus}/seed-{}", crate::hex(&s[..2])), s).unwrap());
    }

    // SAFETY: a fresh mapping, readable and writable (3), shared and of no file (0x21).
    SHARED
        .store(unsafe { mmap(0 as _, size_of::<Shared>() + counters().2, 3, 0x21, -1, 0) } as usize, Relaxed);
    let (answers, answer) = pipe().unwrap();
    let (paused, honest_len) = (Rc::new(RefCell::new(Vec::new())), Rc::new(Cell::new(0)));
    let both: Vec<_> = log.into_iter().chain(other).map(|entry| entry.1).collect();
    let (copies, length) = (paused.clone(), honest_len.clone());
    let (mut count, mut last, mut input, mut open) = (0, Instant::now(), None, false);
    let (mut meter, wide) = (meter(), std::env::var_os("FUZZ_SINGLE").is_none());
    meter.tamper(move |hop, message| {
        let k = count;
        count += 1;
        if input.is_none() && (k == 0 || last.elapsed() > time / COPIES) {
            let (asked, ask) = pipe().unwrap();
            // SAFETY: as in serve.
            match unsafe { fork() } {
                0 => {
                    drop(ask);
                    input = Some(serve(asked, &answer, seconds));
                }
                1.. => copies.borrow_mut().push((k, ask)),
                _ => std::process::abort(),
            }
            last = Instant::now();
        }
        let Some(input) = &input else { return Some(message) };
        let first = place(input, messages);
        // With an odd byte 2 the coordinator makes the same edits in its later messages of this step.
        let along = |from: Hop| !from.from_party && Hop { party: from.party, ..hop } == from;
        open = k == first || open && wide && input[2] % 2 == 1 && altered().is_some_and(along);
        if !open {
            return Some(message);
        }
        let new = edit(&input[3..], message.clone(), k, &both);
        if k == first {
            let (own, _, len) = counters();
            // SAFETY: the counters hold len bytes. Coverage counting starts at the changed message.
            unsafe { own.write_bytes(0, len) };
            if new.as_ref() == Some(&message) {
                shared().ends[2] += 1;
                drop(End);
            }
            ALTERED.set(Some(hop));
            length.set(message.len());
        }
        new
    });
    LARGEST.set(0);
    HELD.set((0, 0));
    let end = catch_unwind(AssertUnwindSafe(|| run(&mut meter, Seeds::Fixed("hostile/first")).is_ok()));
    if WORKER.load(Relaxed) {
        let (passed, asked, held) =
            (end.unwrap_or_else(|_| std::process::abort()), LARGEST.get(), HELD.get().1);
        let mut report = Report { messages, refused: !passed as usize, ..Report::default() };
        assert!(asked <= memory_bound && held <= peak_bound, "asked for {asked} bytes, held {held} bytes");
        shared().ends[passed as usize] += 1;
        if passed {
            report.borne.push(format!("{:?}, {} bytes, edited", altered().unwrap(), honest_len.get()));
        }
        return report;
    }
    assert!(end.is_ok_and(|passed| passed), "the honest run passes");
    let paused = paused.take();
    eprintln!("campaign {campaign}: {messages} messages, {time:.2?} a run, {} paused copies", paused.len());
    drop(meter);
    PAUSED.set((messages, paused, answers)).unwrap();
    let words = format!("fuzz -max_len={INPUT} {words}");
    let mut argv: Vec<_> = words.split(' ').map(|word| CString::new(word).unwrap().into_raw()).collect();
    // SAFETY: argv holds argc strings. The driver ends the process.
    unsafe {
        atexit(counts);
        std::process::exit(LLVMFuzzerRunDriver(&mut (argv.len() as i32), &mut argv.as_mut_ptr(), one))
    }
}

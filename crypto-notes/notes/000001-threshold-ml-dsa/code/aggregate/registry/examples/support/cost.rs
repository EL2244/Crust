//! What single calls cost in memory and time, for the examples that report it. It reads /proc, so it needs Linux.
//!
//! Each cell has a process of its own, so that no buffer of another cell counts as its memory. A line gives the
//! resident memory before a call and the greatest during it, in MB of 10^6 bytes, and the count of processors that
//! the calls kept busy. Huge pages that are always on add a few MB. Words: names of cells select them, runs= sets the
//! count of calls (1), and times adds the median, least and greatest time of a call.
use std::time::Instant;

fn word(key: &str) -> Option<String> {
    std::env::args().skip(1).find_map(|a| a.strip_prefix(key).map(str::to_owned))
}

/// The count of calls that the words ask for.
pub fn runs() -> usize {
    word("runs=").map_or(1, |x| x.parse().unwrap())
}

/// The text after a name in a file of the system.
fn field(file: &str, name: &str) -> Option<String> {
    let all = std::fs::read_to_string(file).unwrap();
    let line = all.lines().find_map(|l| l.strip_prefix(name))?;
    Some(line.trim_start_matches([':', ' ', '\t']).trim_end_matches(" kB").to_owned())
}

fn memory(name: &str) -> f64 {
    field("/proc/self/status", name).unwrap().parse::<f64>().unwrap() * 1024e-6
}

/// The processor time of all threads so far, in seconds. The system counts it in hundredths.
fn used() -> f64 {
    let all = std::fs::read_to_string("/proc/self/stat").unwrap();
    let after_name: Vec<_> = all.rsplit_once(')').unwrap().1.split(' ').collect();
    (after_name[12].parse::<f64>().unwrap() + after_name[13].parse::<f64>().unwrap()) / 100.0
}

fn spread(mut seconds: Vec<f64>) -> String {
    seconds.sort_by(f64::total_cmp);
    let (n, digits) = (seconds.len(), if seconds[0] < 10.0 { 2 } else { 0 });
    format!("{:.digits$} s ({:.digits$} to {:.digits$})", seconds[n / 2], seconds[0], seconds[n - 1])
}

/// Runs each selected cell in a child process, under a line that names the machine and the build.
pub fn each(cells: &[&str], build: &str, run: impl Fn(&str)) {
    if let Some(cell) = word("alone=") {
        return run(&cell);
    }
    let words: Vec<_> = std::env::args().skip(1).collect();
    let named = |cell: &&str| words.iter().any(|w| w == cell);
    let (threads, wide) = (std::thread::available_parallelism().unwrap(), cfg!(target_feature = "avx512f"));
    // On AArch64 the kernel gives no name.
    let model = field("/proc/cpuinfo", "model name").unwrap_or(std::env::consts::ARCH.to_owned());
    let huge = std::fs::read_to_string("/sys/kernel/mm/transparent_hugepage/enabled").unwrap_or_default();
    let huge = huge.split(['[', ']']).nth(1).unwrap_or("never");
    println!("{model}, processors {threads}, huge pages {huge}, built for AVX-512 {wide}, {build}");
    for cell in cells.iter().filter(|cell| named(cell) || !cells.iter().any(named)) {
        let mut child = std::process::Command::new(std::env::current_exe().unwrap());
        assert!(child.args(&words).arg(format!("alone={cell}")).status().unwrap().success())
    }
}

/// Makes a call `calls` times, with its number, prints what it cost, and gives the last value. Each value is
/// dropped before the next call.
pub fn report<T>(what: &str, calls: usize, mut call: impl FnMut(usize) -> T) -> T {
    // This sets the mark of the greatest memory back to what is resident.
    std::fs::write("/proc/self/clear_refs", "5").unwrap();
    let (before, mut last) = (memory("VmRSS"), None);
    let (mut peaks, mut processor, mut elapsed) = (Vec::new(), Vec::new(), Vec::new());
    for i in 0..calls {
        drop(last.take());
        let (cpu, start) = (used(), Instant::now());
        last = Some(call(i));
        elapsed.push(start.elapsed().as_secs_f64());
        processor.push(used() - cpu);
        peaks.push(memory("VmHWM"))
    }
    print!("{what}: {before:.0} MB before, peak {:.0} MB", peaks[0]);
    if calls > 1 {
        print!(" and {:.0} after {calls} calls", peaks[calls - 1])
    }
    print!("; busy {:.1}", processor.iter().sum::<f64>() / elapsed.iter().sum::<f64>());
    if word("times").is_some() {
        print!("; processor {}, elapsed {}", spread(processor), spread(elapsed))
    }
    println!();
    last.unwrap()
}

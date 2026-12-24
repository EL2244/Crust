//! The costs of a session, in the form that `tools/bench.py` reads.

use crate::Result;
use std::fs::{File, OpenOptions};
use std::io::Write;
use std::path::PathBuf;
use tf_net::meter::Cost;
use tf_threshold::PartyId;

/// Where costs are written, if anywhere.
pub struct Report(Option<File>);

impl Report {
    pub fn open(path: Option<PathBuf>) -> Result<Self> {
        Ok(Self(path.map(|path| OpenOptions::new().append(true).create(true).open(path)).transpose()?))
    }

    /// Appends one line of JSON. Times are in seconds and sizes in bytes.
    pub fn write(&self, party: PartyId, costs: impl Iterator<Item = Cost>) -> Result<()> {
        let Some(mut file) = self.0.as_ref() else { return Ok(()) };
        let entry = |Cost { stage, activity, wall, cpu, sent, received, rounds }| {
            format!(
                r#"{{"stage":"{stage}","activity":"{activity}","wall":{:.6},"cpu":{:.6},"sent":{sent},"received":{received},"rounds":{rounds}}}"#,
                wall.as_secs_f64(),
                cpu.as_secs_f64(),
            )
        };
        let costs = costs.map(entry).collect::<Vec<_>>().join(",");
        let memory = peak_memory().ok_or("cannot read the peak memory use")?;
        let line = format!(r#"{{"party":{party},"peak_memory":{memory},"costs":[{costs}]}}"#) + "\n";
        // One write, so that the lines of concurrent sessions do not mix.
        Ok(file.write_all(line.as_bytes())?)
    }
}

/// The largest resident set that this process has had.
fn peak_memory() -> Option<u64> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    let kibibytes: u64 = status.split_once("VmHWM:")?.1.split_whitespace().next()?.parse().ok()?;
    Some(1024 * kibibytes)
}

#[cfg(test)]
#[test]
fn concurrent_sessions_write_whole_lines() {
    let path = std::env::temp_dir().join(format!("tfaest-report-{}", std::process::id()));
    let report = Report::open(Some(path.clone())).unwrap();
    tf_net::memory::run(4, |_| (0..500).for_each(|_| report.write(0, std::iter::empty()).unwrap()));
    let text = std::fs::read_to_string(&path).unwrap();
    std::fs::remove_file(path).unwrap();
    assert!(text.lines().all(|line| line.matches("party").count() == 1));
}

#[cfg(test)]
#[test]
fn the_peak_memory_is_in_bytes() {
    assert!(peak_memory().is_some_and(|bytes| bytes > 1 << 20 && bytes.is_multiple_of(1024)));
}

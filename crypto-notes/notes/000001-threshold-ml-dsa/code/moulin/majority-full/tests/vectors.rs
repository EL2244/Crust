//! Whole runs on fixed tapes must give the bytes of vectors/runs.txt.
#[path = "support/plays.rs"]
mod plays;
mod support;

use std::sync::Arc;

use harness::Vectors;
use moulin_majority_full::signer::Party;

/// Writes one line for each value, and one digest for the messages and for the replies of each round.
struct Writer {
    file: Vectors,
    run: String,
    line: String,
    bytes: Vec<u8>,
}

impl Writer {
    fn add(&mut self, line: String, parts: &[&[u8]]) {
        if line != self.line {
            self.flush();
            self.line = line;
        }
        for part in parts {
            self.bytes.extend((part.len() as u64).to_le_bytes());
            self.bytes.extend(*part);
        }
    }

    fn flush(&mut self) {
        if !self.line.is_empty() {
            self.file.digest(&format!("{} {}", self.run, self.line), &self.bytes);
        }
        self.line.clear();
        self.bytes.clear();
    }
}

impl support::Tap for Writer {
    fn opened(&mut self, message: &[u8]) {
        self.add("opening".into(), &[message]);
    }
    fn sent(&mut self, round: usize, _: Party, message: &mut Vec<u8>) {
        self.add(format!("round {round} messages"), &[message]);
    }
    fn replied(&mut self, round: usize, _: Party, common: &mut Arc<Vec<u8>>, private: &mut Vec<u8>) {
        self.add(format!("round {round} replies"), &[common, private]);
    }
}

impl plays::Log for Writer {
    fn begin(&mut self, run: &str) {
        self.flush();
        self.run = run.into();
    }
    fn value(&mut self, name: &str, bytes: &[u8]) {
        self.flush();
        let line = format!("{} {name}", self.run);
        match name {
            "found" => self.file.text(&line, str::from_utf8(bytes).unwrap()),
            "public key" => self.file.bytes(&line, bytes),
            _ => self.file.digest(&line, bytes),
        }
    }
}

#[test]
fn vectors_of_whole_runs() {
    let head = "Whole runs on the tapes of tests/support/plays.rs. Public keys stand whole. Other \
                values stand as 32 bytes of SHAKE256, those of a round over each part with its length before it.";
    let file = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/runs.txt"), head);
    let mut writer = Writer { file, run: String::new(), line: String::new(), bytes: Vec::new() };
    plays::plain(&mut writer);
    plays::seven(&mut writer);
    plays::packed(&mut writer);
    writer.flush();
    writer.file.finish();
}

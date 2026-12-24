//! The drivers of the tests of the crate, by path.
#[path = "../../../../rime-earned/tests/common/counted.rs"]
pub mod counted;
#[path = "../../../../rime-earned/tests/common/files.rs"]
pub mod files;
#[path = "../../../../rime-earned/tests/common/groups.rs"]
pub mod groups;
#[path = "../../../../rime-earned/tests/common/pieces.rs"]
pub mod pieces;
#[path = "../../../../rime-earned/tests/common/runs.rs"]
pub mod runs;
#[path = "../../../../rime-earned/tests/common/world.rs"]
pub mod world;

use harness::Silence;
use rime_earned as krate;

pub fn silent(e: (usize, Silence<krate::Abort>)) -> String {
    format!("{:?}", e.1)
}
pub fn cores() -> usize {
    std::thread::available_parallelism().map_or(1, |n| n.get())
}
use harness::Meter;
use harness::seed::Seeds;
use krate::{File, Group, Kind, Row, Signer};

#[derive(Clone)]
pub enum Keys {
    Dealt(groups::Keys),
    Pieces(pieces::Keys),
    Runs(runs::Keys),
}
impl Keys {
    pub fn make(meter: &mut Meter, row: u8, seeds: Seeds, threads: u64) -> Result<Keys, String> {
        let row = Row::find(row).ok_or("no such row")?;
        match row.kind() {
            Kind::Pieces => pieces::Keys::make(meter, &row, seeds, threads).map(Keys::Pieces),
            _ => groups::Keys::make(meter, &row, seeds, threads).map(Keys::Dealt),
        }
    }
    pub fn group(&self) -> Box<Group> {
        match self {
            Keys::Dealt(k) => k.group(),
            Keys::Pieces(k) => k.group(),
            Keys::Runs(k) => k.group(),
        }
    }
    pub fn signer(&self, i: usize) -> Signer {
        match self {
            Keys::Dealt(k) => k.signer(i),
            Keys::Pieces(k) => k.signer(i),
            Keys::Runs(k) => k.signer(i),
        }
    }
    pub fn file(&self, threads: usize) -> Vec<u8> {
        let g = self.group();
        let rated = |b: &[u8]| File::install(&g, b).and_then(|f| f.rate(&g, &[1; 32]));
        files::make(g.public_key(), threads, |b| rated(b).is_ok_and(|r| r.passes()))
    }
}

//! The drivers of the tests of rime-earned, by path, under a copy of the head of their folder.
#![allow(dead_code, clippy::result_large_err)]
#[path = "../../../../rime-earned/tests/common/counted.rs"]
pub mod counted;
#[path = "files.rs"]
pub mod files;
#[path = "../../../../rime-earned/tests/common/fixed.rs"]
pub mod fixed;
#[path = "../../../../rime-earned/tests/common/groups.rs"]
pub mod groups;
#[path = "../../../../rime-earned/tests/common/pieces.rs"]
pub mod pieces;
#[path = "../../../../rime-earned/tests/common/runs.rs"]
pub mod runs;
#[path = "../../../../rime-earned/tests/common/steps.rs"]
pub mod steps;
#[path = "../../../../rime-earned/tests/common/world.rs"]
pub mod world;

use harness::seed::Seeds;
use harness::{Meter, Silence};
use rime_earned as krate;
use rime_earned::{Abort, File, Group, Kind, Row, Signer};

/// An abort as text, with the place of the party that fell silent left out.
pub fn silent(e: (usize, Silence<Abort>)) -> String {
    match e.1 {
        Silence::Aborted(a) => format!("{a:?}"),
        Silence::Dropped => "Dropped".to_string(),
    }
}
/// The small rows for tests.
pub const SMALL: &[u8] = &[201, 202, 203, 204, 205, 206];
/// The cores of this machine.
pub fn cores() -> usize {
    std::thread::available_parallelism().map_or(1, |n| n.get())
}

/// What key generation leaves, for each kind of key.
#[derive(Clone)]
pub enum Keys {
    Fixed(fixed::Keys),
    Dealt(groups::Keys),
    Pieces(pieces::Keys),
    Runs(runs::Keys),
}
impl Keys {
    /// Key generation on the row of a number, with each key check on the given number of threads.
    pub fn make(meter: &mut Meter, row: u8, seeds: Seeds, threads: u64) -> Result<Keys, String> {
        let row = Row::find(row).ok_or("no such row")?;
        match row.kind() {
            Kind::Fixed => Ok(Keys::Fixed(fixed::Keys::make(meter, &row, seeds, threads)?)),
            Kind::Pieces => Ok(Keys::Pieces(pieces::Keys::make(meter, &row, seeds, threads)?)),
            Kind::Groups => Ok(Keys::Dealt(groups::Keys::make(meter, &row, seeds, threads)?)),
        }
    }
    /// The same with no dealer on small groups.
    pub fn with_no_dealer(meter: &mut Meter, row: u8, seeds: Seeds, threads: u64) -> Result<Keys, String> {
        let found = Row::find(row).ok_or("no such row")?;
        if found.kind() == Kind::Groups {
            return Ok(Keys::Runs(runs::Keys::make(meter, &found, seeds, threads)?));
        }
        Keys::make(meter, row, seeds, threads)
    }
    /// The same on a new meter, which holds only the run that passed its check, with the number of runs.
    pub fn passing(
        new: impl Fn() -> Meter,
        row: u8,
        seeds: Seeds,
        threads: u64,
    ) -> Result<(Keys, Meter, u64), String> {
        let found = Row::find(row).ok_or("no such row")?;
        if found.kind() == Kind::Pieces {
            let mut parties = pieces::holders(&found, seeds)?;
            let run = |meter: &mut Meter, count| pieces::run_on(meter, &mut parties, seeds, count, threads);
            return pieces::passing(new, run).map(|x| (Keys::Pieces(x.0), x.1, x.2));
        }
        let mut meter = new();
        Keys::with_no_dealer(&mut meter, row, seeds, threads).map(|keys| (keys, meter, 1))
    }
    pub fn group(&self) -> Box<Group> {
        match self {
            Keys::Fixed(k) => k.group(),
            Keys::Dealt(k) => k.group(),
            Keys::Pieces(k) => k.group(),
            Keys::Runs(k) => k.group(),
        }
    }
    /// The key of party number i, from 0, as a new process takes it from the store.
    pub fn signer(&self, i: usize) -> Signer {
        match self {
            Keys::Fixed(k) => k.signer(i),
            Keys::Dealt(k) => k.signer(i),
            Keys::Pieces(k) => k.signer(i),
            Keys::Runs(k) => k.signer(i),
        }
    }
    /// The bytes that a party stores.
    pub fn stored(&self) -> usize {
        match self {
            Keys::Fixed(k) => k.stored(),
            Keys::Dealt(k) => k.stored(),
            Keys::Pieces(k) => k.stored(),
            Keys::Runs(k) => k.stored(),
        }
    }
    /// The stored file where it fits the key, and else a new one that passes Rate on the maker's own seed.
    pub fn file(&self, threads: usize) -> Vec<u8> {
        let g = self.group();
        if g.public_key()[..32] == [1; 32] {
            return files::stored();
        }
        let passes =
            |b: &[u8]| File::install(&g, b).and_then(|f| f.rate(&g, &[1; 32])).is_ok_and(|r| r.passes());
        files::make(g.public_key(), threads, passes)
    }
}

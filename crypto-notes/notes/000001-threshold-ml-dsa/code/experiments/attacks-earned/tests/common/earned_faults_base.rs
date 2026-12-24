//! The plays on rime-earned, at its rows for tests 201 (a fixed set of 3), 203 (3 of 5 on replicated pieces) and 205 (7 of
//! 10 on small groups).
#[path = "earned.rs"]
pub mod common;
#[path = "earned_faults_plays.rs"]
pub mod plays;
#[path = "earned_faults_table.rs"]
pub mod table;

use super::{judge, tools};
use common::Keys;
pub use common::steps::keys;
use rime_earned as krate;
pub use rime_earned::plays as inner;
use rime_earned::{Group, Parties, Process, Signer};
use table::{DATE, Stores, Table};
use tools::{Digest, Ints, PRIME, WORD};

impl Stores for Keys {
    fn group(&self) -> Box<Group> {
        Keys::group(self)
    }
    fn kid(&self) -> Digest {
        *Keys::group(self).gid()
    }
    fn signer(&self, i: usize) -> Signer {
        Keys::signer(self, i)
    }
    fn take_up(&self, i: usize, p: &mut Process, change: &dyn Fn(&mut Signer)) {
        let mut s = Keys::signer(self, i);
        change(&mut s);
        assert!(p.take_up(s, DATE));
    }
    fn share(&self, i: usize, set: Parties) -> Ints {
        let x = rime_earned::groups::probe::formed(&Keys::signer(self, i), set).expect("a share").1;
        x.iter().map(|p| p.map(i64::from)).collect()
    }
    fn numbers(&self) -> (i64, (u32, u32)) {
        match self {
            Keys::Fixed(_) => (0, (16, 24)),
            Keys::Pieces(_) => (WORD, (16, 22)),
            _ => (PRIME, (22, 32)),
        }
    }
}
pub fn fixed() -> Table<Keys> {
    Table::new(keys(201, 0), 0b111)
}
pub fn pieces() -> Table<Keys> {
    Table::new(keys(203, 0), 0b111)
}
pub fn groups(set: Parties) -> Table<Keys> {
    Table::new(keys(205, 0), set)
}
/// The image of party i, from 0, in the recovery data of row 201.
pub fn image_of(t: &Table<Keys>, i: usize) -> Vec<mldsa::Poly> {
    let Keys::Fixed(k) = &t.stores else { panic!("a fixed set") };
    let end = k.data.len() - 3 * (32 * 4 + 65 + 4627) - 736 * 6 * (i + 1);
    (0..6).map(|r| mldsa::encode::unpack(&k.data, end + 736 * r, 23)).collect()
}

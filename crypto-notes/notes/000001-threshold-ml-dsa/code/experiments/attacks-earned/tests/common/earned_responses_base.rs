//! The table of earned_responses_table.rs on rime-earned.
#![allow(dead_code)]
#[path = "earned_responses_leaks.rs"]
pub mod leaks;
#[path = "earned_responses_moves.rs"]
pub mod moves;
#[path = "earned_responses_table.rs"]
pub mod table;

use crate::common::{Keys, files, steps};
use rime_earned as krate;
use rime_earned::groups::probe;
use rime_earned::units::session::reseal;
use rime_earned::{Group, Host, Kind, Parties, Signer, plays};

/// A key, with other K, D and C and the row's ln M where a play changes the size of sessions.
#[derive(Clone)]
pub struct Key {
    pub keys: Keys,
    pub sized: Option<(usize, u64, u64, u64)>,
}
impl Key {
    /// Key number n of a row under the matrix of the stored file.
    pub fn new(row: u8, n: u64) -> Key {
        Key { keys: steps::keys(row, n), sized: None }
    }
    fn size(&self, g: &mut Group) {
        if let Some((k, price, ceiling, lm)) = self.sized {
            plays::resize(g, k, price, ceiling);
            plays::set_lm(g, lm);
        }
    }
    pub fn group(&self) -> Box<Group> {
        let mut g = self.keys.group();
        self.size(&mut g);
        g
    }
    /// The name under which the application approves.
    pub fn name(&self) -> [u8; 64] {
        *self.keys.group().gid()
    }
    pub fn file(&self) -> Vec<u8> {
        files::stored()
    }
    /// The modulus of responses, or 0 for responses in the clear.
    pub fn modulus(&self) -> i64 {
        match self.keys.group().row().kind() {
            Kind::Fixed => 0,
            Kind::Pieces => 1 << 20,
            Kind::Groups => table::PRIME,
        }
    }
    /// The load of the store of party i, from 0.
    pub fn signer(&self, i: usize) -> Signer {
        let mut s = self.keys.signer(i);
        if self.sized.is_some() {
            self.size(plays::group_of(&mut s));
            reseal(&mut s);
        }
        s
    }
    pub fn take_up(&self, host: &mut Host, i: usize, date: u64) -> bool {
        host.take_up(self.signer(i), date)
    }
    /// A cheater takes M = 1 and the price 1 for itself.
    pub fn cheater(&self, i: usize) -> Signer {
        self.eager(self.signer(i))
    }
    /// A signer that a coordinator makes with no secret of this key: the secrets of another key under the public group.
    pub fn stand_in(&self, other: &Key, i: usize) -> Signer {
        let mut s = other.signer(i);
        *plays::group_of(&mut s) = *self.group();
        self.eager(s)
    }
    fn eager(&self, mut s: Signer) -> Signer {
        let row = s.group().row().clone();
        plays::resize(plays::group_of(&mut s), row.attempts(), 1, row.ceiling());
        reseal(&mut s);
        s
    }
}
/// The rest and the answering share of a loaded key for a set.
pub fn formed(s: &Signer, set: Parties) -> (Vec<[i64; 256]>, Vec<[i32; 256]>) {
    probe::formed(s, set).expect("a share")
}

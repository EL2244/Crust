#![allow(dead_code)]
use standalone::{oracle::*, relation::Statement, setup::*, wallet::*};
use tiny_keccak::{Hasher, Shake};
pub fn setup(n: usize) -> Setup { Setup::new(SHAPES[n], *b"spend1", [7; 32]) }
pub fn signed(st: &Setup, key: u8, m: u8, random: u8) -> (Statement, Vec<u64>) { Device::new(st, &[key; 32]).witness(st, &[m; 32], &[random; 32]) }
pub fn coins(n: u64) -> Coins { let mut h = Shake::v256(); h.update(&n.to_le_bytes()); Coins::xof(h) }

//! The same watch on hashed projections and the largest constants, with a block that opens on a word.
#![cfg(target_os = "linux")]
extern crate glaze_lasting_levers as glaze_lasting;
#[allow(dead_code)]
mod common;
#[path = "cases/freed.rs"]
mod freed;
#[path = "../../lasting/tests/cases/public.rs"]
mod public;
#[allow(dead_code)]
#[path = "../../lasting/tests/cases/public_pool.rs"]
mod runs;
#[path = "cases/shown.rs"]
mod shown;

use freed::{AT_Z, COMMIT, COUNTERS, Z, cases, replies, request};
use glaze_lasting::class::Class;
use shown::{KINDS, SHARED, SMALL, WIDTHS, answers, formed, hosts, later, listed};

const CLASS: Class = Class::HashedC;
const BLOCKS: usize = 3;

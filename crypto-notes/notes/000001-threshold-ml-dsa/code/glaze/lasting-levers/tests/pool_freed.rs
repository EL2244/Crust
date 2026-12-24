//! Each block of the heap that a signer frees in a pool and a call is zero or holds public bytes, but for the cases that
//! the watch names and for hash values. It reads the map of addresses that Linux gives.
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

const CLASS: Class = Class::A;
const BLOCKS: usize = 2;

//! The sample host syncs each file and its folder in order, and stops after a failed sync. It reads names of open files
//! that Linux gives.
#![cfg(target_os = "linux")]
extern crate glaze_lasting_levers as own;
#[allow(dead_code)]
mod common;
#[path = "../../lasting/tests/cases/synced.rs"]
mod synced;
#[path = "../../lasting/tests/support/syncs.rs"]
mod syncs;

use common::host::{Disk, Host, Refused};
use glaze_joined::keys::{Group, Key};
use std::sync::Arc;

/// The round of the early test, and the bytes of the file of counts.
const EARLY: usize = 4;
const COUNTS: usize = 56;

fn keys() -> (Arc<Group>, Vec<Key>) {
    common::play::keys(5, 1, true)
}

fn load(disk: Disk, group: Arc<Group>, key: Key) -> Result<Host, Refused> {
    Host::load(disk, group, key)
}

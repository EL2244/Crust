//! The sample host syncs each file and its folder in order, and stops after a failed sync. It reads names of open files
//! that Linux gives.
#![cfg(target_os = "linux")]
extern crate glaze_lasting as own;
#[allow(dead_code)]
mod common;
#[path = "cases/synced.rs"]
mod synced;
#[path = "support/syncs.rs"]
mod syncs;

use common::host::{Disk, Host, Refused};
use glaze_joined::keys::{Group, Key};
use std::sync::Arc;

/// The round of the early test, and the bytes of the file of counts.
const EARLY: usize = 5;
const COUNTS: usize = 48;

fn keys() -> (Arc<Group>, Vec<Key>) {
    common::play::keys(glaze_joined::form::Form::TOSSED, 5, 1, true)
}

fn load(disk: Disk, group: Arc<Group>, key: Key) -> Result<Host, Refused> {
    Host::load(disk, group, key)
}

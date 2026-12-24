//! Signing as a service: a long-running process for each party, and a coordinator that keeps a stock of
//! presignatures and serves clients. `docs/service.md` describes it.

pub mod coordinator;
pub mod party;
mod remote;
mod stock;
pub mod wire;

use std::sync::{Mutex, MutexGuard};

fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().expect("no holder of a lock panics")
}

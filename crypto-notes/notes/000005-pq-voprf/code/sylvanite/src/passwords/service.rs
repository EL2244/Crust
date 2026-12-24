//! The remote service, which sees no passwords, and names only by trying them at the web server.

use super::keys::apart;
use super::quota::{Answers, Quota, Turns};
use super::{Error, Result, Route, SecretKey, message, run};
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
use std::sync::{Arc, RwLock};
use sylvanite_pw::{harden as pw, host::Named};

type Keys = Arc<Vec<Named<SecretKey>>>;
const FAULT: Error = Error::Oprf(crate::Error::Fault);

/// The service as one tenant sees it. The transport authenticates the tenant. Tenants may share keys, as clones; the claims cover one tenant.
pub struct Service {
    tenant: Vec<u8>,
    keys: RwLock<Keys>,
    quota: Quota,
    moves: Quota,
    turns: Turns,
    answered: Answers,
    stopped: AtomicBool,
}

fn named(keys: Vec<SecretKey>) -> Result<Keys> {
    apart(keys.iter().map(SecretKey::key_ref))?;
    Ok(Arc::new(keys.into_iter().map(SecretKey::named).collect()))
}

impl Service {
    /// `moves` is a reserve for `Route::Move`.
    pub fn new(tenant: &[u8], keys: Vec<SecretKey>, quota: Quota, moves: Quota) -> Result<Self> {
        let keys = RwLock::new(named(keys)?);
        Ok(Service { tenant: tenant.to_vec(), keys, quota, moves, turns: Turns::default(), answered: Answers::new(1 << 14), stopped: false.into() })
    }

    /// The live keys from now on. Records under a key that leaves are lost, so web servers drop it first.
    pub fn set_keys(&self, keys: Vec<SecretKey>) -> Result<()> {
        let new = named(keys)?;
        if self.faulted() {
            return Err(FAULT);
        }
        *self.keys.write().expect("lock") = new;
        Ok(())
    }

    fn keys(&self) -> Keys {
        self.keys.read().expect("lock").clone()
    }

    /// Whether a key has met a fault. Nothing is answered from then on: record it, and replace keys and machine.
    pub fn faulted(&self) -> bool {
        self.stopped.load(SeqCst) || self.keys().iter().any(|k| k.key.key.faulted())
    }

    /// Check this before reading a body.
    pub fn max_message(&self) -> usize {
        2 * self.keys().iter().map(|k| k.key.shape.max_request).max().unwrap_or(0) + 6000
    }

    /// Calls under one handle run in turn; at most three wait, and further ones give `Limited`.
    /// A move, which only a right password causes, falls back on the reserve, so that a drained handle can still move.
    /// A move that fails after the answer spends the reserve, and so does whoever has the tenant's credential.
    pub fn answer(&self, route: Route, msg: &[u8]) -> Result<Vec<u8>> {
        message(msg)?;
        let _turn = self.turns.wait(msg.get(..32).unwrap_or(msg))?;
        match self.under(&self.quota, msg) {
            Err(Error::Limited(s)) if route == Route::Move => self.under(&self.moves, msg).map_err(|e| match e {
                Error::Limited(t) => Error::Limited(s.min(t)),
                e => e,
            }),
            answer => answer,
        }
    }

    fn under(&self, q: &Quota, msg: &[u8]) -> Result<Vec<u8>> {
        if self.faulted() {
            return Err(FAULT);
        }
        let (keys, row) = (self.keys(), q.row());
        let answer = run(None, &[], |h| {
            let (out, fresh, row) = pw::serve(h, &keys, &self.answered, q.rates, &self.tenant, msg, row.now_ms, row)?;
            self.answered.settle(row.flush(), out, fresh)
        });
        self.stopped.fetch_or(answer == Err(FAULT), SeqCst);
        if self.faulted() { Err(FAULT) } else { answer }
    }
}

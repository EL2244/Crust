//! Runs the client object of `desk.rs` and draws its random bytes.

use super::logic::accept::Config;
use super::logic::bytes::ct_eq;
use super::logic::desk::{self, Desk, Io};
use super::logic::machine::Event;
use super::logic::{error::TokenError, kind::Kind};
use super::{Error, WINDOW, draw};
use crate::scheme::{Dispatch, Entropy, Key, State};
use crate::guarded;
use zeroize::Zeroize;

/// The default limit on failed sessions.
pub fn failures(cells: usize) -> usize {
    8.max(2 * cells)
}

/// The default settings, with no cells.
pub fn defaults(kind: Kind, issuer: &str, base: &str) -> Config {
    Config {
        kind,
        issuer: issuer.into(),
        base: base.into(),
        request_url: Vec::new(),
        key_base: Vec::new(),
        origins: None,
        cells: Vec::new(),
        batch: 1,
        window: WINDOW,
        period: 86400,
        failures: 8,
        sealed: false,
    }
}

/// The object. Natively it holds a key and stays in one place.
#[cfg(not(target_arch = "wasm32"))]
pub struct Steps(Box<Desk<Key, State>>);
/// The host of the wasm module erases the stack after each call.
#[cfg(target_arch = "wasm32")]
pub struct Steps(Desk<Key, State>);

impl Steps {
    /// As `desk::open`. A MAC key of zeros has been erased or never set.
    pub fn open(config: Config, secret: &[u8; 32], op: u8, site: &[u8]) -> Result<Self, Error> {
        if config.sealed && guarded(|| ct_eq(secret, &[0; 32])) {
            return Err(Error::Malformed);
        }
        #[cfg(not(target_arch = "wasm32"))]
        return Ok(Steps(guarded(|| desk::open::<Dispatch>(config, *secret, op, site.into()).map(Box::new))?));
        #[cfg(target_arch = "wasm32")]
        Ok(Steps(desk::open::<Dispatch>(config, *secret, op, site.into())?))
    }

    /// A new object with the same settings, for the next operation. Settings that opened once open again, so only an
    /// unknown `op` fails, and it leaves the object without settings.
    pub fn renew(&mut self, op: u8, site: &[u8]) -> Result<(), Error> {
        let empty = defaults(self.config().kind, "", "");
        let config = core::mem::replace(&mut self.0.client.config, empty);
        *self = Steps::open(config, &self.0.client.engine.secret, op, site)?;
        Ok(())
    }

    pub fn config(&self) -> &Config {
        &self.0.client.config
    }

    /// The last second of the step under way, or for sending the token.
    pub fn last(&self) -> u64 {
        self.0.clerk.last
    }

    pub fn answers(&self, status: u64, redirected: bool, scheme: &[u8], name: &[u8], host: &[u8]) -> bool {
        desk::answers(&self.0, status, redirected, scheme, name, host)
    }

    /// As `desk::start`. No call returns Coins.
    pub fn start(&mut self, field: &[u8], now: u64, rng: &mut dyn Entropy) -> Io {
        let io = desk::start::<Dispatch>(&mut self.0, field, now);
        self.run(hold(io), now, rng)
    }

    /// Goes on with what came of the last step, and the clock when it took effect. Every failure of the OPRF shows as Verify.
    pub fn step(&mut self, event: Event, now: u64, rng: &mut dyn Entropy) -> Io {
        let io = guarded(|| hold(desk::resume::<Dispatch>(&mut self.0, event, now)));
        self.run(io, now, rng)
    }

    #[cfg(target_arch = "wasm32")]
    fn run(&mut self, mut io: Io, now: u64, rng: &mut dyn Entropy) -> Io {
        while let Io::Coins(n) = io {
            io = guarded(|| desk::inner::<Dispatch>(&mut self.0, draw(rng, n), now));
        }
        match io {
            Io::Fail(TokenError::Oprf(_)) => Io::Fail(Error::Oprf(crate::Error::Verify).into()),
            other => other,
        }
    }

    /// The unused bytes of a step hold what was on the erased stack, so it leaves its box field by field.
    #[cfg(not(target_arch = "wasm32"))]
    fn run(&mut self, mut io: Box<Io>, now: u64, rng: &mut dyn Entropy) -> Io {
        use core::mem::take;
        while let Io::Coins(n) = *io {
            io = guarded(|| hold(desk::inner::<Dispatch>(&mut self.0, draw(rng, n), now)));
        }
        match &mut *io {
            Io::Read(name, last) => Io::Read(take(name), *last),
            Io::Swap(name, last, old, new) => Io::Swap(take(name), *last, take(old), take(new)),
            Io::Put(name, last, new) => Io::Put(take(name), *last, take(new)),
            Io::File => Io::File,
            Io::Get(url, n, last) => Io::Get(take(url), *n, *last),
            Io::Post(url, form, body, n, last) => Io::Post(take(url), *form, take(body), *n, *last),
            Io::Header(h) => Io::Header(take(h)),
            Io::Count(n) => Io::Count(*n),
            Io::Fail(TokenError::Oprf(_)) => Io::Fail(Error::Oprf(crate::Error::Verify).into()),
            Io::Fail(e) => Io::Fail(Error::from(*e).into()),
            Io::Coins(_) => unreachable!(),
        }
    }
}

#[cfg(target_arch = "wasm32")]
use core::convert::identity as hold;
#[cfg(not(target_arch = "wasm32"))]
fn hold(io: Io) -> Box<Io> {
    Box::new(io)
}

impl Drop for Steps {
    fn drop(&mut self) {
        self.0.client.engine.secret.zeroize();
    }
}

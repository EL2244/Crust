//! The client's configuration, and the challenges and addresses that it accepts.

use crate::auth::Offer;
use crate::bytes::{eq, join, listed, starts_with};
use crate::directory::Entry;
use crate::error::Error;
use crate::kind::{kind, Kind};
use crate::message::{allows_origin, bare, challenge_digest, Challenge};
use crate::record::MAX_OPEN;
use alloc::vec::Vec;

/// Tokens for one value of origin_info (a list of names, or "" for any origin) and of the extensions.
pub struct Cell {
    pub info: Vec<u8>,
    /// Empty for types that take none.
    pub extensions: Vec<u8>,
}

/// A batch for each fits on a shelf.
pub const MAX_CELLS: usize = 16;

pub struct Config {
    pub kind: Kind,
    /// The issuer's name as it appears in challenges.
    pub issuer: Vec<u8>,
    /// The issuer's origin: scheme, host and port, with no path.
    pub base: Vec<u8>,
    /// Where token requests go; if empty, to the directory's URI, which must be under `base`.
    pub request_url: Vec<u8>,
    /// Where public keys are fetched; if empty, under `base`.
    pub key_base: Vec<u8>,
    /// The origins whose challenges are answered; None for any.
    pub origins: Option<Vec<Vec<u8>>>,
    /// What is requested and shown. Challenges add nothing to this.
    pub cells: Vec<Cell>,
    /// Requests per issuance, for types with one token per request.
    pub batch: usize,
    /// In seconds: the minimum window of SPEC.md 11, and the period in which each cell is refilled once.
    pub window: u64,
    pub period: u64,
    /// Failed sessions allowed in a day.
    pub failures: usize,
    /// Whether writers of the store can neither read nor replace the MAC key, so that a stored key need not be validated again.
    pub sealed: bool,
}

/// The longest name or URL.
pub const MAX_TEXT: usize = 65535;

fn cell_ok(k: &Kind, x: &Cell) -> bool {
    x.info.len() <= MAX_TEXT && if k.tagged { crate::message::is_extensions(&x.extensions) } else { x.extensions.len() == 0 }
}

fn same_cell(a: &Cell, b: &Cell) -> bool {
    eq(&a.info, &b.info) && eq(&a.extensions, &b.extensions)
}

fn among(list: &[Cell], x: &Cell) -> bool {
    let mut found = false;
    let mut i = 0;
    while !found && i < list.len() {
        found = same_cell(&list[i], x);
        i += 1;
    }
    found
}

fn new_cell(k: &Kind, list: &[Cell], i: usize) -> bool {
    cell_ok(k, &list[i]) && !among(&list[..i], &list[i])
}

fn all_cells(k: &Kind, list: &[Cell]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while ok && i < list.len() {
        ok = new_cell(k, list, i);
        i += 1;
    }
    ok
}

fn known(k: &Kind) -> bool {
    match kind(k.value) {
        Some(x) => {
            x.outputs == k.outputs
                && x.tagged == k.tagged
                && x.key_len == k.key_len
                && x.max_public_key == k.max_public_key
                && x.min_request == k.min_request
                && x.max_request == k.max_request
                && x.response == k.response
        }
        None => false,
    }
}

/// What `machine` needs of the configuration.
pub fn config_ok(c: &Config) -> bool {
    known(&c.kind)
        && 0 < c.period
        && c.issuer.len() <= MAX_TEXT
        && 0 < c.base.len()
        && c.base.len() <= MAX_TEXT
        && c.request_url.len() <= MAX_TEXT
        && c.key_base.len() <= MAX_TEXT
        && 1 <= c.batch
        && c.batch <= crate::kind::MAX_BATCH
        && c.failures <= MAX_OPEN
        && c.cells.len() <= MAX_CELLS
        && all_cells(&c.kind, &c.cells)
}

/// Whether tokens may be shown to this address: TLS, or loopback.
pub fn secure(scheme: &[u8], host: &[u8]) -> bool {
    eq(scheme, b"https") || eq(host, b"127.0.0.1") || eq(host, b"[::1]") || eq(host, b"localhost")
}

fn serves(c: &Config, x: &Cell, o: &Offer) -> bool {
    eq(&x.info, &o.challenge.origin_info) && (!c.kind.tagged || o.extensions.len() == 0 || eq(&x.extensions, &o.extensions))
}

/// The first cell that serves the offer, or the number of cells.
fn cell_for(c: &Config, o: &Offer) -> usize {
    let mut i = 0;
    while i < c.cells.len() && !serves(c, &c.cells[i], o) {
        i += 1;
    }
    i
}

/// The cell that answers the offer. The token-key is ignored: testing it would show the client's list.
pub fn fits(c: &Config, o: &Offer, origin: &[u8]) -> Result<usize, Error> {
    let x = &o.challenge;
    if x.kind != c.kind.value {
        Err(Error::Unsupported)
    } else if !eq(&x.issuer, &c.issuer) || x.context.len() > 0 || !allows_origin(&x.origin_info, origin) {
        Err(Error::Challenge)
    } else {
        let i = cell_for(c, o);
        if i < c.cells.len() { Ok(i) } else { Err(Error::Challenge) }
    }
}

/// The digest of the challenge that the cell's tokens answer.
pub fn digest(c: &Config, x: &Cell) -> [u8; 32] {
    challenge_digest(&Challenge { kind: c.kind.value, issuer: c.issuer.clone(), context: Vec::new(), origin_info: x.info.clone() })
}

/// The later error, unless it is Unsupported.
fn worse(old: Error, new: Error) -> Error {
    match new {
        Error::Unsupported => old,
        _ => new,
    }
}

fn first(c: &Config, offers: &[Offer], origin: &[u8]) -> Result<usize, Error> {
    let mut worst = Error::Unsupported;
    let mut found = None;
    let mut i = 0;
    while i < offers.len() {
        match fits(c, &offers[i], origin) {
            Ok(e) => {
                found = Some(e);
                i = offers.len();
            }
            Err(e) => {
                worst = worse(worst, e);
                i += 1;
            }
        }
    }
    match found {
        Some(x) => Ok(x),
        None => Err(worst),
    }
}

/// The cell for the first acceptable challenge.
pub fn choose(c: &Config, offers: &[Offer], origin: &[u8]) -> Result<usize, Error> {
    let allowed = match &c.origins {
        Some(list) => listed(list, origin),
        None => true,
    };
    if allowed && bare(origin).len() > 0 { first(c, offers, origin) } else { Err(Error::Challenge) }
}

fn plain(uri: &[u8]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while ok && i < uri.len() {
        ok = uri[i] != 58;
        i += 1;
    }
    ok
}

/// Where requests go: the configured URL, or `base`, a slash and more. A URI with no colon and no leading slash
/// is relative to the directory.
pub fn request_url(c: &Config, uri: &[u8]) -> Result<Vec<u8>, Error> {
    if c.request_url.len() > 0 {
        Ok(c.request_url.clone())
    } else if uri.len() > MAX_TEXT {
        Err(Error::Directory)
    } else if starts_with(uri, &join(&c.base, b"/")) {
        Ok(uri.to_vec())
    } else if starts_with(uri, b"//") {
        Err(Error::Directory)
    } else if starts_with(uri, b"/") {
        Ok(join(&c.base, uri))
    } else if plain(uri) {
        Ok(join(&join(&c.base, b"/.well-known/"), uri))
    } else {
        Err(Error::Directory)
    }
}

pub fn key_url(c: &Config, e: &Entry) -> Vec<u8> {
    let base = if c.key_base.len() > 0 { &c.key_base } else { &c.base };
    join(base, &crate::directory::key_path(e))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cells_are_compared_whole() {
        let cell = |x: &[u8]| Cell { info: Vec::new(), extensions: x.to_vec() };
        assert!(same_cell(&cell(b"a"), &cell(b"a")) && !same_cell(&cell(b"ab"), &cell(b"a")) && !same_cell(&cell(b"a"), &cell(b"ab")));
    }
}

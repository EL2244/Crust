//! The list of keys that is distributed with clients. The rules are in code/tokens/src/mirror.rs.

use super::client::secure;
use super::logic::bytes::get64;
use super::logic::directory::{self, Entry, MAX_AGE, current, shipped};
use super::logic::{accept, json, lists, mirror, record, sha256::sha256};
use super::{Error, TokenType, WINDOW, defaults, text};

/// What the publisher remembers.
pub enum History<'a> {
    /// The state of the last call. Keep one for each issuer, with one writer; never restore, reuse or lose it.
    State(&'a [u8]),
    /// The same, after a key was announced too late: all rules but the notice, and no list for eight days. Outside the claims.
    /// If the issuer has dropped a key before its end, only New is left.
    Again(&'a [u8]),
    /// Nothing, and no client uses this issuer yet.
    Launch,
    /// Nothing: no list for eight days. In place of a lost state it voids the claims for clients that hold keys.
    New,
}

pub struct Published {
    /// Store it durably before distributing the list.
    pub state: Vec<u8>,
    pub list: Option<Vec<u8>>,
}

/// Checks the issuer's directory against all earlier versions and dates it. Clients with lists from one history and true
/// clocks select the same key, if any, except around the start or end of a key. They use a list for seven days. It is not
/// signed: it must reach them as the application does. A party that the issuer does not control should call this, with a true
/// clock: a reading ahead stops it until then. A new key of a known type must be seen eight days before its start, or each
/// directory that lists it is refused, except by `Again`: give weeks, and call this daily.
/// A listed key stays until its end; its successor should start two days or more before that. Dropping the result is a dry run.
pub fn publish(history: History, base: &str, directory: &[u8], now: u64) -> Result<Published, Error> {
    let d = json::read_directory(directory)?;
    if !secure(base, true) {
        return Err(Error::Malformed);
    }
    accept::request_url(&defaults(TokenType::new(0x5303)?.kind, "", base), &d.uri)?;
    let wait = now.saturating_add(WINDOW + MAX_AGE);
    let (from, next) = match history {
        History::State(s) | History::Again(s) => {
            let (from, old) = s.split_last_chunk().filter(|(s, check)| sha256(s) == **check).and_then(|x| get64(x.0)).ok_or(Error::Store)?;
            let mut old = record::read_mirror(old).ok_or(Error::Store)?;
            let again = matches!(history, History::Again(_));
            if again {
                // New entries count as announced.
                old.served.keys.extend(d.keys.iter().filter(|e| !directory::contains(&old.seen, e)).cloned());
            }
            (if again { wait } else { from }, mirror::next(&old, d, now, WINDOW)?)
        }
        History::Launch => (now, mirror::first(d, now, WINDOW)?),
        History::New => (wait, mirror::first(d, now, WINDOW)?),
    };
    let list = lists::dated(now, &json::write_directory(&next.served));
    if list.len() > json::MAX_LEN {
        return Err(Error::Directory);
    }
    let state = [&from.to_be_bytes()[..], &record::write_mirror(&next)].concat();
    Ok(Published { state: [&state[..], &sha256(&state)].concat(), list: (from <= now).then_some(list) })
}

/// The key of this type for new requests, for `OnDemand`. `Directory` if the list is over seven days old or a day ahead.
pub fn current_key(list: &[u8], t: TokenType, now: u64) -> Result<Vec<u8>, Error> {
    let (_, text) = get64(list).filter(|x| now <= x.0.saturating_add(WINDOW) && x.0 <= now.saturating_add(MAX_AGE)).ok_or(Error::Directory)?;
    Ok(current(&shipped(json::read_directory(text)?, WINDOW)?, t.kind.value, now).ok_or(Error::NoKey)?.key)
}

/// Where the issuer serves the public key.
pub fn key_path(key_ref: &[u8]) -> String {
    text(directory::key_path(&Entry { kind: 0, key: key_ref.into(), not_before: 0, not_after: 0 }))
}

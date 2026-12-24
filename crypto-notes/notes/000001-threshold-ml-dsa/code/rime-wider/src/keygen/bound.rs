//! Key generation for a key with bound sessions. The steps are those of the plain form, and the description and the
//! record name the option in their row.
use super::NAME;
use super::Relay;
use super::Setup;
use super::checked;
use crate::Abort;
use crate::Key;
use crate::Party;
use crate::group;
use crate::labels;
use crate::named::Heard;
use crate::named::bound::Group;
use crate::named::bound::Signer;
use crate::named::bound::marked;
use crate::named::bound::named;
use crate::named::bound::unmarked;
use crate::params::Row;

/// Writes the name and the digest of a row at the head of a description or a record.
fn relabel(bytes: &mut [u8], row: &Row) {
    bytes[..5].copy_from_slice(&row.name());
    bytes[5..NAME].copy_from_slice(&row.digest());
}

/// What a description of this option fixes: the row and keys of its plain form, under its own digest, with no list.
fn keys(description: &[u8]) -> Result<Setup, Abort> {
    let row = named(description)?;
    if description.len() < NAME {
        return Err(Abort::Malformed);
    }
    if description[5..NAME] != row.digest()[..] {
        return Err(Abort::Refused);
    }
    let mut plain = description.to_vec();
    relabel(&mut plain, &unmarked(&row));
    let mut s = Setup::keys(&plain)?;
    s.did = labels::description(description);
    Ok(s)
}

/// A description of a group whose key takes bound sessions.
pub fn describe(row: &Row, enrolments: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
    let mut out = super::describe(row, enrolments)?;
    relabel(&mut out, &marked(row)?);
    Ok(out)
}

/// The relay for such a description.
pub fn relay(description: &[u8]) -> Result<Relay, Abort> {
    let s = keys(description)?.listed();
    let row = marked(&s.row)?;
    Ok(Relay::on(s, row))
}

/// A party's run.
pub struct KeyGen(super::KeyGen);

/// What a run gives after a reply, as rime_wider::Next.
pub enum Next {
    /// The run goes on, and the bytes are this party's next entry.
    Send(Box<KeyGen>, Vec<u8>),
    /// The key stands: the party, the record and the certificate.
    Done(Box<Signer>, Vec<u8>, Vec<u8>),
}

impl KeyGen {
    /// Starts a run of party i on a description that it trusts and 32 fresh bytes.
    pub fn start(
        seed: &[u8; 64],
        i: Party,
        description: &[u8],
        fresh: &Key,
    ) -> Result<(KeyGen, Vec<u8>), Abort> {
        ct::wiped!(crate::DEEP, {
            let (run, out) = super::KeyGen::begin(keys(description)?.listed(), seed, i, fresh)?;
            Ok((KeyGen(run), out))
        })
    }

    /// The last entry with another body, as a corrupt party signs it in tests.
    #[cfg(test)]
    pub(crate) fn resign(&mut self, body: Vec<u8>) -> Vec<u8> {
        self.0.resign(body)
    }

    /// Takes the coordinator's reply to the last entry, as rime_wider::KeyGen::on_reply does.
    pub fn on_reply(self, request: &[u8]) -> Result<Heard<Box<KeyGen>, Next>, Abort> {
        ct::wiped!(crate::DEEP, {
            if let Err(why) = self.0.fits(request) {
                return Ok(Heard::Back(Box::new(self), why));
            }
            if self.0.round == 7 {
                return Ok(Heard::Done(certify(self.0, request)?));
            }
            match self.0.reply(request)? {
                super::Next::Send(run, out) => Ok(Heard::Done(Next::Send(Box::new(KeyGen(*run)), out))),
                super::Next::Done(p, record, certificate) => {
                    Ok(Heard::Done(Next::Done(Box::new(Signer(*p)), record, certificate)))
                }
            }
        })
    }
}

/// The entry of round 8, on a record that names the option.
fn certify(mut k: super::KeyGen, request: &[u8]) -> Result<Next, Abort> {
    let bodies = k.split(request, 7)?;
    k.view = labels::view(&k.view, 7, request);
    let body = k.load(&bodies)?;
    let row = marked(&k.s.row)?;
    relabel(&mut k.record, &row);
    let g = group::Group::read_row(&k.record, row)?;
    k.kid = labels::key_identifier(&k.s.did, &k.first, &k.rho, &g.gid);
    match &mut k.signer {
        Some(p) => p.g = g,
        None => return Err(Abort::Refused),
    }
    k.round = 8;
    let out = k.entry(8, body)?;
    Ok(Next::Send(Box::new(KeyGen(k)), out))
}

/// The check of a relying party that holds the description, as rime_wider::check_record.
pub fn check_record(description: &[u8], record: &[u8], certificate: &[u8]) -> Result<Group, Abort> {
    let s = keys(description)?;
    Ok(Group(checked(&s, marked(&s.row)?, record, certificate)?))
}

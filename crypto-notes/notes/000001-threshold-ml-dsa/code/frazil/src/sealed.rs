//! The sealed form, which bears copied processes and repeated or known draws inside a budget (section 11).
use crate::Abort;
use crate::items::Made;
use crate::items::Nonce;
use crate::key::Share;
use crate::profile::PROFILE_BYTES;
use crate::profile::Profile;
use crate::profile::Seeds;
use crate::rule;
use crate::stock::Stock;
use crate::view;
use crate::view::Name;
use mldsa::Stream;
use seed_engine::Set;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::hash::Key;
use seed_engine::k::K;
use seed_engine::keys::Keys;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// Bytes of a body before the signers.
const ORDER: usize = 8;

/// Who guards the batches of a key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Guards {
    /// Nobody, in the plain form.
    None,
    /// All holders. Any T of them sign.
    All,
    /// The signers that a batch names, who alone use its items. A stored profile names none.
    Signers(Set),
}

impl Profile {
    /// The same row under these guards.
    pub fn with_guards(&self, guards: Guards) -> Profile {
        Profile { guards, ..*self }
    }

    /// Whether the key is sealed.
    pub fn sealed(&self) -> bool {
        self.guards != Guards::None
    }

    /// Whether these are T holders.
    fn quorum(&self, signers: Set) -> bool {
        signers & !self.all() == 0 && signers.count_ones() as usize == self.t
    }

    /// The signers that it names, or none.
    pub(crate) fn named(&self) -> Set {
        if let Guards::Signers(signers) = self.guards { signers } else { 0 }
    }
}

/// Whether a sealed profile is a row on all seeds, with no parts and no lever. Named signers need spare holders.
pub(crate) fn valid(p: &Profile) -> bool {
    #[cfg(feature = "levers")]
    if p.levers != 0 {
        return false;
    }
    if !p.with_guards(Guards::None).valid() {
        return false;
    }
    let named = match p.guards {
        Guards::Signers(signers) => p.t < p.n && (signers == 0 || p.quorum(signers)),
        _ => true,
    };
    named && p.seeds == Seeds::All && !p.spreads()
}

/// The first byte holds 32 more, or 96 more if batches name their signers.
pub(crate) fn encode(p: &Profile) -> [u8; PROFILE_BYTES] {
    let mut out = p.with_guards(Guards::None).encode();
    out[0] += if p.guards == Guards::All { 32 } else { 96 };
    out
}

/// From five bytes whose first is 32 or more.
pub(crate) fn decode(b: &[u8]) -> Option<Profile> {
    let guards = if b[0] < 64 { Guards::All } else { Guards::Signers(0) };
    let p = Profile::decode(&[b[0] & 31, b[1], b[2], b[3], b[4]])?.with_guards(guards);
    if p.valid() && p.encode() == b { Some(p) } else { None }
}

/// The profile for the batch of a body, and the bytes of its order.
pub(crate) fn asked<'a>(p: &Profile, body: &'a [u8]) -> Result<(Profile, &'a [u8]), Abort> {
    let Guards::Signers(_) = p.guards else { return Ok((*p, body)) };
    if body.len() != ORDER + 4 {
        return Err(Abort::Malformed);
    }
    let signers = u32::from_le_bytes([body[ORDER], body[ORDER + 1], body[ORDER + 2], body[ORDER + 3]]);
    if p.quorum(signers) {
        Ok((p.with_guards(Guards::Signers(signers)), &body[..ORDER]))
    } else {
        Err(Abort::Order)
    }
}

/// The body of a request, from the bytes of its order. Order if it must name signers and has none.
pub(crate) fn body(p: &Profile, mut order: Vec<u8>) -> Result<Vec<u8>, Abort> {
    let Guards::Signers(signers) = p.guards else { return Ok(order) };
    order.extend_from_slice(&signers.to_le_bytes());
    if signers != 0 { Ok(order) } else { Err(Abort::Order) }
}

/// The guards of a batch, or the plain panel.
pub(crate) fn guards(p: &Profile, plain: Set, without: u64) -> Set {
    match p.guards {
        Guards::Signers(signers) if rule::holds(without, rule::GUARDS) => signers,
        _ => widened(p, plain, without),
    }
}

/// All holders in place of a panel.
pub(crate) fn widened(p: &Profile, plain: Set, without: u64) -> Set {
    if p.sealed() && rule::holds(without, rule::GUARDS) { p.all() } else { plain }
}

/// The digest of a sealed share, and its own key.
pub(crate) struct Own {
    pub digest: Digest,
    key: Key,
}

impl Drop for Own {
    fn drop(&mut self) {
        self.digest.zeroize();
        self.key.zeroize();
    }
}

/// These values on the heap, or none on plain keys.
pub(crate) fn own(share: &Share, keys: &Keys) -> Option<Box<Own>> {
    if !keys.sealed() {
        return None;
    }
    let mut out = Box::new(Own { digest: [0; 64], key: [0; 32] });
    out.digest.copy_from_slice(&share.digest()[..]);
    let key = keys.own(&out.digest)?;
    out.key.copy_from_slice(&key[..]);
    Some(out)
}

/// Gives each attempt its private seed.
pub(crate) fn seeds(share: &Share, own: &Own, made: &mut Made) {
    for a in 0..made.nonces.len() {
        let mut seed = Box::new([0; 64]);
        let parts: [&[u8]; 4] = [&share.group.kid, &[share.me as u8], &made.rid, &(a as u16).to_le_bytes()];
        hash::prf(&own.key, "frazil/seed", &parts).squeeze(&mut seed[..]);
        made.nonces[a].seed = Some(seed);
    }
}

/// The stream for the tables of an attempt that has a private seed.
pub(crate) fn tables(kid: &Digest, nonce: &Nonce) -> Option<Stream> {
    Some(hash::oracle("frazil/tables", &[kid, &nonce.seed.as_ref()?[..]]))
}

/// Adds the stream that locks a point of the response. Under a sealed key the name of the kit goes before the accept key.
pub fn lock((sealed, kit): (bool, &Name), d: &Digest, (i, j): (usize, usize), key: &[u8], bytes: &mut [u8]) {
    let mut all = Zeroizing::new(Vec::with_capacity(130));
    if sealed {
        kit.put(64, &mut all);
    }
    all.extend_from_slice(key);
    view::lock(d, i, j, &all, bytes);
}

/// The tag from signer j toward signer l, under their layer key.
pub fn tag(key: &Key, kid: &Digest, d: &Digest, j: usize, l: usize) -> K {
    K::draw(&mut hash::prf(key, "frazil/seal", &[kid, d, &[j as u8, l as u8]]))
}

/// Whether the batch of each held item names these signers, or none.
pub(crate) fn serve(stock: &Stock, names: &[Name], signers: Set) -> bool {
    let mut out = true;
    for i in 0..names.len() {
        if let Some(b) = stock.batch(&names[i].batch) {
            out &= stock.0[b].signers == 0 || stock.0[b].signers == signers;
        }
    }
    out
}

#[cfg(all(test, feature = "levers"))]
mod tests {
    use super::*;
    use crate::profile::Form;

    /// The test does not rest on the order of the branches in Profile::valid.
    #[test]
    fn no_lever_joins_the_sealed_form() {
        let p = Profile::row(Form::Three, 3, 4, 1).unwrap();
        for guards in [Guards::All, Guards::Signers(0)] {
            assert!(valid(&p.with_guards(guards)) && p.with_levers(crate::levers::CUT).valid());
            assert!(!valid(&p.with_guards(guards).with_levers(crate::levers::CUT)));
        }
    }
}

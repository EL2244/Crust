//! The heads of requests and the echoes of replies.
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::frame::h;
use crate::pack;
use crate::params::Row;
use mldsa::Poly;
use mldsa::ring;

/// The numbers of the steps.
pub(crate) const COMMIT: u8 = 1;
pub(crate) const OPEN: u8 = 2;
pub(crate) const REFINE: u8 = 3;
pub(crate) const REVEAL: u8 = 4;
pub(crate) const SIGN: u8 = 5;
pub(crate) const RESPOND: u8 = 6;
/// Bytes of the head of a request up to its name, and with its cue, and of an echo.
pub(crate) const NAMED: usize = 65;
pub(crate) const HEAD: usize = NAMED + 8;
pub(crate) const ECHO: usize = 16;

/// The step that a request asks for, from 1 to 6, and the digest after it: gid at Commit, and else the handle of a
/// state. A host hands the request only to a state that waits for this step.
pub fn head(request: &[u8]) -> Option<(u8, Digest)> {
    if request.len() < HEAD || request[0] < COMMIT || request[0] > RESPOND {
        return None;
    }
    let mut name = [0; 64];
    name.copy_from_slice(&request[1..NAMED]);
    Some((request[0], name))
}
/// The handle cm in a reply to Commit, so that a coordinator can expire a state whose session has ended early.
pub fn handle_named(reply: &[u8]) -> Option<Digest> {
    if reply.len() < ECHO + 64 { None } else { Some(pack::digest_at(reply, ECHO)) }
}
/// The name of the file that a request of Open names, so that a host can find the file before it hands over a state.
pub fn file_named(request: &[u8]) -> Option<Digest> {
    if request.len() < HEAD + 64 || request[0] != OPEN {
        return None;
    }
    let mut fd = [0; 64];
    fd.copy_from_slice(&request[HEAD..HEAD + 64]);
    Some(fd)
}
/// The signer set that a request of Open names, so that a host can look for an approval before it hands over a state.
pub fn set_named(row: &Row, request: &[u8]) -> Option<Parties> {
    if request.len() < HEAD + 64 + row.set_len() || request[0] != OPEN {
        return None;
    }
    Some(if row.set_len() == 0 { row.everyone() } else { pack::number(request, HEAD + 64) })
}
/// The context and the message in a request of Reveal, so that a host can look for an approval before it hands over a
/// state.
pub fn message_named(row: &Row, request: &[u8]) -> Option<(Vec<u8>, Vec<u8>)> {
    let sums_at = HEAD + pack::bits_len(row.k);
    if request.len() < sums_at || request[0] != REVEAL {
        return None;
    }
    let live = pack::take_bits(&request[HEAD..sums_at], row.k).ok()?;
    let at = sums_at + pack::fine_len(row) * pack::ones(&live);
    if request.len() <= at || request.len() - at - 1 < usize::from(request[at]) {
        return None;
    }
    let end = at + 1 + usize::from(request[at]);
    Some((request[at + 1..end].to_vec(), request[end..].to_vec()))
}
/// The cue of the request to a place in a round, from the coordinator's seed of the session. It is public from
/// here on. This call alone hashes the seed, and it wipes its stack.
pub(crate) fn fresh(seed: &Key, round: u16, place: usize) -> [u8; 8] {
    ct::wiped!(16 * 1024, { ct::open(h(b"fresh").part(seed).word(round).word(place as u16).public()) })
}
/// A request from its step, the digest that it names, its cue and its body.
pub(crate) fn request(step: u8, name: &[u8], fresh: &[u8; 8], body: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(HEAD + body.len());
    out.push(step);
    out.extend_from_slice(name);
    out.extend_from_slice(fresh);
    out.extend_from_slice(body);
    out
}
pub(crate) fn echo(request: &[u8], x: &[u8]) -> [u8; ECHO] {
    h(b"echo").part(request).part(x).public()
}
/// The reply wait to a request. No other reply to Respond has its length.
pub(crate) fn wait(request: &[u8]) -> [u8; ECHO] {
    h(b"wait").part(request).public()
}
/// A reply that holds its echo alone, with room for more bytes.
pub(crate) fn reply(request: &[u8], x: &[u8], room: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(ECHO + room);
    out.extend_from_slice(&echo(request, x));
    out
}
/// Appends what the echo of Respond reads of a pick.
pub(crate) fn put_pick(ctilde: &[u8], c: &Poly, out: &mut Vec<u8>) {
    out.extend_from_slice(ctilde);
    for i in 0..256 {
        out.push(ring::centre(c[i]) as u8);
    }
}

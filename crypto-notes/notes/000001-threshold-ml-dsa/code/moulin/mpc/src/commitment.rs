//! Commitments to pieces of tosses and to check shares. G on sid, the sender's number, the name of the echo that
//! opens it and 64 secret bytes rnd gives a fingerprint of 64 bytes and a pad. The commitment is the fingerprint and
//! the padded value, and the opening is rnd.
use crate::channel::{Channel, same};
use crate::hash::{Stream, g};
use crate::labels::{self, Echo};
use crate::secret::Secret;
use crate::wire::Vector;

const FINGERPRINT: usize = 64;

/// The form of a commitment to a value of this many bytes.
pub fn form(bytes: usize) -> Vec<Vector> {
    vec![Vector::bytes(FINGERPRINT + bytes)]
}

/// The form of its opening.
pub fn opening_form() -> Vec<Vector> {
    vec![Vector::bytes(64)]
}

/// The fingerprint and then a pad of this many bytes.
fn expand(channel: &Channel, number: u16, echo: Echo, rnd: &[u8], bytes: usize) -> Secret<Vec<u8>> {
    let mut out = Secret::new(vec![0; FINGERPRINT + bytes]);
    g(labels::COMMIT, &[&channel.sid, &number.to_le_bytes(), &echo.name(), rnd]).fill(&mut out);
    out
}

/// This party's commitment to a value, and the opening, which it draws from a secret stream.
pub fn commit(channel: &Channel, echo: Echo, value: &[u8], coins: &mut Stream) -> (Vec<u8>, Secret<Vec<u8>>) {
    let mut rnd = Secret::new(vec![0; 64]);
    coins.fill(&mut rnd);
    let mut commitment = expand(channel, channel.parties.number(channel.place), echo, &rnd, value.len());
    for i in 0..value.len() {
        commitment[FINGERPRINT + i] ^= value[i];
    }
    (commitment.to_vec(), rnd)
}

/// The value of this many bytes under the commitment of the party at this place, and whether the opening meets it.
/// Both strings have passed the check of form.
pub fn open(
    channel: &Channel,
    place: usize,
    echo: Echo,
    commitment: &[u8],
    opening: &[u8],
    bytes: usize,
) -> (Vec<u8>, bool) {
    let due = expand(channel, channel.parties.number(place), echo, opening, bytes);
    let mut value = Vec::with_capacity(bytes);
    for i in 0..bytes {
        value.push(due[FINGERPRINT + i] ^ commitment[FINGERPRINT + i]);
    }
    (value, same(&due[..FINGERPRINT], &commitment[..FINGERPRINT]))
}

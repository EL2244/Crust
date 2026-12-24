//! The shares of zero that the engine's rounds, the program's openings and the MAC checks add to what a party sends.
//! Each takes the digest, so parties with two views get pads that do not cancel.
use crate::channel::Channel;
use crate::engine::KeyPad;
use crate::field::Fp;
use crate::labels;

/// The pad on the program's openings of the round that is about to leave.
pub fn pad_openings(channel: &Channel, values: &mut [Fp]) {
    channel.add_zero(
        labels::PREP,
        &[channel.round().to_le_bytes().to_vec(), channel.digest.to_vec()],
        values,
    );
}

/// The pad on the engine's key step, mod each prime of its modulus.
pub fn key_pad(channel: &Channel) -> KeyPad {
    let (mut pad, input) =
        (KeyPad::zero(), [channel.round().to_le_bytes().to_vec(), channel.digest.to_vec()]);
    for other in 0..channel.parties.signers.len() {
        if other != channel.place {
            add_key_pad(&mut pad, channel, other, &input);
        }
    }
    pad
}

/// The part of that pad that this signer shares with one other.
fn add_key_pad(pad: &mut KeyPad, channel: &Channel, other: usize, input: &[Vec<u8>]) {
    pad.add(&mut channel.zero_stream(other, labels::PREP, input), other < channel.place);
}

/// The pad on the shares of revealed values.
pub fn pad_reveal(channel: &Channel, values: &mut [Fp]) {
    channel.add_zero(labels::REVEAL, &[channel.digest.to_vec()], values);
}

/// The pad on a check share.
pub fn pad_check(channel: &Channel, values: &mut [Fp]) {
    channel.add_zero(labels::CHECK, &[channel.digest.to_vec()], values);
}

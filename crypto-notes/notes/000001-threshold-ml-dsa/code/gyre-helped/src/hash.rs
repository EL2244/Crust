//! The random oracles of the protocol, each one function of bytes under a label of the form "gyre-helped/purpose":
//! streams of field elements from seeds and pair keys, digests of transcripts, and the expansion of coins.
use crate::field::Q;
use mldsa::Xof;

/// The output of one oracle call, read in order. It wipes its state when it drops.
pub struct Stream(mldsa::Stream);

impl Stream {
    /// The next bytes.
    pub fn squeeze(&mut self, out: &mut [u8]) {
        self.0.squeeze(out)
    }
}

/// A stream under a label, read from the given parts in order, each part prefixed by its length. The label is
/// cSHAKE256's customization string, so that each label is a function apart from the others and from FIPS 204's H,
/// which is SHAKE256 itself.
pub fn stream(label: &[u8], parts: &[&[u8]]) -> Stream {
    let mut xof = Xof::labelled(label);
    absorb_from(&mut xof, parts, 0);
    Stream(xof.finish())
}

/// Absorbs the parts from place from on, each prefixed by its length.
fn absorb_from(xof: &mut Xof, parts: &[&[u8]], from: usize) {
    if from < parts.len() {
        xof.absorb_string(parts[from]);
        absorb_from(xof, parts, from + 1);
    }
}

/// A digest: 64 bytes, as FIPS 204 takes for tr and mu, so that a collision costs as much as a forgery of
/// ML-DSA-65. Each value that binds a view, a label, a key or a transcript is a digest.
pub type Digest = [u8; 64];

/// The digest of the given parts under a label.
pub fn digest(label: &[u8], parts: &[&[u8]]) -> Digest {
    let mut out = [0; 64];
    stream(label, parts).squeeze(&mut out);
    out
}

/// 32 bytes under a label, for keys, MACs, seeds, batch tasks and the image of a stored key, whose use needs no
/// collision resistance.
pub fn short(label: &[u8], parts: &[&[u8]]) -> [u8; 32] {
    let mut out = [0; 32];
    stream(label, parts).squeeze(&mut out);
    out
}

/// A uniform element of F_q from a stream: 23 bits of three bytes, drawn again while they are q or above.
pub fn uniform(stream: &mut Stream) -> u32 {
    loop {
        let mut b = [0u8; 3];
        stream.squeeze(&mut b);
        let v = (b[0] as u32) | ((b[1] as u32) << 8) | (((b[2] & 0x7f) as u32) << 16);
        // Whether a draw is refused is independent of the values that are kept, so it may be public.
        if ct::open(v < Q) {
            return v;
        }
    }
}

/// n uniform elements of F_q.
pub fn uniforms(stream: &mut Stream, n: usize) -> alloc::vec::Vec<u32> {
    let mut out = alloc::vec::Vec::with_capacity(n);
    for _ in 0..n {
        out.push(uniform(stream));
    }
    out
}

/// The first n uniform elements of F_q that the stream under a label gives.
pub fn values(label: &[u8], parts: &[&[u8]], n: usize) -> alloc::vec::Vec<u32> {
    uniforms(&mut stream(label, parts), n)
}

/// Bytes of a list of field elements, three to a value, for digests.
pub fn bytes_of(values: &[u32]) -> alloc::vec::Vec<u8> {
    let mut out = alloc::vec::Vec::with_capacity(3 * values.len());
    for i in 0..values.len() {
        out.push(values[i] as u8);
        out.push((values[i] >> 8) as u8);
        out.push((values[i] >> 16) as u8);
    }
    out
}

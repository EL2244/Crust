//! The oracle H' and the PRF F. Each use has a label of its own, and the label with the parts before it fixes the
//! length of each part but the last. Names of set-ups and stored forms may also hold a family.
use mldsa::Q;
use mldsa::keccak::Stream;
use mldsa::keccak::Xof;
use zeroize::Zeroize;

/// A salt, a name or a digest.
pub type Digest = [u8; 64];
/// A pair key, a seed, or a key that F gives.
pub type Key = [u8; 32];

/// Absorbs the parts from number from on.
pub(crate) fn absorb(x: &mut Xof, parts: &[&[u8]], from: usize) {
    if from < parts.len() {
        x.absorb(parts[from]);
        absorb(x, parts, from + 1);
    }
}

/// H'(label; parts): cSHAKE256 under the label.
pub fn oracle(label: &str, parts: &[&[u8]]) -> Stream {
    let mut x = Xof::labelled(label.as_bytes());
    absorb(&mut x, parts, 0);
    x.finish()
}

/// The first 64 bytes of the oracle's answer.
pub fn digest(label: &str, parts: &[&[u8]]) -> Digest {
    let mut out = [0; 64];
    oracle(label, parts).squeeze(&mut out);
    out
}

/// Appends the digest of a string under this label. The vector has room for it.
pub fn end(label: &str, b: &mut Vec<u8>) {
    let mut end = digest(label, &[b]);
    b.extend_from_slice(&end);
    end.zeroize();
}

/// The length of a string less the digest that ends it, or None if it is torn.
pub fn whole(label: &str, b: &[u8]) -> Option<usize> {
    if b.len() < 64 {
        return None;
    }
    let len = b.len() - 64;
    let mut end = digest(label, &[&b[..len]]);
    let good = same(&end, &b[len..]);
    end.zeroize();
    if good { Some(len) } else { None }
}

/// F(key; label, parts): KMACXOF256 with the label as its customization.
pub fn prf(key: &Key, label: &str, parts: &[&[u8]]) -> Stream {
    let mut x = Xof::kmac256(key, label.as_bytes());
    absorb(&mut x, parts, 0);
    x.finish_kmac_xof()
}

/// The first 32 bytes of F: a MAC or a key.
pub fn short(key: &Key, label: &str, parts: &[&[u8]]) -> Key {
    let mut out = [0; 32];
    prf(key, label, parts).squeeze(&mut out);
    out
}

/// BelowQ: the next string of three bytes whose low 23 bits lie under q. Time shows how many were refused, which says
/// nothing of the value that is kept.
#[cfg(any(test, feature = "lab"))]
pub fn below_q(s: &mut Stream) -> u32 {
    loop {
        let mut b = [0u8; 3];
        s.squeeze(&mut b);
        let x = b[0] as u32 | (b[1] as u32) << 8 | (b[2] as u32 & 127) << 16;
        if ct::open(x < Q) {
            return x;
        }
    }
}

/// Fills out by BelowQ, which keeps the low 23 bits of three bytes if they lie under q. Each pass reads no more strings than values are missing, so it reads what BelowQ would read.
pub fn residues(s: &mut Stream, out: &mut [u32]) {
    let (mut bytes, mut at) = ([0u8; 3 * 136], 0);
    while at < out.len() {
        let count = if out.len() - at < 136 { out.len() - at } else { 136 };
        s.squeeze(&mut bytes[..3 * count]);
        let mut over = 0;
        for i in 0..count {
            let x =
                bytes[3 * i] as u32 | (bytes[3 * i + 1] as u32) << 8 | (bytes[3 * i + 2] as u32 & 127) << 16;
            out[at + i] = x;
            over |= (Q - 1).wrapping_sub(x);
        }
        if ct::open(over >> 31) == 0 {
            at += count;
        } else {
            let from = at;
            for i in 0..count {
                let x = out[from + i];
                out[at] = x;
                at += ct::open(x.wrapping_sub(Q) >> 31) as usize;
            }
        }
    }
    bytes.zeroize();
}

/// The digest of round r and the stream of its coins, from the sponge that has taken the reply.
pub fn close(x: Xof) -> (Digest, Stream) {
    let (mut coins, mut g) = (x.finish(), [0; 64]);
    coins.squeeze(&mut g);
    (g, coins)
}

/// The sponge of the chain for round r, before the reply.
pub fn chain(r: usize, before: &Digest) -> Xof {
    Xof::labelled(b"seed-engine/chain").with(&(r as u16).to_le_bytes()).with(before)
}

/// The sponge of part i of round r, before its replies.
pub fn part(r: usize, before: &Digest, i: usize) -> Xof {
    Xof::labelled(b"seed-engine/part").with(&(r as u16).to_le_bytes()).with(before).with(&[i as u8])
}

/// Whether two strings of one length are equal. Only the verdict shows.
pub fn same(a: &[u8], b: &[u8]) -> bool {
    let mut differs = (a.len() != b.len()) as u8;
    for i in 0..a.len().min(b.len()) {
        differs |= a[i] ^ b[i];
    }
    ct::open(differs == 0)
}

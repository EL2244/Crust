//! MACs of Join and of the echoes, which the coordinator adds up, and pads.
use crate::Abort;
use crate::base::Base;
use crate::base::Data;
use crate::base::Planes;
use crate::hash;
use crate::hash::Digest;
use crate::hash::Key;
use crate::keys::Keys;
use crate::rule;
use crate::text::Text;
use zeroize::Zeroizing;

/// The uses of MACs.
pub(crate) const JOIN: u8 = 0;
pub(crate) const FIRST: u8 = 1;
pub(crate) const SECOND: u8 = 2;

fn mac(keys: &Keys, kind: u8, view: &Digest, ends: (usize, usize), without: u64) -> Key {
    let (pair, named) = (&keys.pairs[ends.0 + ends.1 - keys.me], !rule::off(without, rule::ECHO_ENDS) as u8);
    let ends = keys.terms.ends(ends.0, ends.1);
    hash::short(pair, "large-engine/mac", &[&[kind, named * ends[0], named * ends[1]], view])
}

/// Appends a MAC toward each other holder.
pub(crate) fn put_macs(keys: &Keys, kind: u8, view: &Digest, out: &mut Vec<u8>, without: u64) {
    let at = out.len();
    out.reserve(32 * keys.terms.n);
    for l in 0..keys.terms.n {
        if l != keys.me {
            out.extend_from_slice(&mac(keys, kind, view, (keys.me, l), without));
        }
    }
    ct::open_slice(&out[at..]);
}

/// Whether the sum is that of the MACs of all others.
pub(crate) fn holds(keys: &Keys, kind: u8, view: &Digest, sum: &[u8], without: u64) -> bool {
    let mut want = Zeroizing::new([0u8; 32]);
    for l in 0..keys.terms.n {
        if l != keys.me {
            let one = Zeroizing::new(mac(keys, kind, view, (l, keys.me), without));
            for i in 0..32 {
                want[i] ^= one[i];
            }
        }
    }
    hash::same(&want[..], sum)
}

/// The sum toward each holder, from messages that start with MACs.
pub(crate) fn sums(messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
    let (n, mut short) = (messages.len(), false);
    for j in 0..n {
        short |= messages[j].len() < 32 * (n - 1);
    }
    if short {
        return Err(Abort::Malformed);
    }
    let mut out = vec![vec![0u8; 32]; n];
    for j in 0..n {
        for l in 0..n - 1 {
            for i in 0..32 {
                out[l + (l >= j) as usize][i] ^= messages[j][32 * l + i];
            }
        }
    }
    Ok(out)
}

/// The streams of the pads of a round, one for each other holder.
pub(crate) fn pads(keys: &Keys, round: usize, view: &Digest) -> Vec<mldsa::keccak::Stream> {
    let mut out = Vec::with_capacity(keys.terms.n);
    for l in 0..keys.terms.n {
        let ends = keys.terms.ends(keys.me.min(l), keys.me.max(l));
        out.push(hash::prf(
            &keys.pairs[l],
            "large-engine/pad",
            &[&(round as u16).to_le_bytes(), view, &ends],
        ));
    }
    out
}

/// Adds the pads with higher numbers, and subtracts those with lower ones.
pub(crate) fn add_pads<B: Base>(me: usize, pads: &mut [mldsa::keccak::Stream], x: &mut Planes<B>) {
    let mut one = Planes::<B>::new(1, x.planes * x.count);
    let (mut up, mut down) = (one.clone(), one.clone());
    for l in 0..pads.len() {
        if l != me {
            B::draw(&mut pads[l], &mut one.data, x.planes * x.count, B::RING.bits());
            if l > me {
                B::add_lanes(&mut up.data, 0, &one.data, 0, one.count);
            } else {
                B::add_lanes(&mut down.data, 0, &one.data, 0, one.count);
            }
        }
    }
    up.add_scaled(&down, B::neg(1));
    for c in 0..x.planes {
        let count = x.count;
        B::add_lanes(x.plane_mut(c), 0, &up.data, c * count, count);
    }
}

/// Appends vectors of any rings.
pub(crate) fn put(text: &mut Text, x: &[Data]) {
    for i in 0..x.len() {
        match &x[i] {
            Data::Bit(x) => text.put_all(x, 1),
            Data::Small(x) => text.put_all(x, 17),
            Data::Wide(x) => text.put_all(x, 64),
            Data::Q(x) => text.put_all(x, 23),
            Data::Huge(x) => text.put_all(x, 104),
            Data::None => {}
        }
    }
}

/// The digest after a round with this public reply.
pub(crate) fn chain(round: usize, before: &Digest, public: &[u8]) -> Digest {
    hash::digest("large-engine/chain", &[&(round as u16).to_le_bytes(), before, public])
}

/// The name of the list of the test of form (0) or of the last list (1).
pub(crate) fn list_name(which: u8, view: &Digest) -> Digest {
    hash::digest("large-engine/list-name", &[&[which], view])
}

//! The base's folding over K, for any count of levels. A label names the chain. The call of level l, from 0, hashes the
//! byte l + 1, the digest before it and both values as sent (30 bytes each, as parts of their own), and gives the next
//! digest in 64 bytes and then the coin. The last call hashes the byte levels + 1, the last digest and the last value,
//! and gives the weight gamma.
use super::fp::Ext;
use super::fp::Fp;
use super::fp::P;
use pingo::hash;
use pingo::hash::Digest;
use zeroize::Zeroize;

/// A claim <X, Y> = Z. It is affine in shared values, which are values at the prover and points at a checker.
pub struct Claim {
    /// X.
    pub x: Vec<Ext>,
    /// Y.
    pub y: Vec<Ext>,
    /// Z.
    pub z: Ext,
}

impl Drop for Claim {
    fn drop(&mut self) {
        self.x.zeroize();
        self.y.zeroize();
        self.z.zeroize();
    }
}

impl Claim {
    /// An empty claim with room for all places of this many levels.
    pub fn new(levels: usize) -> Claim {
        Claim { x: Vec::with_capacity(1 << levels), y: Vec::with_capacity(1 << levels), z: Ext::ZERO }
    }

    /// Adds a place.
    pub fn push(&mut self, x: Fp, y: Ext) {
        self.x.push(Ext::of(x));
        self.y.push(y);
    }

    /// Adds the last place, which hides the last value.
    pub fn close(&mut self, x: Ext) {
        self.x.push(x);
        self.y.push(Ext::ZERO);
    }
}

fn bytes(x: Ext) -> Vec<u8> {
    let mut out = Vec::with_capacity(super::fp::EXT_BYTES);
    x.encode(&mut out);
    out
}

/// Appends elements.
pub fn put(values: &[Ext], out: &mut Vec<u8>) {
    for i in 0..values.len() {
        values[i].encode(out);
    }
}

/// The call of level l: it moves h on and gives the coin.
fn level(label: &str, l: usize, h: &mut Digest, low: Ext, high: Ext) -> Ext {
    let mut s = hash::xof(label, &[&[l as u8 + 1], &h[..], &bytes(low), &bytes(high)]);
    s.squeeze(h);
    Ext::draw(&mut s)
}

/// The prover's values: two for each level, each less its mask, and then the last X. masks holds three residues for
/// each mask.
pub fn prove(label: &str, levels: usize, mut c: Claim, mut h: Digest, masks: &[Fp]) -> Vec<Ext> {
    c.x.resize(1 << levels, Ext::ZERO);
    c.y.resize(1 << levels, Ext::ZERO);
    let mut out = Vec::with_capacity(2 * levels + 1);
    for l in 0..levels {
        let m = 1 << (levels - l - 1);
        let (mut at0, mut at2) = (Ext::ZERO, Ext::ZERO);
        for i in 0..m {
            // The upper halves now hold the differences, and the lines pass lower + 2 difference at 2.
            let (dx, dy) = (c.x[m + i] - c.x[i], c.y[m + i] - c.y[i]);
            at0 = at0 + c.x[i] * c.y[i];
            at2 = at2 + (c.x[m + i] + dx) * (c.y[m + i] + dy);
            c.x[m + i] = dx;
            c.y[m + i] = dy;
        }
        out.push(ct::open(at0 - Ext::at(masks, 6 * l)));
        out.push(ct::open(at2 - Ext::at(masks, 6 * l + 3)));
        let coin = level(label, l, &mut h, out[2 * l], out[2 * l + 1]);
        for i in 0..m {
            c.x[i] = c.x[i] + coin * c.x[m + i];
            c.y[i] = c.y[i] + coin * c.y[m + i];
        }
    }
    out.push(ct::open(c.x[0]));
    out
}

/// A checker's point of the check value, from its points of the claim and of the masks.
pub fn point(label: &str, levels: usize, c: &Claim, mut h: Digest, sent: &[Ext], masks: &[Fp]) -> Ext {
    let (half, two) = (Fp::signed(P.div_ceil(2) as i128), Ext::of(Fp::small(2)));
    let (mut coins, mut z) = (Vec::with_capacity(levels), c.z);
    for l in 0..levels {
        let t = level(label, l, &mut h, sent[2 * l], sent[2 * l + 1]);
        let (at0, at2) = (sent[2 * l] + Ext::at(masks, 6 * l), sent[2 * l + 1] + Ext::at(masks, 6 * l + 3));
        let (t1, t2) = (t - Ext::ONE, t - two);
        z = (t1 * t2 * at0 + t * t1 * at2).scale(half) - t * t2 * (z - at0);
        coins.push(t);
    }
    // The weight of a place is a product of one factor for each level: the coin in an upper half, else one less it.
    let mut weights = vec![Ext::ONE; 1 << levels];
    for s in 0..levels {
        let (m, coin) = (1 << s, coins[levels - s - 1]);
        for i in 0..m {
            weights[m + i] = weights[i] * coin;
            weights[i] = weights[i] - weights[m + i];
        }
    }
    // All places of X but the last hold residues.
    let last = c.x.len() - 1;
    let (mut x, mut y) = (weights[last] * c.x[last], Ext::ZERO);
    for p in 0..last {
        x = x + weights[p].scale(c.x[p].0[0]);
        y = y + weights[p] * c.y[p];
    }
    let shown = sent[2 * levels];
    let gamma = Ext::draw(&mut hash::xof(label, &[&[levels as u8 + 1], &h, &bytes(shown)]));
    gamma * (x - shown) + shown * y - z
}

#[cfg(test)]
mod tests {
    use super::*;

    fn over(x: Ext, Ext(a): Ext) -> Ext {
        let three = Fp::small(3);
        let b =
            [a[0] * a[0] - three * a[1] * a[2], three * a[2] * a[2] - a[0] * a[1], a[1] * a[1] - a[0] * a[2]];
        x * Ext(b).scale((a[0] * b[0] + three * (a[1] * b[2] + a[2] * b[1])).inverse())
    }

    /// On a false claim, a prover fits its last value to the last equation, or to a weight that does not read it.
    #[test]
    fn a_fitted_last_value_is_caught() {
        let mut s = hash::xof("pingo/test", &[b"fold"]);
        let (masks, y): (Vec<Fp>, Vec<Ext>) =
            (vec![Fp::ZERO; 15], (0..3).map(|_| Ext::draw(&mut s)).collect());
        let claim = |gap: u64| {
            let mut c = Claim::new(2);
            (0..3).for_each(|i| c.push(Fp::small(i as u64 + 5), y[i]));
            c.z = (0..3).fold(Ext::of(Fp::small(gap)), |z, i| z + c.x[i] * c.y[i]);
            c.close(Ext([Fp::small(7); 3]));
            c
        };
        let mut sent = prove("pingo/test", 2, claim(0), [0; 64], &masks);
        let at = |gap, sent: &[Ext]| point("pingo/test", 2, &claim(gap), [0; 64], sent, &masks);
        assert!(at(0, &sent) == Ext::ZERO && at(1, &sent) != Ext::ZERO);
        let mut turned = claim(0);
        core::mem::swap(&mut turned.x, &mut turned.y);
        let (x, y, mut h) = (sent[4], prove("pingo/test", 2, turned, [0; 64], &masks)[4], [0; 64]);
        let z = x * y - at(1, &sent);
        level("pingo/test", 0, &mut h, sent[0], sent[1]);
        level("pingo/test", 1, &mut h, sent[2], sent[3]);
        let early = Ext::draw(&mut hash::xof("pingo/test", &[&[3], &h]));
        for (gamma, last) in [(Ext::ZERO, over(z, y)), (early, over(z - early * x, y - early))] {
            assert_eq!(gamma * (x - last) + last * y - z, Ext::ZERO);
            sent[4] = last;
            assert_ne!(at(1, &sent), Ext::ZERO);
        }
    }
}

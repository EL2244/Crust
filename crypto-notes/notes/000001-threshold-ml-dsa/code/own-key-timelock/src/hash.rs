//! The hash functions, one for each use. Each is cSHAKE256 under its own label, which keeps it apart from the
//! others and from the SHAKE256 of ML-KEM and ML-DSA. Each field is preceded by its length.
use crate::field::{P, Value, W, encode};
use crate::table::KEM_BYTES;
use mldsa::{Stream, Xof};

fn number(x: &mut Xof, n: u64) {
    x.absorb_string(&n.to_le_bytes());
}

/// The pair l of table digest and label.
fn place(x: &mut Xof, d: &[u8; 64], label: &[u8]) {
    x.absorb_string(d);
    x.absorb_string(label);
}

/// A uniform value, by rejection on 12 bits. Which candidates are skipped says nothing of those that are kept.
fn value(s: &mut Stream) -> Value {
    let mut v = [0; W];
    let mut i = 0;
    while i < W {
        let (a, b, c) = (s.byte() as u16, s.byte() as u16, s.byte() as u16);
        let (first, second) = (a | ((b & 15) << 8), (b >> 4) | (c << 4));
        if ct::open((first as u32) < P) {
            v[i] = first;
            i += 1;
        }
        if i < W && ct::open((second as u32) < P) {
            v[i] = second;
            i += 1;
        }
    }
    v
}

fn word(s: &mut Stream) -> [u8; 32] {
    let mut out = [0; 32];
    s.squeeze(&mut out);
    out
}

/// cx, which names the epoch and the view. It has 64 bytes, since two views with one cx would share their releases.
pub fn context(epoch: &[u8], view: u64) -> [u8; 64] {
    let mut x = Xof::labelled(b"own-key-timelock/context");
    x.absorb_string(epoch);
    number(&mut x, view);
    x.digest64()
}

/// The release of party j.
#[inline(never)]
pub fn release(root: &[u8; 32], cx: &[u8; 64], j: u64) -> [u8; 32] {
    let mut x = Xof::labelled(b"own-key-timelock/release");
    x.absorb_string(root);
    x.absorb_string(cx);
    number(&mut x, j);
    x.digest32()
}

/// The digest of a release.
pub fn announce(cx: &[u8; 64], j: u64, r: &[u8; 32]) -> [u8; 32] {
    let mut x = Xof::labelled(b"own-key-timelock/announce");
    x.absorb_string(cx);
    number(&mut x, j);
    x.absorb_string(r);
    x.digest32()
}

/// The seed of the key pair that a release gives under the salt.
pub fn seed(cx: &[u8; 64], salt: &[u8; 32], j: u64, r: &[u8; 32]) -> [u8; 64] {
    let mut x = Xof::labelled(b"own-key-timelock/seed");
    x.absorb_string(cx);
    x.absorb_string(salt);
    number(&mut x, j);
    x.absorb_string(r);
    x.digest64()
}

/// The digest D of an encoded table.
pub fn table(encoding: &[u8]) -> [u8; 64] {
    let mut x = Xof::labelled(b"own-key-timelock/table");
    x.absorb_string(encoding);
    x.digest64()
}

/// The digest that a party signs for an encoded batch.
pub fn batch(encoding: &[u8]) -> [u8; 64] {
    let mut x = Xof::labelled(b"own-key-timelock/batch");
    x.absorb_string(encoding);
    x.digest64()
}

/// The sender's secret sigma.
pub fn secret(d: &[u8; 64], label: &[u8], message: &[u8; 32], fresh: &[u8; 64]) -> Value {
    let mut x = Xof::labelled(b"own-key-timelock/secret");
    place(&mut x, d, label);
    x.absorb_string(message);
    x.absorb_string(fresh);
    value(&mut x.finish())
}

/// n coefficients, and the coins of encapsulation for each of n parties.
pub fn expand(cx: &[u8; 64], sigma: &Value, n: usize) -> (Vec<Value>, Vec<[u8; 32]>) {
    let mut x = Xof::labelled(b"own-key-timelock/expand");
    x.absorb_string(cx);
    x.absorb_string(&encode(sigma));
    let mut s = x.finish();
    let (mut a, mut coins) = (Vec::with_capacity(n), Vec::with_capacity(n));
    for _ in 0..n {
        a.push(value(&mut s));
    }
    for _ in 0..n {
        coins.push(word(&mut s));
    }
    (a, coins)
}

/// The mask of the message, and the hash v that binds sigma.
pub fn mask(d: &[u8; 64], label: &[u8], sigma: &Value) -> ([u8; 32], [u8; 64]) {
    let mut x = Xof::labelled(b"own-key-timelock/mask");
    place(&mut x, d, label);
    x.absorb_string(&encode(sigma));
    let mut s = x.finish();
    let (p, mut v) = (word(&mut s), [0; 64]);
    s.squeeze(&mut v);
    (p, v)
}

/// The pad and the tag of slot j, bound to the head (l, w, v).
pub fn wrap(
    d: &[u8; 64],
    label: &[u8],
    w: &[u8; 32],
    v: &[u8; 64],
    j: u64,
    c: &[u8; KEM_BYTES],
    key: &[u8; 32],
) -> (Value, [u8; 32]) {
    let mut x = Xof::labelled(b"own-key-timelock/wrap");
    place(&mut x, d, label);
    x.absorb_string(w);
    x.absorb_string(v);
    number(&mut x, j);
    x.absorb_string(c);
    x.absorb_string(key);
    let mut s = x.finish();
    let tag = word(&mut s);
    (value(&mut s), tag)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn values_keep_3328_and_skip_3329_in_both_places() {
        let mut seen = [0; 4];
        for i in 0..4000u64 {
            let stream = || Xof::shake256().with(&i.to_le_bytes()).finish();
            let (mut s, mut kept) = (stream(), Vec::new());
            while kept.len() < W {
                let x = s.byte() as u32 | (s.byte() as u32) << 8 | (s.byte() as u32) << 16;
                for (place, c) in [x & 0xfff, x >> 12].into_iter().enumerate() {
                    if kept.len() < W && (c == 3328 || c == 3329) {
                        seen[2 * place + (c - 3328) as usize] += 1;
                    }
                    if c < 3329 {
                        kept.push(c as u16);
                    }
                }
            }
            let mut t = stream();
            assert_eq!(value(&mut t)[..], kept[..W]);
            assert_eq!(t.byte(), s.byte(), "a candidate left over is dropped");
        }
        assert!(seen.iter().all(|n| *n > 0));
    }

    #[test]
    fn each_hash_reads_each_field() {
        let (a, b, c, x, y) = ([1; 32], [2; 32], [3; KEM_BYTES], [4; W], [5; W]);
        // Two contexts or digests that differ in the last byte alone.
        let (p, mut q) = ([6; 64], [6; 64]);
        q[63] = 7;
        let r = release(&a, &p, 0);
        assert!(r != release(&b, &p, 0) && r != release(&a, &q, 0) && r != release(&a, &p, 1));
        let d = announce(&p, 0, &a);
        assert!(d != announce(&q, 0, &a) && d != announce(&p, 1, &a) && d != announce(&p, 0, &b));
        let s = seed(&p, &a, 0, &a);
        assert!(
            [seed(&q, &a, 0, &a), seed(&p, &b, 0, &a), seed(&p, &a, 1, &a), seed(&p, &a, 0, &b)]
                .iter()
                .all(|o| *o != s)
        );
        let k = secret(&p, b"l", &a, &[0; 64]);
        let others =
            [secret(&q, b"l", &a, &[0; 64]), secret(&p, b"m", &a, &[0; 64]), secret(&p, b"l", &b, &[0; 64])];
        assert!(others.iter().all(|o| *o != k) && k != secret(&p, b"l", &a, &[1; 64]));
        let e = expand(&p, &x, 2);
        assert!([expand(&q, &x, 2), expand(&p, &y, 2)].iter().all(|o| o.0[0] != e.0[0] && o.1[0] != e.1[0]));
        let m = mask(&p, b"l", &x);
        assert!(
            [mask(&q, b"l", &x), mask(&p, b"m", &x), mask(&p, b"l", &y)]
                .iter()
                .all(|o| o.0 != m.0 && o.1 != m.1)
        );
        let w = wrap(&p, b"l", &a, &[0; 64], 0, &c, &a);
        let others = [
            wrap(&q, b"l", &a, &[0; 64], 0, &c, &a),
            wrap(&p, b"m", &a, &[0; 64], 0, &c, &a),
            wrap(&p, b"l", &b, &[0; 64], 0, &c, &a),
            wrap(&p, b"l", &a, &[1; 64], 0, &c, &a),
            wrap(&p, b"l", &a, &[0; 64], 1, &c, &a),
            wrap(&p, b"l", &a, &[0; 64], 0, &[4; KEM_BYTES], &a),
            wrap(&p, b"l", &a, &[0; 64], 0, &c, &b),
        ];
        assert!(others.iter().all(|o| o.0 != w.0 && o.1 != w.1));
    }
}

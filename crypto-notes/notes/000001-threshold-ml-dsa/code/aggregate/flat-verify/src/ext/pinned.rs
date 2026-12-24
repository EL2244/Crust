//! Files with pinned digests, which the compiler tests.
use aggregate_hash::sha512::IV;
use aggregate_hash::sha512::K;
use sha2::Digest;

/// The compression of SHA-512 (FIPS 180-4, section 6.4) on a state and a block in words 0 to 15. It calls no function,
/// since the compiler evaluates calls slowly. Words are held in 128 bits, so that sums do not overflow.
const fn compressed(h: [u128; 8], mut w: [u128; 80]) -> [u128; 8] {
    const LOW: u128 = u64::MAX as u128;
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut last] = h;
    let mut t = 0;
    while t < 80 {
        // A word beside its copy turns by a shift.
        if t >= 16 {
            let (x, y) = (w[t - 15], w[t - 2]);
            let (xx, yy) = (x << 64 | x, y << 64 | y);
            let small = ((xx >> 1 ^ xx >> 8 ^ x >> 7) & LOW) + ((yy >> 19 ^ yy >> 61 ^ y >> 6) & LOW);
            w[t] = (small + w[t - 7] + w[t - 16]) & LOW
        }
        let (aa, ee) = (a << 64 | a, e << 64 | e);
        let t1 = last + ((ee >> 14 ^ ee >> 18 ^ ee >> 41) & LOW) + (e & f ^ !e & g) + K[t] as u128 + w[t];
        let t2 = ((aa >> 28 ^ aa >> 34 ^ aa >> 39) & LOW) + (a & b ^ a & c ^ b & c);
        (last, g, f, e, d, c, b, a) = (g, f, e, (d + t1) & LOW, c, b, a, (t1 + t2) & LOW);
        t += 1
    }
    let mut out = [a, b, c, d, e, f, g, last];
    t = 0;
    while t < 8 {
        out[t] = (out[t] + h[t]) & LOW;
        t += 1
    }
    out
}
/// SHA-512 in a form that the compiler evaluates.
const fn evaluated(file: &[u8]) -> [u128; 8] {
    let (mut h, mut at, blocks) = ([0; 8], 0, (file.len() + 17).div_ceil(128));
    while at < 8 {
        h[at] = IV[at] as u128;
        at += 1
    }
    at = 0;
    while at < 128 * blocks {
        let (mut w, end) = ([0; 80], at + 128);
        while at < end {
            let byte = if at < file.len() { file[at] } else { 0x80 * (at == file.len()) as u8 };
            w[at / 8 % 16] = w[at / 8 % 16] << 8 | byte as u128;
            at += 1
        }
        if at == 128 * blocks {
            w[15] = 8 * file.len() as u128
        }
        h = compressed(h, w)
    }
    h
}

/// A file that has its pinned digest, the first 32 bytes of SHA-512.
pub(super) struct Pinned {
    file: &'static [u8],
    digest: [u8; 32],
}
impl Pinned {
    /// It panics if the file has another digest, so a constant of this type stops the build.
    pub(super) const fn new(file: &'static [u8], digest: [u8; 32]) -> Self {
        let (h, want) = (evaluated(file), digest.as_chunks::<8>().0);
        let mut i = 0;
        while i < 4 {
            assert!(
                h[i] == u64::from_be_bytes(want[i]) as u128,
                "a file of the folder tables has another digest"
            );
            i += 1
        }
        Self { file, digest }
    }
    pub(super) const fn file(&self) -> &'static [u8] {
        self.file
    }
    /// The same test at run time.
    pub(super) fn holds(&self) -> bool {
        sha2::Sha512::digest(self.file)[..32] == self.digest
    }
}

#[cfg(test)]
mod tests {
    extern crate std;
    use super::super::CONSTANTS;
    use super::*;

    #[test]
    fn another_file_or_digest_is_refused() {
        let Pinned { file, digest } = CONSTANTS;
        let refused = |file, digest| {
            let stopped = std::panic::catch_unwind(|| Pinned::new(file, digest)).is_err();
            [stopped, !Pinned { file, digest }.holds()]
        };
        assert_eq!([refused(file, digest), refused(&file[1..], digest)], [[false; 2], [true; 2]]);
        for at in 0..32 {
            let mut other = digest;
            other[at] ^= 1;
            assert_eq!(refused(file, other), [true; 2])
        }
    }
    #[test]
    fn the_evaluated_hash_is_sha512() {
        for n in 0..400 {
            let part = &CONSTANTS.file[..n];
            let digest = evaluated(part).map(|x| (x as u64).to_be_bytes());
            assert_eq!(digest.as_flattened(), &sha2::Sha512::digest(part)[..], "{n}")
        }
    }
}

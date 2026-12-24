//! Where random bytes come from.

use crate::api::Error;
use rand_core::TryCryptoRng;
use zeroize::Zeroize;

/// Seals `Coins` and `scheme::Entropy`. Only the feature `vectors` exports it.
pub trait Unmixed {}

impl<R: TryCryptoRng + ?Sized> Unmixed for R {}

/// A source of random bytes. Every `TryCryptoRng` is one: its bytes are XORed with fresh bytes from the
/// operating system, if the target has one, since a generator in user space repeats itself after a fork.
pub trait Coins: Unmixed {
    #[doc(hidden)]
    fn coins(&mut self, out: &mut [u8]) -> Result<(), Error>;
}

impl<R: TryCryptoRng + ?Sized> Coins for R {
    fn coins(&mut self, out: &mut [u8]) -> Result<(), Error> {
        // The system's bytes are drawn last, so the caller's cannot depend on them.
        if self.try_fill_bytes(out).is_ok() && mix(out) {
            return Ok(());
        }
        out.zeroize();
        Err(Error::Rng)
    }
}

/// XORs bytes of `source` into `out`. False if it fails.
#[cfg(not(any(target_os = "none", target_os = "unknown")))]
fn mix_from(out: &mut [u8], mut source: impl FnMut(&mut [u8]) -> bool) -> bool {
    let mut fresh = zeroize::Zeroizing::new([0u8; 64]);
    out.chunks_mut(64).all(|c| {
        let ok = source(&mut fresh[..c.len()]);
        c.iter_mut().zip(fresh.iter()).for_each(|(x, y)| *x ^= y);
        ok
    })
}

#[cfg(not(any(target_os = "none", target_os = "unknown")))]
fn mix(out: &mut [u8]) -> bool {
    mix_from(out, |b| getrandom::fill(b).is_ok())
}

/// Browsers and bare machines have no system to ask: the caller's generator stands alone.
#[cfg(any(target_os = "none", target_os = "unknown"))]
fn mix(_: &mut [u8]) -> bool {
    true
}

#[cfg(test)]
mod tests {
    #[test]
    fn both_sources_count() {
        let (mut out, mut n) = ([0x1f; 130], 0);
        assert!(super::mix_from(&mut out, |b| (n += 16, b.fill(n), true).2));
        assert_eq!((out[0], out[63], out[64], out[129]), (0x0f, 0x0f, 0x3f, 0x2f));
        assert!(!super::mix_from(&mut out, |b| b.len() == 64));
    }
}

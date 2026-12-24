//! Makes the crate choose the routines of another processor, which the processor at hand has to run.

/// x86-64: writes the crate's records of the features and of the core. They lie at two offsets from ct_open (taint.sh).
#[cfg(target_arch = "x86_64")]
pub fn choose(name: &str, offsets: &[isize]) -> Option<()> {
    use std::sync::atomic::{AtomicU8, AtomicU32, Ordering::Relaxed};
    let found = fastfrodo::cpu::features().words();
    let &[features, core] = offsets else { return None };
    let place = |offset| (crate::ct_open as *const u8).wrapping_offset(offset);
    // SAFETY: four words and a byte of the crate's, all atomics.
    let (words, core) = unsafe { (&*place(features).cast::<[AtomicU32; 4]>(), &*place(core).cast::<AtomicU8>()) };
    assert!((0..4).all(|i| words[i].load(Relaxed) == found[i]));
    // Intel's, the hint to avoid 512 bits, AVX-512 with VNNI, VAES, and the crate's number for the family.
    let (intel, avoid, avx512, vaes, family) = match name {
        "aesni" => (0, 0, 0, 0, 3),
        "vaes" => (0, 0, 0, 1, 3),
        "clx" => (1, 1, 1, 0, 1),
        "icx" => (1, 1, 1, 1, 1),
        "spr" => (1, 0, 1, 1, 1),
        "gnr" => (1, 0, 1, 1, 4),
        "zen4" => (0, 0, 1, 1, 3),
        _ => return None,
    };
    let (wide, rest) = (1 << 16 | 3 << 30, 1 << 9 | 1 << 11);
    let wanted = (avx512 * wide, vaes << 9 | avx512 << 11);
    (found[2] & wanted.0 == wanted.0 && found[3] & wanted.1 == wanted.1).then_some(())?;
    words[0].store(found[0] & !(1 << 30) | intel << 30, Relaxed);
    words[2].store(found[2] & !(wide | 1 << 14) | wanted.0 | avoid << 14, Relaxed);
    words[3].store(found[3] & !rest | wanted.1, Relaxed);
    core.store(family, Relaxed);
    Some(())
}

/// aarch64: names the core and its features to the crate.
#[cfg(target_arch = "aarch64")]
pub fn choose(name: &str, _: &[isize]) -> Option<()> {
    unsafe extern "C" {
        safe fn getauxval(kind: u64) -> u64;
    }
    const SHA3: u64 = 1 << 17;
    const DIT: u64 = 1 << 24;
    let (midr, bits) = match name {
        "n1" => (0x413f_d0c1, 0),
        "nosha3" => (0x411f_d401, DIT),
        "v1" => (0x411f_d401, SHA3 | DIT),
        "sha3" => (0, SHA3 | DIT),
        _ => return None,
    };
    let found = getauxval(16);
    (found & bits == bits).then_some(())?;
    // SAFETY: the processor has every feature claimed.
    unsafe { fastfrodo::cpu::aarch64::init_from_hwcap(found & !(SHA3 | DIT) | bits, Some(midr)) }.then_some(())
}

//! Premises of the Lean ties, played against this crate (lean/LAWS.md).
use chain_relay::ext::Hash;
use chain_scheme::Shake48;
use commonware_cryptography::Sha256;
use harness::seed::fixed;

/// A string of this length, and the same cut at up to eight places.
fn cut(index: u64, length: usize) -> (Vec<u8>, Vec<usize>) {
    let whole = Vec::from_iter((0..length as u64).map(|i| fixed::<1>("byte", index << 32 | i)[0]));
    let place = |k| u32::from_le_bytes(fixed("place", 8 * index + k)) as usize % (length + 1);
    let mut places = Vec::from_iter((0..index % 9).map(place).chain([0, length]));
    places.sort();
    (whole, places)
}

/// Refine.ChainRelay.Hashes, of: at Shake48 the digest of parts is a function of the joined parts alone.
#[test]
fn law_hashes_of() {
    for (index, length) in (0..).zip((0..420).chain([1_000, 4_096, 70_000])) {
        let (whole, places) = cut(index, length);
        let parts = Vec::from_iter(places.windows(2).map(|at| &whole[at[0]..at[1]]));
        assert_eq!(Shake48::of(&parts), Shake48::of(&[&whole]), "{places:?}");
    }
    assert_eq!(Shake48::of(&[]), Shake48::of(&[&[], &[]]));
}

/// Refine.ChainRelay.Hashes, size: SIZE is the length of each digest, 48 bytes at Shake48 and 32 at SHA-256.
#[test]
fn law_hashes_size() {
    assert_eq!((<Shake48 as Hash>::SIZE, <Sha256 as Hash>::SIZE), (48, 32));
    for length in 0..300 {
        let bytes = cut(0, length).0;
        assert_eq!((Shake48::of(&[&bytes]).len(), Sha256::of(&[&bytes]).len()), (48, 32));
    }
}

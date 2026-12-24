//! Fixed outputs of the maker. It uses exp and log2 only in comparisons, and IEEE 754 fixes the results of its other
//! operations.
#[allow(dead_code)]
mod common;
use glaze::fips::Public;
use glaze::params::Format;
use glaze_centred::Basis;

const REDUCED: &[u8] = include_bytes!("../../../../specs/reference/glaze-centred-reduced.bin");
/// The bytes of a file before v0.
const HEAD: usize = 618_304;

fn key_one() -> Public {
    Public::from_parts(Format::MlDsa65, [1; 32], &[[0; 256]; 6], &[[0; 256]; 6])
}

/// The rows are those of the vectors' file, and runs/files.txt holds the digest of the whole file.
#[test]
fn key_one_gives_the_stored_file() {
    let public = key_one();
    let mut basis = Basis::make(&public, &common::Threads(8)).expect("a basis");
    let file = basis.file(&[1; 32], &common::Threads(8), |_| true).expect("a file");
    assert!(file[..HEAD] == REDUCED[..HEAD]);
    let digest = glaze::centred::digest(&public.rho, &file);
    let line: String = digest[..8].iter().fold("1-crate ".into(), |line, x| format!("{line}{x:02x}"));
    assert!(include_str!("../runs/files.txt").contains(&line), "{line}");
}

/// A polynomial in X^32 as A_00 gives few lengths, and a vector of lower cost lies just over the cut. Under this seed
/// the last of a stream's first 2,048 tries keeps the cut under it.
#[test]
fn all_of_the_first_tries_fix_the_cut() {
    let (mut public, mut seed) = (key_one(), [1; 32]);
    let a = public.a.rows[0][0];
    public.a.rows[0][0] = core::array::from_fn(|i| a[160 + i / 32]);
    seed[..2].copy_from_slice(&789u16.to_le_bytes());
    let mut basis = Basis::begin(&public, &[0; 32], &common::Threads(8));
    basis.file(&seed, &common::Threads(8), |_| true).expect("a file");
    let sizes = Vec::from_iter(basis.offered()[0].iter().copied().filter(|&y| y != 0).map(|y| y / 14));
    assert_eq!(sizes, [22, 58, 73, 88, 112, 179, 244, 316]);
}

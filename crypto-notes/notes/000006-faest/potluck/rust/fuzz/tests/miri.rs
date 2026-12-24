//! Targets needing no system calls, on a handful of inputs, and the system calls on their own: brief enough for `tools/miri.py`.

use tf_check::{Committee, Shares, Transcript, Vector};
use tf_core::sliced::{self, Wide};
use tf_core::{BitMatrix, Gf128, Prg};
use tf_fuzz::{Input, bits, primitives};

#[global_allocator]
static ALLOCATOR: tf_core::alloc::WipingAllocator = tf_core::alloc::WipingAllocator;

/// Runs `target` on random inputs, in which the bytes from `at` on are `fixed`.
fn run(count: u8, at: usize, fixed: &[u8], target: impl Fn(&mut Input)) {
    for seed in 0..count {
        let mut data = Prg::new([seed; 32]).bytes::<256>();
        data[at..][..fixed.len()].copy_from_slice(fixed);
        target(&mut Input(&data));
    }
}

macro_rules! tests {
    ($($name:ident: $count:literal, $at:literal, $fixed:expr, $target:expr;)*) => {
        $(#[test] fn $name() { run($count, $at, &$fixed, $target); })*
    };
}

tests! {
    transpose: 12, 32, [0], |input| bits::matrices(input, 150);
    long_transpose: 1, 32, [0, 0, 2, 9, 0, 0, 67], |input| bits::matrices(input, 700);
    wide_transpose: 1, 32, [0, 0, 0, 67, 0, 2, 9], |input| bits::matrices(input, 700);
    product: 12, 32, [1], |input| bits::matrices(input, 100);
    wide_product: 1, 32, [1, 0, 0, 9, 0, 0x13, 0xc1, 0, 0, 3], |input| bits::matrices(input, 5100);
    narrow_product: 1, 32, [1, 0, 9, 0, 130, 0, 3], |input| bits::matrices(input, 200);
    lanes: 12, 32, [2], |input| bits::matrices(input, 100);
    reshape: 12, 32, [3], |input| bits::matrices(input, 100);
    bytes: 12, 32, [4], |input| bits::matrices(input, 100);
    windows: 12, 32, [5], |input| bits::matrices(input, 30);
    aes: 4, 0, [], primitives::aes;
    shake128: 3, 0, [], primitives::shake::<168, sha3::Shake128>;
    shake256: 3, 0, [], primitives::shake::<136, sha3::Shake256>;
    gcm: 6, 0, [], primitives::gcm;
    field: 3, 0, [], primitives::field;
    ml_kem: 1, 0, [], primitives::ml_kem;
}

#[test]
fn system_calls() {
    tf_fuzz::system_calls();
}

#[test]
fn vectors() {
    let (matrix, mut copy) = (Prg::new([1; 32]).matrix(3, 700), BitMatrix::zero(3, 700));
    let mut vectors = Vector::zeros(4);
    for index in 0..2 {
        vectors.copy_from_slice(&Vector::load_rows::<4>(&matrix, 0, index));
        Vector::store_rows::<4>(&mut copy, 0, index, vectors[..].try_into().unwrap());
    }
    assert!(copy == matrix && Vector::words(&vectors)[..3] == matrix.row(0)[8..]);
    Vector::words_mut(&mut vectors)[24] = 0x0f01;
    Vector::elements_mut(&mut vectors)[13] = Gf128::new(2);
    let looked_up = vectors[3].lookup(&std::array::from_fn(|i| 16 * i as u8));
    assert_eq!(Vector::elements(&[looked_up])[..3], [0xf010, 0x20, 0].map(Gf128::new));
    tf_net::cheat::point_elements("test", Vector::elements_mut(&mut vectors));
    let wide = (Wide::splat(0b110) & Wide::splat(0b011)).rotate_left(63);
    sliced::windows(1).for_each(|window| window.store(&mut copy, [wide; 3]));
    assert_eq!(copy.row(2)[0], 1);
}

/// A committee of one, whose shares are the values themselves.
struct Alone(Prg);

impl Committee for Alone {
    fn random(&mut self, count: usize) -> tf_net::Result<Shares> {
        self.toss(count).map(|values| vec![values])
    }

    fn toss(&mut self, count: usize) -> tf_net::Result<Vec<Gf128>> {
        Ok((0..count).map(|_| self.0.gf128()).collect())
    }

    fn reshare(&mut self, additive: Vec<Gf128>) -> tf_net::Result<Shares> {
        Ok(vec![additive])
    }

    fn open(&mut self, mut shares: Shares) -> tf_net::Result<Vec<Gf128>> {
        Ok(shares.remove(0))
    }
}

#[test]
fn check_of_products() {
    let mut transcript = Transcript::default();
    transcript.add(&tf_check::gates::product::GATE, 100);
    tf_check::verify(&mut Alone(Prg::new([1; 32])), vec![transcript]).unwrap();
}

#[test]
fn a_second_mapping() {
    assert_eq!([vec![0u8; 1 << 19], vec![0; 1 << 20]].map(|block| block[99]), [0, 0]);
}

#[test]
fn allocations_in_threads() {
    std::thread::scope(|scope| {
        (0..3).for_each(|_| drop(scope.spawn(|| run(4, 0, &[12], bits::allocations))))
    });
}

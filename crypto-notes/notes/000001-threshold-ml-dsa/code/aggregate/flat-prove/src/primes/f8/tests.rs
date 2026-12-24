//! Tests that the eight-lane arithmetic over `F` agrees with the scalar arithmetic on eight equal lanes.
use super::*;

/// A SplitMix64 generator of test values, seeded by its state.
struct Random(u64);
impl Random {
    fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ self.0 >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ z >> 31
    }
}
#[test]
fn lanes_equal_the_scalar_field() {
    let mut r = Random(3);
    for round in 0..100 {
        let mut draw =
            || F(std::array::from_fn(|_| if round == 0 { Q - 1 } else { (r.word() % Q as u64) as u32 }));
        let (a, b) = (draw(), draw());
        let (x, y) = (F8::splat(a), F8::splat(b));
        assert_eq!(x.mul(y).canon().to_array(), [a * b; 8]);
        assert_eq!(x.mul_mat(&Mat::new(b)).canon().to_array(), [a * b; 8]);
        assert_eq!(x.hsum(), a.scale(8))
    }
}

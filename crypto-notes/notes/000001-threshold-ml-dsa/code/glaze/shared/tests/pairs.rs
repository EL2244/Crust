//! The rotation passes over two words of its stream exactly when the first is below 2^28.
use pingo::latent::rotation::{CHUNK, Pairs, Rotation, Source};

/// The words of a list, last first, and then those of a fixed stream.
struct Led(Vec<u64>, u64);

impl Source for Led {
    fn fill(&mut self, out: &mut [u64; CHUNK]) {
        for word in out {
            *word = self.0.pop().unwrap_or_else(|| {
                // The step of SplitMix64 and the multiplier of degski64.
                self.1 = self.1.wrapping_add(0x9e37_79b9_7f4a_7c15);
                let x = (self.1 ^ self.1 >> 32).wrapping_mul(0xd6e8_feb8_6659_fd93);
                x ^ x >> 32
            });
        }
    }
}

/// The first vector of a rotation. Its first entry holds the norm too.
fn first(lead: Vec<u64>) -> Vec<i64> {
    Rotation::read(&mut Pairs::new(Led(lead, 1))).reflection(0).to_vec()
}

#[test]
fn two_words_give_a_pair_from_2_28_on() {
    let plain = first(vec![]);
    for below in [0, (1 << 28) - 1] {
        assert_eq!(first(vec![7 << 60, below]), plain, "{below}");
    }
    assert_eq!(first(vec![7 << 60, 0, 1, (1 << 28) - 1]), plain);
    assert_eq!(first(vec![7 << 60, 1 << 28])[3..], plain[1..plain.len() - 2]);
}

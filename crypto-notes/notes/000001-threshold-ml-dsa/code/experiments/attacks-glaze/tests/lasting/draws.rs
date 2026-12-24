//! The draws of the cheater: those of the crate, but for one bit in the root of its first tree of transfers toward
//! party 0.
use attacks_glaze::lasting::VICTIM;
#[allow(unused_imports)]
pub use real::draws::{mod_p, near};

pub struct Draws(real::draws::Draws);

impl core::ops::Deref for Draws {
    type Target = real::draws::Draws;

    fn deref(&self) -> &real::draws::Draws {
        &self.0
    }
}

impl Draws {
    pub fn new(secret: &[u8; 64], sid: &[u8; 64]) -> Draws {
        Draws(real::draws::Draws::new(secret, sid))
    }

    pub fn bytes(&self, name: &str, number: usize, out: &mut [u8]) {
        self.0.bytes(name, number, out);
        out[0] ^= (name == "run-root" && number == VICTIM) as u8;
    }
}

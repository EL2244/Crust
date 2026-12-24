//! The prover's side of the transcript: the engine's writer, with reads and draws over `F` and `F'`.
//! It mirrors the verifier's `ReadF`, `ChalF`, `ReadF'` and `ChalF'` of moraine-flat.md, section 2.
#[cfg(not(feature = "gf128"))]
use aggregate_hash::Class;
use engine::boolean::field::E as EngineE;
use flat_verify::e::E;
use flat_verify::fp::Fp;
use flat_verify::fq::F;
#[cfg(not(feature = "gf128"))]
use flat_verify::pins::Pin;
#[cfg(not(feature = "gf128"))]
use flat_verify::transcript::DIGEST;
#[cfg(not(feature = "gf128"))]
use flat_verify::transcript::STRINGS;

/// The prover's transcript, which writes proof words and draws the same challenges as the verifier.
pub use engine::boolean::transcript::Prover as Writer;

// A node of the engine's trees must hold a whole digest of `HW` words.
#[cfg(not(feature = "gf128"))]
const _: () =
    assert!(DIGEST <= engine::boolean::merkle::DIG, "the engine's trees hold fewer words than a digest has");
/// The level word for the pin's system byte and digest width, which the engine's transcript and trees take.
#[cfg(not(feature = "gf128"))]
pub fn level(pin: &Pin) -> u32 {
    Class { number: pin.byte, digest_words: DIGEST as u8 }.level_under(STRINGS)
}
/// Returns a transcript keyed by `st`, which the statement's words give at the pin's level.
#[cfg(not(feature = "gf128"))]
pub fn keyed(pin: &Pin, statement: &[u64]) -> Writer {
    Writer::keyed(level(pin).into(), statement)
}
/// Returns the same element of `E` in the engine's type.
pub fn to_engine(x: E) -> EngineE {
    EngineE(x.0)
}
/// Returns the same element of `E` in the verifier's type.
pub fn from_engine(x: EngineE) -> E {
    E(x.0)
}
/// The writer's counterparts of the reads and draws of `flat_verify::transcript::Reader` over `F` and `F'`.
pub trait Primes {
    /// Writes an element of `F` as the proof words that `ReadF` reads.
    fn write_f(&mut self, x: F);
    /// Writes an element of `F'` as the proof words that `ReadF'` reads, one word a coordinate.
    fn write_fp(&mut self, x: Fp);
    /// Draws an element of `F` as `ChalF` does, one word a coordinate.
    fn draw_f(&mut self) -> F;
    /// Draws an element of `F'` as `ChalF'` does, one word a coordinate.
    fn draw_fp(&mut self) -> Fp;
}
impl Primes for Writer {
    fn write_f(&mut self, x: F) {
        self.write_words(&x.to_words())
    }
    fn write_fp(&mut self, x: Fp) {
        self.write_words(&x.0)
    }
    fn draw_f(&mut self) -> F {
        F::from_draw(&core::array::from_fn(|_| self.draw_word()))
    }
    fn draw_fp(&mut self) -> Fp {
        Fp::from_words(&core::array::from_fn(|_| self.draw_word()))
    }
}

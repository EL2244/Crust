//! Products in the field of 192 bits: an accumulator of unreduced products, and one product.
//! They serve the table rounds (moraine-flat.md, section 5, step 9).
use engine::boolean::simd::Acc8;
use engine::boolean::simd::E8;

/// A sum of products that is not yet reduced.
#[derive(Clone, Copy)]
pub struct Acc(Acc8);
impl Acc {
    /// Returns an empty sum.
    #[inline(always)]
    pub fn new() -> Self {
        Self(Acc8::new())
    }
    /// Adds the product of `a` and `b` to the sum, without reducing it.
    #[inline(always)]
    pub fn add(&mut self, a: E8, b: E8) {
        self.0.add_prod(a, b)
    }
    /// Reduces the sum once and returns it as a field element.
    #[inline(always)]
    pub fn reduce(self) -> E8 {
        self.0.reduce()
    }
}
/// Returns the reduced product of `a` and `b`.
#[inline(always)]
pub fn mul(a: E8, b: E8) -> E8 {
    a.mul(b)
}

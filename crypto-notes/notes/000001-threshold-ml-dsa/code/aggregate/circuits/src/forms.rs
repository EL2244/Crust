//! The circuits of the aggregates, and the inner verifier that they run. A form is one kind of aggregate: two
//! layers of proofs (moraine-two-layer.md), the tree of middle proofs (moraine-tree.md), the form near
//! category 3 (two-layer-variants.md, section 2) and the form for unregistered keys (unregistered-keys.md).
//! Each form's module holds its outer statement, its circuit and the builder of its systems, and the others
//! hold what the forms share.

#[cfg(not(feature = "module"))]
pub mod any_keys;
pub mod boolean_half;
pub mod common;
#[cfg(test)]
mod free_words;
pub mod inner;
#[cfg(not(feature = "module"))]
pub mod inner_any_keys;
#[cfg(not(feature = "module"))]
pub mod level3;
pub mod messages;
pub mod systems;
#[cfg(test)]
mod tests;
#[cfg(not(feature = "module"))]
pub mod tree;
pub mod two_layer;

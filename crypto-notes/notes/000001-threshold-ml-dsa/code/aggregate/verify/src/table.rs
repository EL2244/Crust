//! Term lists and their evaluators (outer proof, sections 6 and 8).

pub(crate) mod accumulator;
pub(crate) mod decode;
pub(crate) mod eval;
pub(crate) mod own;
pub(crate) mod plain;
pub(crate) mod regroup;
pub(crate) mod terms;

#[cfg(test)]
pub(crate) mod tests;

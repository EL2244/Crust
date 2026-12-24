//! Pools and signing on dealt stores. Each refusal stands beside a twin that passes.
#[allow(dead_code)]
mod common;

#[path = "cases/blocks.rs"]
mod blocks;
#[path = "cases/calls.rs"]
mod calls;
#[path = "cases/chain.rs"]
mod chain;
#[path = "cases/meaning.rs"]
mod meaning;
#[path = "cases/pools.rs"]
mod pools;

/// Benchmarks name the source of their key, so a row that lists its sets must not deal in the place of key generation.
#[test]
fn a_row_with_no_groups_takes_no_generated_key() {
    use common::keys::{Signing, Source};
    let (kind, seeds) = (glaze_joined::form::Form::PLAIN, harness::seed::Seeds::Fixed("source"));
    let sets = |source| std::panic::catch_unwind(|| Signing::new(207, kind, source, seeds).sets.len()).ok();
    assert_eq!((sets(Source::Quick), sets(Source::Generated)), (Some(1), None));
}

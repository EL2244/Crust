//! Pools and signing on dealt stores. Most refusals stand beside a twin that passes, in both kinds of proof.
#[allow(dead_code)]
mod common;

#[path = "cases/blocks.rs"]
mod blocks;
#[path = "cases/calls.rs"]
mod calls;
#[path = "cases/meaning.rs"]
mod meaning;
#[path = "cases/parts.rs"]
mod parts;
#[path = "cases/pools.rs"]
mod pools;
#[path = "cases/same.rs"]
mod same;

use glaze_joined::form::Form as Kind;

/// Runs a case in both kinds.
fn both(case: impl Fn(Kind)) {
    case(Kind::PLAIN);
    case(Kind::TOSSED);
}

/// Benchmarks name the source of their key, so a row that lists its sets must not deal in the place of key generation.
#[test]
fn a_row_with_no_groups_takes_no_generated_key() {
    use common::keys::{Signing, Source};
    let (kind, seeds) = (glaze_joined::form::Form::PLAIN, harness::seed::Seeds::Fixed("source"));
    let sets = |source| std::panic::catch_unwind(|| Signing::new(207, kind, source, seeds).sets.len()).ok();
    assert_eq!((sets(Source::Quick), sets(Source::Generated)), (Some(1), None));
}

/// A benchmark on a disk leaves no store behind, so it can run again under the same path.
#[test]
fn the_folders_of_a_key_go_with_it() {
    let path = harness::seed::folder("glaze-lasting-folders");
    let folders = common::keys::Folders::under(Some(path.clone()), 0);
    let own = folders.at(1).expect("a folder");
    drop(common::host::Disk::folder(&own, [0; 2]).expect("a disk"));
    assert!(own.join("counts").exists());
    drop(folders);
    assert!(!own.exists());
    std::fs::remove_dir(path).expect("an empty folder");
}

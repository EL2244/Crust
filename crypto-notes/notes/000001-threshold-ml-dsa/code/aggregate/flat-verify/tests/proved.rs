//! The translators read the default build of this crate, and the constant tells it from the other builds.
include!("kit/name.rs");
use std::path::Path;

/// The lines under a folder that name the translators' flag, debug assertions, overflow checks or the feature default.
/// The translators set these otherwise than cargo does.
fn flagged(folder: &Path) -> Vec<String> {
    let each = std::fs::read_dir(folder).unwrap().map(|entry| entry.unwrap().path());
    let lines = |file: &Path| {
        let named = |w: &str| w == "lean" || w.starts_with("debug_assert") || w == "overflow_checks";
        let words = |l: &str| l.split(|c: char| !c.is_alphanumeric() && c != '_').any(named);
        let text = std::fs::read_to_string(file).unwrap();
        text.lines().filter(|l| words(l) || l.contains("\"default\"")).map(String::from).collect()
    };
    each.flat_map(|path| if path.is_dir() { flagged(&path) } else { lines(&path) }).collect()
}
#[test]
fn the_source_has_one_form_for_compiler_and_translator() {
    assert_eq!(flagged(Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../flat-verify/src"))), [""; 0])
}
#[test]
fn the_constant_follows_the_features() {
    #[cfg(feature = "gf128")]
    let below = aggregate_verify::CLMUL_BUILD || aggregate_verify::VECTOR_BUILD;
    #[cfg(not(feature = "gf128"))]
    let below = false;
    assert_eq!(flat_verify::PROVED_BUILD, !(below || cfg!(any(feature = "threads", feature = "vector"))))
}

//! An attack on the yardsticks, played against that crate. The play is the file in tests/.

/// Prints what a play gave, on a line that begins with "play: ". A test expects `wanted` of the crates as they are
/// built. Under PLAY_REPORT, which tools/variants.py sets with and without a change, it expects nothing.
pub fn played(name: &str, gave: &str, wanted: &str) {
    println!("play: {name}: {gave}");
    if std::env::var_os("PLAY_REPORT").is_none() {
        assert_eq!(gave, wanted, "{name}");
    }
}

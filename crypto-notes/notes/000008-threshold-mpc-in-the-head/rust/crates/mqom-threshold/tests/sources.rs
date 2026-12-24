//! The checksum that `build.rs` computes.

#[expect(dead_code)]
#[path = "../build.rs"]
mod build;

#[test]
fn the_checksum_covers_all_crates() {
    for needed in ["mqom/src", "mqom-threshold/src", "mqom-cli/src"] {
        assert!(build::sources().any(|path| path.ends_with(needed)), "{needed}");
    }
}

fn files(path: std::path::PathBuf) -> Vec<std::path::PathBuf> {
    let Ok(entries) = path.read_dir() else { return vec![path] };
    entries.flat_map(|entry| files(entry.unwrap().path())).collect()
}

#[test]
fn the_checksum_is_fnv_1a_of_the_files_in_order() {
    let mut paths: Vec<_> = build::sources().flat_map(files).collect();
    let manifest = paths.pop().unwrap();
    paths.sort();
    let bytes = paths.into_iter().chain([manifest]).flat_map(|path| std::fs::read(path).unwrap());
    let sum = bytes.fold(0xcbf29ce484222325, |sum, byte| (sum ^ u64::from(byte)).wrapping_mul(0x100000001b3));
    assert_eq!(format!("{sum:016x}"), mqom_threshold::SOURCES[0]);
}

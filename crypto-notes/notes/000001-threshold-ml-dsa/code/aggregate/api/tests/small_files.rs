//! The small files Kw and clear_at of the inner proof, made again by the circuit crates: the unregistered form has the
//! vk and the digests that specs/aggregate-pinned-values.md prints, and the ring build has the files of the module build.
use aggregate_prove_ring::lattice::inner::system::InnerSystem;
use sha2::{Digest, Sha256};

const PAGE: &str = include_str!("../../../../specs/aggregate-pinned-values.md");

/// Kw of half 0, Kw of half 1 and clear_at, as files of little-endian words.
fn files(s: &InnerSystem) -> [Vec<u8>; 3] {
    let bytes = |w: Vec<u64>| w.into_iter().flat_map(u64::to_le_bytes).collect::<Vec<_>>();
    let kw = |h: usize| bytes(s.konsts[h].iter().flat_map(|x| [x.0 as u64, x.1]).collect());
    [kw(0), kw(1), bytes(s.clear_at.iter().map(|&x| x as u64).collect())]
}

/// The rest of the line with this head in the section on unregistered keys.
fn printed(head: &str) -> &'static str {
    let section = PAGE.split("## 4. Unregistered keys").nth(1).unwrap();
    section.lines().find_map(|l| l.strip_prefix(head)).unwrap().trim()
}

#[test]
fn unregistered_keys_have_the_printed_values() {
    for nu in [6, 8, 10] {
        let s = InnerSystem::any(nu);
        let vk = s.setup.vk.iter().map(|w| format!("{w:016x}")).collect::<Vec<_>>().join(" ");
        assert_eq!(vk, printed(&format!("vk, nu = {nu} ")));
        for (name, file) in ["Kw 0", "Kw 1", "clear_at"].into_iter().zip(files(&s)) {
            let digest = Sha256::digest(&file).iter().map(|b| format!("{b:02x}")).collect::<String>();
            assert_eq!(digest, printed(&format!("nu = {nu}, {name} ")), "nu = {nu}, {name}")
        }
    }
}

#[test]
fn the_ring_build_has_the_files_of_the_module_build() {
    for nu in [8, 10, 12] {
        for (name, file) in ["kw0", "kw1", "clear-at"].into_iter().zip(files(&InnerSystem::registered(nu))) {
            let path = aggregate_vectors::folder().join(format!("two-layer/{name}-{nu}.dat"));
            assert!(file == std::fs::read(path).unwrap(), "{name}-{nu}")
        }
    }
}

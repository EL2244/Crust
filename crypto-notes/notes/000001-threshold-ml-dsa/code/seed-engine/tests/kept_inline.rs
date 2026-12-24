//! The build inlines the load of blocks in the library for AES (the trait Calls in src/ext.rs). The test reads the
//! names of functions in its own program. It counts under --release, where check.sh runs it too.
#![cfg(all(target_arch = "x86_64", target_os = "linux"))]
mod common;

use common::programs::Products;
use common::{dealt, honest, parties, terms};
use harness::Meter;
use harness::seed::Seeds;

/// Whether the name of one function holds these words in this order.
fn named(program: &[u8], words: &[&str]) -> bool {
    program.split(|b| *b == 0).filter(|name| name.starts_with(b"_R")).any(|mut name| {
        words.iter().all(|word| match name.windows(word.len()).position(|at| at == word.as_bytes()) {
            Some(at) => {
                name = &name[at + word.len()..];
                true
            }
            None => false,
        })
    })
}

#[test]
fn the_load_of_blocks_is_inlined() {
    let (terms, seeds) = (terms(3, 1), Seeds::Fixed("inlined"));
    let gates = Products::new(&terms, parties(1, 3, 3), 64, 2).unwrap();
    honest(&mut Meter::new(3), &dealt(&terms, seeds), &gates, seeds, 0).unwrap();
    let program = std::fs::read(std::env::current_exe().unwrap()).unwrap();
    // A build for a processor with VAES may inline the cipher itself.
    let shown = cfg!(target_feature = "vaes") || named(&program, &["x86_vaes512", "encrypt", "Pour"]);
    assert!(shown, "the names show the cipher on 512 bits");
    assert!(!named(&program, &["hybrid_array", "m512i", "try_from_fn"]));
}

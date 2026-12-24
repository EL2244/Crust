//! Attacks on Nunatak and, under the feature cores, on Nunatak on cores, played against their crates
//! at the sizes of ML-DSA-65.
//!
//! Honest parties are the crates' own. For Nunatak a [group::Host] is a Party with its caller's source of seeds and its
//! clock. A corrupt signer or dealer is an [insider::Insider], which holds its own share and keeps no rule, and [wire]
//! and [runs] serve a corrupt party of a key generation. The plays are the files of tests/. Each ends in a line from
//! [report], and [judge] tests what the adversary gained.
#![forbid(unsafe_code)]

pub mod bounds;
#[cfg(feature = "cores")]
pub mod cores;
pub mod dealing;
pub mod fit;
pub mod frame;
pub mod group;
pub mod hosts;
pub mod ideal;
pub mod insider;
pub mod judge;
pub mod linear;
#[path = "../../../nunatak/tests/common/links.rs"]
pub mod links;
pub mod pair_keys;
pub mod ring;
pub mod runs;
pub mod slabs;
pub mod tops;
pub mod turns;
pub mod wire;

/// Prints the outcome of a play. Unless PLAY_REPORT is set, it must be the outcome on the crate as it is built.
pub fn report(play: &str, outcome: &str, as_built: &str) {
    println!("play: {play}: {outcome}");
    if std::env::var_os("PLAY_REPORT").is_none() {
        assert_eq!(outcome, as_built, "{play}");
    }
}

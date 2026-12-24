//! Attacks on majority Moulin, played against its crate through public calls.
//!
//! The module world holds the machines. Their keys, shares and memory are private to it. A play touches an honest
//! machine by messages, by approvals, by a call that names an event (such as a corruption, a known source, a copy, a fault, a write to
//! a disk or a slip of the host), or by a judge that answers yes, no or a count. The module desk is the coordinator,
//! which is the adversary's. In printed outcomes places count from 0, complaints and findings name indices from 1, and reply 0 is
//! the task or the request.
#![forbid(unsafe_code)]
#![allow(clippy::result_large_err, clippy::large_enum_variant, clippy::type_complexity)]

pub mod algebra;
pub mod desk;
pub mod world;

pub use resets::NEVER;

/// Prints the outcome of a play. As a test it must be the outcome on the crates as they are built. The script
/// tools/variants.py sets PLAY_REPORT in both of its runs, and compares the printed lines itself.
pub fn play(name: &str, outcome: impl AsRef<str>, as_built: &str) {
    println!("play: {name}: {}", outcome.as_ref());
    if std::env::var_os("PLAY_REPORT").is_none() {
        assert_eq!(outcome.as_ref(), as_built, "{name}");
    }
}

/// The message M' of FIPS 204 under the empty context.
pub fn framed(message: &[u8]) -> Vec<u8> {
    [&[0, 0], message].concat()
}

/// A call on each item, side by side.
pub fn each<A: Send, B: Send>(items: impl IntoIterator<Item = A>, call: impl Fn(A) -> B + Sync) -> Vec<B> {
    std::thread::scope(|s| {
        let running = Vec::from_iter(items.into_iter().map(|x| s.spawn(|| call(x))));
        running.into_iter().map(|t| t.join().unwrap()).collect()
    })
}

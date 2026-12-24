//! Randomness on a machine whose generator repeats, as it can after a snapshot is resumed.

use std::cell::RefCell;
use std::time::Duration;
use tf_core::{Prg, prg::os_random};

const SNAPSHOT: [u8; 32] = [1; 32];

thread_local! {
    static ENTROPY: RefCell<Prg> = RefCell::new(Prg::new(SNAPSHOT));
    static DRAWN: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

/// Takes the place of the system's generator in this file.
#[unsafe(no_mangle)]
unsafe extern "C" fn getentropy(buffer: *mut u8, length: usize) -> i32 {
    // SAFETY: the caller passes a writable buffer of this length.
    let buffer = unsafe { std::slice::from_raw_parts_mut(buffer, length) };
    ENTROPY.with_borrow_mut(|entropy| entropy.fill(buffer));
    DRAWN.with_borrow_mut(|drawn| drawn.extend_from_slice(buffer));
    0
}

/// The first draw after a resume, and what the system's generator gave for it.
fn resume() -> ([u8; 600], Vec<u8>) {
    std::thread::sleep(Duration::from_millis(20));
    ENTROPY.set(Prg::new(SNAPSHOT));
    (os_random(), DRAWN.take())
}

#[test]
fn no_part_of_a_draw_repeats() {
    let [(first, given), (second, given_again)] = [resume(), resume()];
    assert!(!given.is_empty() && given == given_again);
    assert!(first.chunks(8).zip(second.chunks(8)).all(|(a, b)| a != b));
}

/// Some draws are sent to peers, as nonces, where another run would use the same bytes as a secret.
#[test]
fn a_draw_does_not_show_the_generators_output() {
    let (draw, given) = resume();
    assert!(given.len() > draw.len(), "the pad needs a key of its own");
    assert!(draw.chunks(8).all(|part| given.windows(8).all(|output| output != part)));
}

#[test]
fn a_draw_is_the_generators_output_plus_a_keyed_hash_of_the_time() {
    let now = || std::time::UNIX_EPOCH.elapsed().unwrap().as_nanos();
    let (before, draw, after) = (now(), os_random::<16>(), now());
    let given = DRAWN.take();
    let (bytes, key) = given.split_at(16);
    let pad: Vec<_> = draw.iter().zip(bytes).map(|(draw, byte)| draw ^ byte).collect();
    let hash = |time: u128| tf_core::shake::tagged_hash("tf-core draw", &[key, &time.to_le_bytes()]);
    assert!(key.len() == 32 && (before..=after).any(|time| hash(time).bytes::<16>() == *pad));
}

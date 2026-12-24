//! KiB of stack that each call reaches at ML-DSA-87. A call runs on a stack filled with a pattern, and the deepest
//! byte that has changed gives the figure. The last line is a control: a call that holds 256 KiB.
//! Run: cargo run --release -p mldsa --example stack
#![allow(unsafe_code)]
use mldsa::{Set, SigningKey};
use std::hint::black_box;

const DEPTH: usize = 2 << 20;
const PATTERN: u8 = 0xa5;

#[inline(never)]
fn fill() {
    let mut room = [PATTERN; DEPTH];
    black_box(&mut room);
}

/// The KiB below this frame that the call has written, rounded up.
#[inline(never)]
fn reach(name: &str, call: &mut dyn FnMut()) -> usize {
    let here = 0u8;
    let top = black_box(&raw const here) as usize;
    fill();
    call();
    // SAFETY: fill has touched these bytes, which lie in this thread's stack below the frame.
    let kept = |below: &usize| unsafe { ((top - below) as *const u8).read_volatile() } == PATTERN;
    let deepest = (0..DEPTH - 4096).rev().find(|below| !kept(below)).unwrap_or(0);
    println!("{name} {}", deepest.div_ceil(1024));
    deepest
}

#[inline(never)]
fn hold() {
    let mut room = [0u8; 256 << 10];
    black_box(&mut room);
}

fn main() {
    let work = || {
        let set = Set::MlDsa87;
        let (mut pk, mut sk, mut sig) =
            (vec![0; set.pk_len()], vec![0; set.sk_len()], vec![0; set.sig_len()]);
        reach("keygen", &mut || assert!(mldsa::keygen(set, &[1; 32], &mut pk, &mut sk)));
        reach("sign", &mut || assert!(mldsa::sign(set, &sk, b"", b"m", &[0; 32], &mut sig)));
        reach("verify", &mut || assert!(mldsa::verify(set, &pk, b"", b"m", &sig)));
        let key = Box::new(SigningKey::expand(set, &sk).unwrap());
        reach("SigningKey::sign", &mut || assert!(key.sign(b"", b"m", &[0; 32], &mut sig)));
        assert!((256 << 10..260 << 10).contains(&reach("control", &mut hold)));
    };
    std::thread::Builder::new().stack_size(16 << 20).spawn(work).unwrap().join().unwrap();
}

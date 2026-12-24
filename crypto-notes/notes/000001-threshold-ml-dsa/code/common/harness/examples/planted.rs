//! A control of ct.sh: a party and the coordinator each leave a secret in a dead frame, and both must be listed whole.
//! The party then frees a block, which must not cover the frame.
use harness::{Meter, Phase};

#[inline(never)]
fn leave() {
    std::hint::black_box(&mut ct::secret([7u8; 256]));
}

fn main() {
    let mut meter = Meter::new(1);
    meter.begin(Phase::Online);
    meter.local(&[0], &mut [()], |_, _| {
        let block = std::hint::black_box(Box::new([1u8; 64]));
        leave();
        drop(block);
    });
    meter.coordinator(leave);
}

//! Checks a published object of each form, then the same object under another message.
#[path = "../tests/common/mod.rs"]
mod common;

fn main() {
    common::tables();
    for v in (0..8).map(common::vector) {
        let start = std::time::Instant::now();
        let signers = v.verifier.verify(&v.message, &v.object).expect("it verifies");
        let (took, bytes) = (start.elapsed(), v.object.len());
        let refusal = v.verifier.verify(b"\0\0another message", &v.object).unwrap_err();
        println!(
            "{:?}: {bytes} bytes show {} signers in {took:.0?}; another message: {refusal:?}",
            v.kind,
            signers.len()
        );
    }
}

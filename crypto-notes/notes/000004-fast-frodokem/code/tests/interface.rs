//! The small parts of the public interface: conversions, messages and the report of a lesser processor.

use fastfrodo::ct::Choice;
use fastfrodo::error::BadKeyError;
use fastfrodo::error::OpaqueError;
use fastfrodo::secret::SecretBytes;

#[test]
fn secret_bytes_keep_what_they_are_made_from() {
    assert_eq!(SecretBytes::from([1, 2, 3]).expose(), &[1, 2, 3]);
}

#[test]
fn messages_name_the_fault_and_no_secret() {
    let rejected = BadKeyError::new("length");
    assert_eq!(rejected.reason(), "length");
    assert_eq!(rejected.to_string(), "fastfrodo: bad key: length");
    assert_eq!(OpaqueError.to_string(), "fastfrodo: operation failed");
    assert_eq!(format!("{:?}", Choice::from_bool(true)), "Choice(<secret>)");
}

#[test]
#[ignore = "for a processor below the build's floor, such as Cortex-A72 under QEMU"]
fn a_lesser_processor_is_reported() {
    let error = fastfrodo::cpu::try_init().expect_err("a missing feature");
    assert!(error.to_string().starts_with("fastfrodo: unsupported CPU: "));
}

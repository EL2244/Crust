//! Small kernels for the units of work in which the scripts of calc/ count time. examples/times.rs times them.
pub mod keccak;
pub mod prime;
pub mod small;
#[cfg(target_arch = "x86_64")]
#[allow(unsafe_code)]
pub mod wide;

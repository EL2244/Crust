//! Runs a program with speculative store bypass disabled, on Linux. Use: ssbd PROGRAM [ARGUMENT...]

#[cfg(target_os = "linux")]
fn main() {
    use rustix::process::{SpeculationFeature, SpeculationFeatureControl, control_speculative_feature};
    use std::os::unix::process::CommandExt;
    // The setting passes to the program that replaces this one, and to its threads.
    control_speculative_feature(
        SpeculationFeature::SpeculativeStoreBypass,
        SpeculationFeatureControl::DISABLE,
    )
    .expect("the kernel refuses the setting");
    let mut words = std::env::args_os().skip(1);
    let error = std::process::Command::new(words.next().expect("a program")).args(words).exec();
    panic!("{error}");
}

#[cfg(not(target_os = "linux"))]
fn main() {
    panic!("this program needs Linux");
}

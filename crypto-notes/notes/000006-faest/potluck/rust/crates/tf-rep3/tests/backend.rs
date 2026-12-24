//! The common backend test suite, at each security level.

use tf_mpc::Security;
use tf_mpc::testing::Backend;
use tf_rep3::{DEFAULT_TRANSCRIPT_LIMIT, Rep3};

fn backend(security: Security, transcript_limit: usize) -> Backend {
    Backend::new(3, 1, move |net| {
        let mut abb = Rep3::new(net, security)?;
        abb.set_transcript_limit(transcript_limit);
        Ok(abb)
    })
}

fn malicious() -> Backend {
    backend(Security::Malicious128, DEFAULT_TRANSCRIPT_LIMIT)
}

#[test]
fn honest_runs() {
    for backend in [malicious(), backend(Security::SemiHonest, 0)] {
        backend.conformance();
        backend.privacy();
    }
}

#[test]
fn honest_runs_with_early_checks() {
    backend(Security::Malicious128, 0).conformance();
}

#[test]
fn wire_faults() {
    malicious().wire_faults();
}

#[test]
fn insider_faults() {
    malicious().insider_faults();
}

#[test]
fn selective_failure() {
    malicious().selective_failure();
}

#[test]
fn masked_products() {
    for transcript_limit in [DEFAULT_TRANSCRIPT_LIMIT, 0] {
        backend(Security::Malicious128, transcript_limit).masked_products(3);
    }
}

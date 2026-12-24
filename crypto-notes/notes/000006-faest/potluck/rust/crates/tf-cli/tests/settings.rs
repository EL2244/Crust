//! Honest parties whose backends differ in any setting must stop before they use a secret, whatever the
//! deployment compares. They could otherwise use the same randomness for different things.

use faest::{EM_128F, Scheme, Variant};
use tf_mpc::{Abb, Security};
use tf_net::{Error, Net, Result, memory};
use tf_rep3::Rep3;
use tf_shamir::{Shamir, Tuning};
use tf_threshold::keygen;

const AGREEMENT: &str = "agreement on the session";

/// Runs a key generation among three parties and expects all to stop, at least one of them at `check`.
/// The second argument of `start` is 1 at one party and 0 at the others.
fn stops_at<B: Abb>(check: &str, start: impl Fn(Net, usize) -> Result<B> + Sync) {
    let errors = memory::run(3, |net| {
        let odd = usize::from(net.me() == 1);
        let scheme = Scheme { params: EM_128F, variant: Variant::Prime };
        start(net, odd).and_then(|mut abb| keygen::generate(&mut abb, scheme, 2)).map(drop).unwrap_err()
    });
    assert!(
        errors.iter().any(|error| matches!(error, Error::Abort(failed) if *failed == check)),
        "{errors:?}"
    );
}

#[test]
fn the_backends_compare_their_settings() {
    let levels = [Security::Malicious128, Security::SemiHonest];
    stops_at(AGREEMENT, |net, odd| Rep3::new(net, levels[odd]));
    stops_at(AGREEMENT, |net, odd| Shamir::new(net, levels[odd]));
    let usual = Tuning::new(3);
    for other in [Tuning { direct_bytes: 1 << 20, ..usual }, Tuning { record_bytes: 0, ..usual }] {
        stops_at(AGREEMENT, |net, odd| Shamir::with_tuning(net, levels[0], [usual, other][odd]));
    }
}

#[test]
fn every_backend_has_its_name() {
    use tf_cli::Backend::{self, Rep3, Shamir};
    use tf_shamir::Randomness::{Dealt, Seeded};
    let parsed =
        ["rep3", "shamir", "shamir:seeded", "shamir:dealt", "other"].map(|name| name.parse::<Backend>().ok());
    assert_eq!(
        parsed,
        [Some(Rep3), Some(Shamir(None)), Some(Shamir(Some(Seeded))), Some(Shamir(Some(Dealt))), None]
    );
}

#[test]
fn the_defaults_follow_the_size_of_the_committee() {
    use tf_cli::Backend::{self, Rep3, Shamir};
    use tf_shamir::Randomness::{Dealt, Seeded};
    assert_eq!([3, 4].map(Backend::for_committee), [Rep3, Shamir(None)]);
    assert_eq!([9, 10].map(|parties| Tuning::new(parties).randomness), [Seeded, Dealt]);
}

#[test]
fn the_configured_source_of_masks_is_used() {
    let name = |backend: &str| {
        let backend: tf_cli::Backend = backend.parse().unwrap();
        memory::run(3, |net| backend.start(net, Security::SemiHonest).unwrap().net().name())[0]
    };
    assert!(name("shamir") == name("shamir:seeded") && name("shamir") != name("shamir:dealt"));
}

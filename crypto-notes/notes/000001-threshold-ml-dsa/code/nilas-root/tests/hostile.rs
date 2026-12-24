//! Altered messages cause no panic, and no credential for another key.
mod common;

use common::nilas_run::World;
use common::{Format, NOW, Root, Single, validates};
use harness::Meter;
use harness::hostile::{Watch, campaign};
use mldsa::Set;
use nilas_root::plain;

#[global_allocator]
static WATCH: Watch = Watch;

#[test]
fn the_approver_refuses_or_bears_each_change() {
    campaign(
        || Meter::new(1),
        |meter, seeds| -> Result<(), String> {
            let mut world = World::new(Set::MlDsa65, 2, 3, seeds);
            let live = world.keygen(&mut Meter::new(3), &[0, 2]).unwrap();
            let mut root = Single::new(meter, &world.list, 0, seeds);
            let credential = root.certify(meter, Format::Plain, &live.certificate, &live.certificate)?;
            let key =
                plain::check(Set::MlDsa65, &root.public_key(), &credential).map_err(|e| format!("{e:?}"))?;
            assert_eq!(key.pk, live.key.public_key());
            Ok(())
        },
    )
    .assert_clean();
}

#[test]
fn the_same_holds_for_certificates() {
    campaign(
        || Meter::new(1),
        |meter, seeds| -> Result<(), String> {
            let (mut world, mut apart) = (World::new(Set::MlDsa65, 2, 3, seeds), Meter::new(3));
            let mut live = world.keygen(&mut apart, &[0, 2]).unwrap();
            let signature = world.sign(&mut apart, &mut live, b"", b"m").unwrap();
            let mut root = Single::new(meter, &world.list, 0, seeds);
            let certificate = root.certify(meter, Format::X509, &live.certificate, &live.certificate)?;
            let pk = live.key.public_key();
            assert!(certificate.windows(pk.len()).any(|w| w == pk), "a certificate for another key");
            let good = validates(&root.public_key(), &certificate, NOW, b"m", &signature);
            if good { Ok(()) } else { Err("refused".into()) }
        },
    )
    .assert_clean();
}

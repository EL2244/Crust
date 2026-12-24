//! Altered headers and objects cause no panic, and none is accepted.
include!("kit/name.rs");
mod kit;

use flat_verify::Serial;
use harness::hostile::{Watch, campaign};
use harness::{Meter, To};
use kit::*;

#[global_allocator]
static WATCH: Watch = Watch;

#[test]
fn altered_objects_are_refused() {
    for v in SETS.into_iter().filter(|set| set.2 == 64).map(published) {
        let report = campaign(
            || Meter::new(1),
            |meter, _| {
                let mut take = |bytes: &[u8]| {
                    let got =
                        meter.deliver(&[0], &mut [()], To::All(bytes), |_, _, b| Ok::<_, ()>(b.to_vec()));
                    got.into_iter().next().unwrap().map_err(|e| format!("{e:?}"))
                };
                let verdict = match &v.verifier {
                    #[cfg(not(feature = "gf128"))]
                    Verifier::Registered { id, header } => {
                        let header = take(header)?;
                        flat_verify::registered::verify(id, &header, &v.message, &take(&v.object)?, &Serial)
                    }
                    #[cfg(not(feature = "gf192"))]
                    held => held.check(&v.message, &take(&v.object)?, &Serial),
                };
                verdict.map_err(|e| format!("{e:?}"))
            },
        );
        report.assert_clean();
        assert!(report.borne.is_empty(), "{:?}", report.borne)
    }
}

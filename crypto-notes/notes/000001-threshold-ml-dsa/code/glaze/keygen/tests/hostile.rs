//! Altered messages of key generation cause no panic, no two keys are certified in one run, and a run that ends gives
//! keys that sign.
#[allow(dead_code)]
mod common;

use glaze_keygen::Alone;
use harness::Meter;
use harness::hostile::{Watch, campaign};

#[global_allocator]
static WATCH: Watch = Watch;

#[test]
fn each_change_is_refused_or_borne() {
    for sets in [&[0b11111, 0b1111100][..], &[]] {
        let list = common::list(&[1, 101], sets);
        let run = |meter: &mut Meter, seeds| {
            let made = common::generate(meter, &list, seeds, 0, &Alone)?;
            let mut group = std::sync::Arc::into_inner(made.record.group(101, None).unwrap()).unwrap();
            *group.parts().per_block = 2;
            let keys = made.keys(101, &[2, 3, 4, 5, 6], &Alone).expect("a listed set");
            common::sign_quickly(&group.into(), keys, 6, seeds).expect("signed");
            Ok::<(), String>(())
        };
        campaign(|| Meter::new(7), run).assert_clean();
    }
}

//! Altered messages in key generation.
mod common;

use common::{forms, keys};
use harness::meter::{Meter, Phase};
use harness::seed::Seeds;
use seed_engine::keys::Long;
use std::collections::BTreeMap;
use std::sync::Mutex;

#[global_allocator]
static WATCH: harness::hostile::Watch = harness::hostile::Watch;

/// The first call takes no input, so a change of the empty message to it is borne. A holder that passes stores the
/// share of the honest run, which comes first.
#[test]
fn only_the_empty_first_message_may_change() {
    for p in [forms(2, 3, 1, 2), forms(3, 4, 1, 2)].concat() {
        let n = p.cores.n;
        let (set_up, record) = keys::set_up_for(&p, Long::Aes, Seeds::Fixed("hostile"));
        let honest = Mutex::new(BTreeMap::new());
        let run = |m: &mut Meter, seeds: Seeds| {
            m.begin(Phase::Keygen);
            let own = (&set_up[..], &record.restarted());
            let ends = keys::generate_on(m, &vec![p; n], own, seeds, 0, 0, &mut |_, _, _| {})?;
            for share in ends.iter().flatten() {
                let (name, bytes) = ((seeds.get::<8>("name", 0, 0), share.me()), share.encode());
                let first = honest.lock().unwrap().entry(name).or_insert(bytes.clone()).clone();
                assert!(bytes == first);
            }
            ends.into_iter().collect::<Result<Vec<_>, _>>()
        };
        let report = harness::hostile::campaign(|| Meter::new(n), run);
        report.assert_clean();
        let first = |line: &String| line.contains("step: 0, party") && line.contains("from_party: false");
        assert!(report.borne.iter().all(first));
    }
}

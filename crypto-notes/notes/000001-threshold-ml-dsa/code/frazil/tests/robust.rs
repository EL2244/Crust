//! Each build reads a key of the robust form. Parties, coordinators and key generation at a holder refuse it.
mod common;

use common::{keys, listed, schedule};
use frazil::Abort::Order;
use frazil::key::{GROUP_BYTES, Share};
use frazil::keygen::Keygen;
use frazil::profile::{Form, Profile};
use frazil::{Coordinator, Party};
use harness::meter::{Meter, Phase};
use harness::seed::Seeds;
use seed_engine::hash;
use seed_engine::keys::Long;

#[test]
fn parties_coordinators_and_key_generation_refuse_the_robust_form() {
    let (p, mut m) = (Profile::row(Form::Three, 3, 4, 1).unwrap(), Meter::new(4));
    let on = listed(&p, Long::Aes, Seeds::Run(1));
    m.begin(Phase::Keygen);
    let stored = keys::generate(&mut m, &p, &on, Seeds::Run(1)).unwrap()[0].encode();
    for (first, want) in [(3, None), (4, Some(Order))] {
        // The same vectors under this profile, bound to the keys as a writer of the store binds them.
        let (mut b, at) = (stored.to_vec(), GROUP_BYTES + 33);
        b[0] = first;
        let digest = hash::digest("frazil/keys", &[&b[..at], &b[at + 64..], &on.0[0].encode()]);
        b[at..at + 64].copy_from_slice(&digest);
        let share = Share::decode(&b).unwrap();
        let group = share.group().clone();
        assert!(group.profile.valid() && group.profile.firm == (first == 4) && share.fits(&on.0[0]));
        let refused = [
            Party::new(share, keys::again(&on.0[0])).err(),
            Coordinator::new(&group, &on.0[0].terms, schedule(&p)).err(),
            Keygen::new(&group.profile, &on.0[0], &on.1, &[1; 64]).err(),
        ];
        assert_eq!(refused, [want; 3]);
    }
}

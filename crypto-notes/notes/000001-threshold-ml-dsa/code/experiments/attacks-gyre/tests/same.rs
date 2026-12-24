//! With no switch on, both copies send the bytes of the crate.
extern crate plain as gyre;
#[path = "../../../gyre/examples/support/net.rs"]
mod net;

use attacks_gyre::{self as copy, variant};
use harness::Meter;
use harness::seed::Seeds;

/// The digest of all messages of a key generation, signatures in both forms beside a false part, and a resharing.
macro_rules! transcript {
    ($form:path, $kind:path, $net:path) => {{
        use $form as Form;
        use $kind as Kind;
        use $net as host;
        let mut out = Vec::new();
        for form in [Form::Short, Form::Wide] {
            let (mut meter, mut net) =
                (Meter::new(5).with_transcript(), host::Net::new(5, Seeds::Fixed("same")));
            let mut group = net.group(&[0, 1, 2, 3], 3, 1);
            group.form = form;
            let sharing = net.keygen(&mut meter, &mut group).unwrap();
            net.parties[1].cheat = Some(|_, _, mut answer| {
                answer[1..].iter_mut().take(1).for_each(|byte| *byte ^= 1);
                Some(answer)
            });
            let task = host::Net::task(&group, Kind::Sign, Some(&sharing), 4, 2);
            net.sign_many(&mut meter, &mut group, &task, 1).unwrap();
            let mut next = net.group(&[1, 2, 3, 4], 3, 1);
            net.parties[1].cheat = None;
            assert!(net.reshare(&mut meter, &mut group, &mut next, &sharing).unwrap().1);
            out.push(meter.transcript());
        }
        out
    }};
}

#[test]
fn the_copies_send_the_bytes_of_the_crate() {
    let crates = transcript!(gyre::Form, gyre::Kind, net);
    assert_eq!(crates, transcript!(copy::Form, copy::Kind, copy::net));
    assert_eq!(crates, transcript!(variant::Form, variant::Kind, variant::net));
}

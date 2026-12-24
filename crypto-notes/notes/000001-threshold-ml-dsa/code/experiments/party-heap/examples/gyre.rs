//! Gyre: one batch, on short masks and with band opening. Arguments: T, N, the members that the batch leaves out (0)
//! and those that fall silent after they have dealt (0).
extern crate party_heap as harness;
#[path = "../../../gyre/examples/support/net.rs"]
mod net;

use gyre::circuit::Form;
use gyre::task::Kind;
use harness::heap::{self, Owner};
use harness::seed::Seeds;
use harness::{Meter, number, stock};
use net::Net;

fn main() {
    let (t, n, out, silent) = (number(1, 3), number(2, 4), number(3, 0), number(4, 0));
    for (name, form) in [("short masks", Form::Short), ("band opening", Form::Wide)] {
        let (mut meter, mut net) = (Meter::new(n), Net::new(n, Seeds::Run(0)));
        let mut group = net.group(&Vec::from_iter(0..n), t, ((t - 1) / 2).min(n - t));
        group.form = form;
        let sharing = net.keygen(&mut meter, &mut group).unwrap();
        let task = Net::task(&group, Kind::Sign, Some(&sharing), 32, 1);
        group.book.silent[..out].fill(true);
        meter.tamper(move |hop, message| {
            (hop.party >= silent || hop.step < 2 || !hop.from_party).then_some(message)
        });
        heap::start();
        let mut batch = net.prepare(&mut meter, &mut group, &task).unwrap();
        println!("{t} of {n}, {name}, a batch of 32, {out} left out, {silent} silent");
        println!("  fullest member: {}", heap::fullest(0..n));
        println!("  coordinator: {}", heap::of(Owner::Coordinator));
        let signature = net.sign(&mut meter, &mut group, &mut batch, b"m").expect("an attempt signs");
        stock::assert_verifies(sharing.key.encoded(), b"", b"m", &signature);
        assert_eq!(net.failed, 0);
    }
}

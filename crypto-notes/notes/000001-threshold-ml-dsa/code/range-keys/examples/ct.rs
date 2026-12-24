//! The run for ct.sh: the demo, and the paths on secrets that it leaves out.
#[path = "demo.rs"]
mod demo;
use demo::common::{attempt, committee, evil, keygen, sign};
use harness::seed::Seeds;
use harness::{Meter, Phase};
use range_keys::Shape;
use std::cell::Cell;
use std::rc::Rc;

const SHAPE: Shape = Shape { nonces: 4, spare_nonces: 1, spare_keys: 1 };

/// Dealer 1 sends party 7 an item whose scores fail, and dealer 2 one with a fill bit set. Party 6 is shown a dealing of
/// dealer 10 that differs from its seal. The identity keys sign outside the crate.
fn complaints() {
    let mut c = committee(10, Seeds::Fixed("complaints"));
    c.outside = true;
    let (c, mut meter) = (Rc::new(c), Meter::new(10));
    let (own, mut asks) = (c.clone(), [Vec::new(), Vec::new()]);
    meter.tamper(move |hop, mut bytes| {
        if hop.step == 2 && !hop.from_party && hop.party < 2 {
            asks[hop.party] = bytes.clone();
        }
        if hop.step == 2 && hop.from_party && hop.party < 2 {
            let (i, sid) = (hop.party + 1, evil::sid(&own, SHAPE, &evil::lives(&own)));
            let change = [evil::first_value, evil::fill_bit][hop.party];
            bytes = evil::deal_with(
                &own,
                SHAPE,
                sid,
                &evil::once(&own, i),
                i,
                &asks[i - 1],
                1,
                |_| (),
                7,
                change,
            );
            ct::open_slice(&bytes);
        }
        if hop.step == 3 && !hop.from_party && hop.party == 5 {
            *bytes.last_mut().unwrap() ^= 1;
        }
        Some(bytes)
    });
    let mut made = keygen(&mut meter, &c, SHAPE, 0).unwrap();
    assert_eq!(made.named, [1, 2]);
    sign(&mut Meter::new(10), &c, &mut made, b"block").unwrap();
}

/// Party 1 is shown a changed request in one round after the first, of key generation or of signing. It refuses this
/// request, or in key generation the next one.
fn refusals() {
    for step in 1..12 {
        let (c, mut meter, replied) = (committee(4, Seeds::Fresh), Meter::new(4), Rc::new(Cell::new(false)));
        let seen = replied.clone();
        meter.tamper(move |hop, mut bytes| {
            let at = hop.step + if hop.phase == Phase::Online { 9 } else { 0 };
            if at == step && !hop.from_party && hop.party == 0 {
                bytes.iter_mut().skip(5).step_by(29).for_each(|x| *x ^= 1);
            }
            seen.set(seen.get() || at == step && hop.from_party && hop.party == 0);
            Some(bytes)
        });
        let mut made = keygen(&mut meter, &c, SHAPE, 0).unwrap();
        if step >= 9 {
            meter.begin(Phase::Online);
            attempt(&mut meter, &c, &mut made, b"block").unwrap();
        }
        assert!(if step < 9 { made.signers[0].is_none() } else { !replied.get() });
    }
}

fn main() {
    demo::main();
    complaints();
    refusals();
}

//! A deal at 13 of 19, where the secrets of a party are longer than the record.
mod common;
use common::groups::{Committee, hand_out};
use harness::seed::Seeds;
use rime_earned::Row;
use rime_earned::groups::{Deal, load};

#[test]
fn a_party_takes_and_loads_a_larger_deal() {
    let c = Committee::new(&Row::find(13).unwrap(), Seeds::Fixed("dealt"), 1);
    let deal = Deal::new(&c.dealer, &c.description, &c.asks(1), &[2; 64]).unwrap();
    let dealt = hand_out(deal, 19, 4).unwrap();
    let taken = c.receiver(18, 1).0.take(&dealt.parcels[18], &[3; 32]).map_err(|e| e.why()).unwrap();
    assert!(taken.string().len() > 2 * dealt.record.len() + 32);
    assert!(load(&c.description, &dealt.kid, 18, taken.string(), &[3; 32]).is_ok());
}

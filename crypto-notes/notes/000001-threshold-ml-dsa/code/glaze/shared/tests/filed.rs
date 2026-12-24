//! What the disk of a party says: the did that its lasting seed serves, and the kid and number of a string.
#[path = "common/tape.rs"]
mod tape;

use pingo::bound::Form;
use pingo::{Abort, bound, keygen, params};
use tape::Tape;

const REFUSED: Option<Abort> = Some(Abort::Refused);

/// Two files change places: those of two runs on one description, and those of two parties.
#[test]
fn a_load_takes_the_filed_key_and_party_alone() {
    for form in [None, Some(Form::Bound), Some(Form::Late)] {
        let one = Tape::new(params::row(5, 5, 3).unwrap(), form, 0);
        let two = Tape::new(one.row, form, one.fresh + 1);
        let load = |t: &Tape, kid, party, i| t.load((&kid, party), i, |s| (s.group().kid, s.party()));
        assert!(one.description == two.description && one.kid() != two.kid());
        assert_eq!(load(&two, two.kid(), 0, 0), Ok((two.kid(), 0)));
        assert_eq!(load(&two, one.kid(), 0, 0).err(), REFUSED);
        assert_eq!(load(&one, one.kid(), 1, 1), Ok((one.kid(), 1)));
        for (party, i) in [(0, 1), (1, 0), (1 + 256, 1), (1 + 65_536, 1)] {
            assert_eq!(load(&one, one.kid(), party, i).err(), REFUSED);
        }
        for at in [0, 63] {
            let mut other = one.kid();
            other[at] ^= 1;
            assert_eq!(load(&one, other, 0, 0).err(), REFUSED);
        }
    }
}

/// One seed is listed in three descriptions.
#[test]
fn a_seed_starts_on_the_description_that_it_serves_alone() {
    let row = params::row(5, 5, 3).unwrap();
    let keys: Vec<_> = (0..5).map(|i| keygen::enrol(&[i; 64])).collect();
    let of = |form| bound::describe(form, &row, &keys).unwrap();
    let all = [keygen::describe(&row, &keys).unwrap(), of(Form::Bound), of(Form::Late)];
    let start = |served: &[u8; 64], on: usize| match on {
        0 => keygen::KeyGen::start(&[2; 64], served, 2, &all[on], &[1; 64]).err(),
        _ => bound::KeyGen::start(&[2; 64], served, 2, &all[on], &[7; 32], &[1; 64]).err(),
    };
    for on in 0..3 {
        for first in 0..3 {
            assert_eq!(start(&keygen::digest(&all[first]), on), if first == on { None } else { REFUSED });
        }
        for at in [0, 63] {
            let mut other = keygen::digest(&all[on]);
            other[at] ^= 1;
            assert_eq!(start(&other, on), REFUSED);
        }
    }
}

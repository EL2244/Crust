//! Which error two refusals give.
use sylvanite_core::params::REF_LEN;
use sylvanite_pw::fail::Error;
use sylvanite_pw::host::{Host, Shape};
use sylvanite_pw::stretch::Stretch;
use sylvanite_pw::{refs, session};

struct Unused;
impl Host for Unused {
    type Key = ();
    type State = ();
    type Secret = ();
    fn rand(&mut self, _: usize) -> Result<Vec<u8>, Error> { unreachable!() }
    fn hard(&mut self, _: Stretch, _: &[u8], _: &[u8]) -> Result<Vec<u8>, Error> { unreachable!() }
    fn shape(&self, _: &[u8]) -> Option<Shape> { unreachable!() }
    fn blind(&mut self, _: &(), _: &[u8], _: &[u8]) -> Option<(Vec<u8>, ())> { unreachable!() }
    fn finalize(&mut self, _: (), _: &[u8]) -> Option<Vec<u8>> { unreachable!() }
    fn evaluate(&mut self, _: &(), _: &[u8], _: &[u8]) -> Option<Vec<u8>> { unreachable!() }
}

#[test]
fn a_used_session_is_malformed() {
    assert_eq!(session::finalize(&mut Unused, vec![None], &[]).err(), Some(Error::Malformed));
}

#[test]
fn a_key_stored_under_other_parameters_is_unknown() {
    let mut b = refs::stored(&[4; REF_LEN], b"short").unwrap();
    assert!(refs::unstore(&b).is_ok());
    b[1 + REF_LEN] ^= 1;
    assert_eq!(refs::unstore(&b).err(), Some(Error::UnknownKey));
}

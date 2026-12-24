//! Each end refuses a changed signature, a changed confirmation and a malformed point, and names the reason.
use chain_handshake::{
    Draw, Identity, Refusal, composite::CT, dial_end, dial_start, forms::Stock, listen_end, listen_start,
};
use mldsa::Set::MlDsa65;

/// The reasons of both ends when one bit is turned at these places of the SynAck and of the Ack.
fn run(in_syn_ack: Option<usize>, in_ack: Option<usize>) -> Result<(), Refusal> {
    let party = |i| Stock::new(MlDsa65, &[i; 32], true).unwrap();
    let draw = |i| Draw { entropy: [i; 32].into(), hedge: [i + 1; 32].into(), time: 0 };
    let (dialer, listener) = (party(1), party(2));
    let (dialing, syn) = dial_start(b"test", &listener.name(), draw(3));
    let (waiting, mut syn_ack) = listen_start(&listener, b"test", &dialer.name(), &syn, draw(5))?;
    if let Some(place) = in_syn_ack {
        syn_ack[place] ^= 1;
    }
    let (mut ack, key) = dial_end(&dialer, dialing, &syn_ack)?;
    if let Some(place) = in_ack {
        ack[place] ^= 1;
    }
    assert_eq!(listen_end(&listener, waiting, &ack)?.bytes(), key.bytes());
    Ok(())
}

#[test]
fn a_changed_signature_or_confirmation_is_refused() {
    let len = MlDsa65.pk_len() + MlDsa65.sig_len();
    assert_eq!(run(None, None), Ok(()));
    assert_eq!(run(Some(CT + len - 100), None), Err(Refusal::Signature));
    assert_eq!(run(Some(CT + len), None), Err(Refusal::Confirmation));
    assert_eq!(run(None, Some(len - 100)), Err(Refusal::Signature));
    assert_eq!(run(None, Some(len)), Err(Refusal::Confirmation));
}

#[test]
fn a_point_off_the_curve_is_refused() {
    let party = |i| Stock::new(MlDsa65, &[i; 32], true).unwrap();
    let draw = |i| Draw { entropy: [i; 32].into(), hedge: [i + 1; 32].into(), time: 0 };
    let (dialer, listener) = (party(1), party(2));
    let start = || dial_start(b"test", &listener.name(), draw(3));
    let answer = |syn: &[u8]| listen_start(&listener, b"test", &dialer.name(), syn, draw(5)).map(|out| out.1);
    let mut syn = start().1;
    let syn_ack = answer(&syn).unwrap();
    // The signature is tested first, so the listener signs the changed ciphertext.
    assert_eq!(run(Some(CT - 1), None), Err(Refusal::Signature));
    for (place, expected) in [(CT - 1, Refusal::Ciphertext), (0, Refusal::Confirmation)] {
        let mut ct = syn_ack[..CT].to_vec();
        ct[place] ^= 1;
        let body = [&listener.name()[..], &dialer.name(), &syn, &ct].concat();
        let signature = listener.sign(b"testpq-links/listener", &body);
        let signed = [&ct, &signature, &syn_ack[syn_ack.len() - 32..]].concat();
        assert_eq!(dial_end(&dialer, start().0, &signed).err(), Some(expected));
    }
    *syn.last_mut().unwrap() ^= 1;
    assert_eq!(answer(&syn), Err(Refusal::EncapsulationKey));
}

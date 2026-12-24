//! A dialer and a listener with ML-DSA-65 identities run the four steps and hold one key.
use chain_handshake::{self as handshake, Draw, Identity, forms::Stock};
use harness::{Meter, Phase, To, meter::all, seed::Seeds};
use mldsa::Set::MlDsa65;

const SPACE: &[u8] = b"demo";

/// One handshake, in which the meter's coordinator is the network. Party 0 dials and party 1 listens.
pub fn run(meter: &mut Meter, seeds: Seeds) -> Result<(), String> {
    let party = |i| Stock::new(MlDsa65, &seeds.get("identity", i, 0), true).unwrap();
    let draw = |i| Draw {
        entropy: seeds.get("entropy", i, 0).into(),
        hedge: seeds.get("hedge", i, 0).into(),
        time: 0,
    };
    let (d, l) = (party(0), party(1));
    let text = |refusal| format!("{refusal:?}");
    meter.begin(Phase::Online);

    let start = |_, (), _: &[u8]| {
        let (state, syn) = handshake::dial_start(SPACE, &l.name(), draw(0));
        Ok::<_, handshake::Refusal>((state, syn))
    };
    let (dialer, syn) =
        all(meter.round_by_value(&[0], vec![()], To::All(&[]), start)).map_err(text)?.remove(0);
    let answer = |_, (), syn: &[u8]| handshake::listen_start(&l, SPACE, &d.name(), syn, draw(1));
    let (listener, syn_ack) =
        all(meter.round_by_value(&[1], vec![()], To::All(&syn), answer)).map_err(text)?.remove(0);
    let end = |_, state, syn_ack: &[u8]| handshake::dial_end(&d, state, syn_ack).map(|(ack, key)| (key, ack));
    let (key, ack) =
        all(meter.round_by_value(&[0], vec![dialer], To::All(&syn_ack), end)).map_err(text)?.remove(0);
    let accept = |_, state, ack: &[u8]| handshake::listen_end(&l, state, ack);
    let other =
        all(meter.deliver_by_value(&[1], vec![listener], To::All(&ack), accept)).map_err(text)?.remove(0);
    assert!(ct::open(*key.bytes()) == ct::open(*other.bytes()), "both sides accepted with different keys");
    Ok(())
}

fn main() {
    run(&mut Meter::new(2), Seeds::Fresh).unwrap();
    println!("Dialer and listener hold the same key.");
}

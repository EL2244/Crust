//! Altered messages, the Hello among them, cause no panic and never two keys, under each kind of identity.
use chain_links::{
    Hybrid,
    handshake::{self, Draw, Identity, Refusal},
    identity::{NamedKey, PrivateKey},
};
use commonware_cryptography::{Signer, ed25519};
use harness::{
    Meter, Phase, To,
    hostile::{Watch, campaign},
    meter::all,
    seed::Seeds,
};

#[global_allocator]
static WATCH: Watch = Watch;

const SPACE: &[u8] = b"hostile";

fn run<S: Signer>(meter: &mut Meter, seeds: Seeds) -> Result<(), String> {
    let (d, l) = (Hybrid::new(S::from_seed(1)), Hybrid::new(S::from_seed(2)));
    let draw = |i| Draw { entropy: seeds.get("entropy", i, 0).into(), hedge: [0; 32].into(), time: 0 };
    let text = |refusal| format!("{refusal:?}");
    meter.begin(Phase::Online);

    let hello = |_, (), _: &[u8]| Ok::<_, Refusal>(((), d.name()));
    let ((), name) = all(meter.round_by_value(&[0], vec![()], To::All(&[]), hello)).map_err(text)?.remove(0);
    let start = |_, (), _: &[u8]| Ok::<_, Refusal>(handshake::dial_start(SPACE, &l.name(), draw(0)));
    let (dialer, syn) =
        all(meter.round_by_value(&[0], vec![()], To::All(&[]), start)).map_err(text)?.remove(0);
    let answer = |_, (), syn: &[u8]| handshake::listen_start(&l, SPACE, &name, syn, draw(1));
    let (listener, syn_ack) =
        all(meter.round_by_value(&[1], vec![()], To::All(&syn), answer)).map_err(text)?.remove(0);
    let end = |_, state, syn_ack: &[u8]| handshake::dial_end(&d, state, syn_ack).map(|(ack, key)| (key, ack));
    let (key, ack) =
        all(meter.round_by_value(&[0], vec![dialer], To::All(&syn_ack), end)).map_err(text)?.remove(0);
    let accept = |_, state, ack: &[u8]| handshake::listen_end(&l, state, ack);
    let other =
        all(meter.deliver_by_value(&[1], vec![listener], To::All(&ack), accept)).map_err(text)?.remove(0);
    assert!(key.bytes() == other.bytes() && name == d.name(), "a false key or a false name was accepted");
    Ok(())
}

#[test]
fn each_change_is_refused_or_borne() {
    campaign(|| Meter::new(2), run::<NamedKey>).assert_clean();
    campaign(|| Meter::new(2), run::<PrivateKey>).assert_clean();
    campaign(|| Meter::new(2), run::<ed25519::PrivateKey>).assert_clean();
}

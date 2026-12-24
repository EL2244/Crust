//! Bytes and processor time of one handshake, beside Commonware's classical one.
use chain_links::{
    Hybrid,
    handshake::{self, Draw, Identity, composite},
    identity::{MlDsa44, MlDsa65, MlDsa87, NamedKey, PrivateKey},
};
use commonware_codec::{DecodeExt, Encode, FixedSize};
use commonware_cryptography::{
    Signer, Verifier, ed25519,
    handshake::sake::{self, Context, Version},
};
use commonware_utils::sys_rng;
use harness::{
    bench::{self, Row, Setting},
    seed::Seeds,
};
use std::time::Instant;

const SPACE: &[u8] = b"bench";
const DESIGN: &str = "hybrid-handshake";

/// Seconds that the dialer and the listener have spent, and bytes that they have sent.
#[derive(Default)]
struct Cost {
    seconds: [f64; 2],
    bytes: [usize; 2],
}

impl Cost {
    fn timed<T>(&mut self, side: usize, step: impl FnOnce() -> T) -> T {
        let start = Instant::now();
        let out = step();
        self.seconds[side] += start.elapsed().as_secs_f64();
        out
    }
}

fn hybrid<S: Signer>(d: &Hybrid<S>, l: &Hybrid<S>, time: u64, cost: &mut Cost) {
    let draw = || Draw { entropy: Seeds::Run(0).get("entropy", 0, 0).into(), hedge: [0; 32].into(), time };
    let (name_d, name_l) = (d.name(), l.name());
    let (dialer, syn) = cost.timed(0, || handshake::dial_start(SPACE, &name_l, draw()));
    let (listener, syn_ack) =
        cost.timed(1, || handshake::listen_start(l, SPACE, &name_d, &syn, draw())).unwrap();
    let (ack, key) = cost.timed(0, || handshake::dial_end(d, dialer, &syn_ack)).unwrap();
    let other = cost.timed(1, || handshake::listen_end(l, listener, &ack)).unwrap();
    assert_eq!(key.bytes(), other.bytes());
    cost.bytes = [name_d.len() + syn.len() + ack.len(), syn_ack.len()];
}

fn classical<S: Signer>(d: &S, l: &S, cost: &mut Cost) {
    // Each side decodes its peer's key, as in the hybrid handshake.
    let key = |peer: &S| S::PublicKey::decode(peer.public_key().encode()).unwrap();
    let context = |me: &S, peer: &S| Context::new(SPACE, 1, 0..2, me.clone(), key(peer), Version::V1);
    let (dialer, syn) = cost.timed(0, || sake::dial_start(sys_rng(), context(d, l)));
    let sent = S::PublicKey::SIZE + syn.encode().len();
    let (listener, syn_ack) = cost.timed(1, || sake::listen_start(sys_rng(), context(l, d), syn)).unwrap();
    let answered = syn_ack.encode().len();
    let (ack, _) = cost.timed(0, || sake::dial_end(dialer, syn_ack)).unwrap();
    cost.bytes = [sent + ack.encode().len(), answered];
    cost.timed(1, || sake::listen_end(listener, ack)).unwrap();
}

/// Signing time varies with the message, so each sample is the mean of a batch of handshakes.
fn report(setting: &Setting, run: impl Fn(u64, &mut Cost)) {
    let (samples, batch) = if bench::quick() { (3, 5) } else { (31, 64) };
    let sample = |sample| {
        let mut cost = Cost::default();
        (0..batch).for_each(|count| run(sample * batch + count, &mut cost));
        cost
    };
    let costs: Vec<Cost> = (0..samples).map(sample).collect();
    for (side, role) in ["dialer", "listener"].into_iter().enumerate() {
        let times: Vec<_> = costs.iter().map(|cost| (cost.seconds[side], batch)).collect();
        Row::exact(DESIGN, setting, &format!("bytes-{role}"), costs[0].bytes[side], "B").print();
        Row::median(DESIGN, setting, &format!("cpu-{role}"), &times).print();
    }
}

fn rows<S: Signer>(identity: &str) {
    let (d, l) = (S::from_seed(0), S::from_seed(1));
    let setting =
        |exchange| Setting::default().with_text("identity", identity).with_text("exchange", exchange);
    report(&setting("x25519"), |_, cost| classical(&d, &l, cost));
    let (hybrid_d, hybrid_l) = (Hybrid::new(d.clone()), Hybrid::new(l));
    report(&setting("composite"), |time, cost| hybrid(&hybrid_d, &hybrid_l, time, cost));

    let setting = Setting::default().with_text("identity", identity);
    let (name, signature) = (d.public_key(), d.sign(SPACE, b"record"));
    Row::exact("pq-identity", &setting, "name-bytes", S::PublicKey::SIZE, "B").print();
    Row::exact("pq-identity", &setting, "signature-bytes", S::Signature::SIZE, "B").print();
    let verify = || S::PublicKey::decode(name.encode()).unwrap().verify(SPACE, b"record", &signature);
    Row::time("pq-identity", &setting, "verify-time", || assert!(verify())).print();
}

fn main() {
    rows::<ed25519::PrivateKey>("ed25519");
    rows::<NamedKey<MlDsa65>>("ml-dsa-65-named");
    if bench::quick() {
        return;
    }
    rows::<PrivateKey<MlDsa65>>("ml-dsa-65");
    rows::<NamedKey<MlDsa87>>("ml-dsa-87-named");
    rows::<PrivateKey<MlDsa87>>("ml-dsa-87");
    rows::<NamedKey<MlDsa44>>("ml-dsa-44-named");

    let setting = Setting::default();
    let (secret, public) = composite::generate(&[1; 32]);
    let (ciphertext, _) = composite::encapsulate(&public, &[2; 130]).unwrap();
    Row::time("composite", &setting, "cpu-keygen", || composite::generate(&[1; 32]).1).print();
    Row::time("composite", &setting, "cpu-encapsulate", || composite::encapsulate(&public, &[2; 130]))
        .print();
    Row::time("composite", &setting, "cpu-decapsulate", || composite::decapsulate(&secret, &ciphertext))
        .print();
}

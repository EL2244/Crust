//! The crate against a second form, in which the rules stand inside the traits, on random and hostile inputs.
//! It also holds the four calls of the handshake's identity against the plain identity of chain-handshake.
use chain_links::{Hybrid, handshake, identity as lib, links};
use commonware_codec::{Copying, DecodeExt, FixedSize};
use commonware_cryptography::{BatchEntry, BatchVerifier, Recoverable, Signer, Verifier, ed25519};
use commonware_parallel::Sequential;
use commonware_runtime::{Runner as _, Spawner as _, Supervisor as _, deterministic, mocks};
use commonware_stream::{
    Handshake, Upgrader as _,
    utils::codec::{recv_frame, send_frame},
};
use commonware_utils::{Array, test_rng};
use handshake::{Draw, Identity, forms::Stock};
use harness::seed::fixed;
use std::hash::{BuildHasher, BuildHasherDefault, DefaultHasher};
use std::time::Duration;

#[allow(dead_code)]
#[path = "twin/identity.rs"]
mod alt;
#[allow(dead_code)]
#[path = "twin/stream.rs"]
mod alt_stream;

fn decode<T: DecodeExt<()>>(bytes: &[u8]) -> Option<T> {
    T::decode(Copying(bytes)).ok()
}

fn number(label: &str, index: u64) -> usize {
    let bytes: [u8; 32] = fixed(label, index);
    u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]) as usize
}

fn text(label: &str, index: u64) -> Vec<u8> {
    let bytes: [u8; 32] = fixed(label, index);
    bytes.repeat(10)[..number(label, index + 1000) % 300].to_vec()
}

/// The bytes as they are, with one bit changed, cut, made longer, or empty.
fn changed(bytes: &[u8], index: u64) -> Vec<u8> {
    let mut out = bytes.to_vec();
    let at = number("place", index) % bytes.len();
    match index % 6 {
        0 => {}
        1 | 2 => out[at] ^= 1 << (index % 8),
        3 => out.truncate(at),
        4 => out.push(index as u8),
        _ => out.clear(),
    }
    out
}

fn batch<P: BatchVerifier>(items: &[(P, P::Signature)]) -> bool {
    fn entry<P: BatchVerifier>(_: usize, item: &(P, P::Signature)) -> BatchEntry<'_, P> {
        BatchEntry { namespace: b"space", message: b"message", public_key: &item.0, signature: &item.1 }
    }
    P::verify_batch(&mut test_rng(), items, entry, &Sequential)
}

/// All that a signer shows on these inputs.
fn shown<S: commonware_cryptography::PrivateKey + std::fmt::Debug>(index: u64) -> Vec<Vec<u8>>
where
    S::PublicKey: BatchVerifier,
{
    let seed = |i| -> [u8; 32] { fixed("seed", i) };
    let (key, other): (S, S) = (decode(&seed(index)).unwrap(), decode(&seed(index + 100)).unwrap());
    let (space, message) = (text("space", index), text("message", index));
    let (name, signature) = (key.public_key(), key.sign(&space, &message));
    let mut out =
        vec![key.encode().to_vec(), name.to_vec(), signature.to_vec(), format!("{name}").into_bytes()];
    out.push(vec![name.cmp(&other.public_key()) as u8, u8::from(name == other.public_key())]);
    out.push(vec![u8::from(name == name.clone()), u8::from(signature == signature.clone())]);
    out.push(S::from_seed(index).encode().to_vec());
    out.push(format!("{key:?} {name:?} {signature} {signature:?}").into_bytes());
    let hasher = BuildHasherDefault::<DefaultHasher>::default();
    out.push([hasher.hash_one(&name), hasher.hash_one(&signature)].map(u64::to_le_bytes).concat());
    for k in 0..24 {
        let (claimed, given) = (changed(&name, k / 4 + 6 * index), changed(&signature, k + 24 * index));
        let pair = decode::<S::PublicKey>(&claimed).zip(decode::<S::Signature>(&given));
        let verdict = pair.map(|(name, signature)| name.verify(&space, &message, &signature));
        out.push(vec![verdict.map_or(2, u8::from)]);
    }
    let pair = |key: &S, signer: &S| (key.public_key(), signer.sign(b"space", b"message"));
    for set in 0..8 {
        let all = [pair(&key, &key), pair(&key, &other), pair(&other, &other)];
        let some: Vec<_> = (0..3).filter(|i| set >> i & 1 == 1).map(|i| all[i].clone()).collect();
        out.push(vec![u8::from(batch(&some))]);
    }
    out
}

#[test]
fn signers_show_the_same() {
    for index in 0..3 {
        assert_eq!(shown::<lib::PrivateKey>(index), shown::<alt::PrivateKey>(index));
        assert_eq!(shown::<lib::NamedKey>(index), shown::<alt::NamedKey>(index));
        assert_eq!(
            shown::<lib::PrivateKey<lib::MlDsa44>>(index),
            shown::<alt::PrivateKey<alt::MlDsa44>>(index)
        );
        assert_eq!(shown::<lib::NamedKey<lib::MlDsa87>>(index), shown::<alt::NamedKey<alt::MlDsa87>>(index));
    }
    assert_ne!(shown::<lib::NamedKey>(0), shown::<alt::NamedKey>(1), "the control differs");
}

#[test]
fn signers_are_recovered_alike() {
    let signature = lib::NamedKey::<lib::MlDsa65>::from_seed(1).sign(b"space", b"message");
    let mut found = 0;
    for k in 0..60 {
        let given = changed(&signature, k);
        let now = decode::<lib::NamedSignature>(&given).map(|s| s.recover_signer(b"space", b"message"));
        let then = decode::<alt::NamedSignature>(&given).map(|s| s.recover_signer(b"space", b"message"));
        found += usize::from(matches!(now, Some(Some(_))));
        assert_eq!(now.map(|name| name.map(|n| n.to_vec())), then.map(|name| name.map(|n| n.to_vec())));
    }
    assert_eq!(found, 10);
}

/// The reading takes decode as a test of length, and the plain identity of chain-handshake computes the same.
fn reads<S: Signer + From<lib::PrivateKey>>(digest: bool) {
    let seed: [u8; 32] = fixed("seed", 0);
    let hybrid = Hybrid::new(S::from(lib::PrivateKey::new(&seed)));
    let stock = Stock::new(mldsa::Set::MlDsa65, &seed, digest).unwrap();
    assert_eq!((hybrid.name(), hybrid.signature_len()), (stock.name(), stock.signature_len()));
    let mut passed = 0;
    for k in 0..72 {
        let (space, message) = (text("space", k / 24), text("message", k / 24));
        let signature = Identity::sign(&hybrid, &space, &message);
        assert_eq!(signature, stock.sign(&space, &message));
        let (name, given) = (changed(&hybrid.name(), k / 6), changed(&signature, k));
        assert_eq!(decode::<S::PublicKey>(&name).is_some(), name.len() == S::PublicKey::SIZE);
        assert_eq!(decode::<S::Signature>(&given).is_some(), given.len() == S::Signature::SIZE);
        let verdict = hybrid.verify(&name, &space, &message, &given);
        assert_eq!(verdict, stock.verify(&name, &space, &message, &given));
        passed += usize::from(verdict);
    }
    assert_eq!(passed, 2);
}

#[test]
fn the_identity_of_the_handshake_is_its_reading() {
    reads::<lib::PrivateKey>(false);
    reads::<lib::NamedKey>(true);
}

/// What a side sends and how it ends, if the peer has sent all frames but the last, and then an overlong one.
async fn side<H: Handshake<PublicKey: Array>>(
    context: deterministic::Context,
    me: H,
    dials: Option<H::PublicKey>,
    mut frames: Vec<Vec<u8>>,
) -> (Vec<Vec<u8>>, String) {
    // The listener admits about half of all names, among them that of the dialer, which the last frame holds.
    let parity = |name: &[u8]| (name.iter().fold(0, |sum, byte| sum ^ byte) & 0x55).count_ones() & 1;
    let even = frames.pop().map_or(0, |name| parity(&name));
    let ((mut sink, mut sent), (mut peer, mut stream)) = (mocks::Channel::init(), mocks::Channel::init());
    for frame in frames {
        send_frame(&mut peer, frame, u32::MAX).await.unwrap();
    }
    send_frame(&mut peer, vec![0; 1 << 14], u32::MAX).await.unwrap();
    let end = match dials {
        Some(name) => me.dial(context, b"space", name, &mut stream, &mut sink).await.map(|t| t.summarize()),
        None => {
            let admit = |name: H::PublicKey| async move { parity(&name) == even };
            me.listen(context, b"space", admit, &mut stream, &mut sink).await.map(|(_, t)| t.summarize())
        }
    };
    send_frame(&mut sink, Vec::<u8>::new(), u32::MAX).await.unwrap();
    let mut out = Vec::new();
    loop {
        let frame = recv_frame(&mut sent, u32::MAX).await.unwrap().coalesce().as_ref().to_vec();
        if frame.is_empty() {
            return (out, format!("{end:?}"));
        }
        out.push(frame);
    }
}

fn run<H: Handshake<PublicKey: Array>>(
    me: H,
    dials: Option<H::PublicKey>,
    frames: &[Vec<u8>],
) -> (Vec<Vec<u8>>, String) {
    let frames = frames.to_vec();
    deterministic::Runner::timed(Duration::from_secs(10)).start(|context| side(context, me, dials, frames))
}

fn frames_alike<S: Signer>() {
    let (d, l) = (S::from_seed(1), S::from_seed(2));
    let (now, then) = (|key: &S| Hybrid::new(key.clone()), |key: &S| alt_stream::Hybrid::new(key.clone()));
    let draw = || Draw { entropy: [1; 32].into(), hedge: [2; 32].into(), time: 3 };
    let mut ends = std::collections::BTreeSet::new();
    // The runtime repeats its coins and its clock, so a first run shows what the side will send.
    let syn = run(now(&d), Some(l.public_key()), &[]).0.remove(1);
    let (_, syn_ack) = handshake::listen_start(&now(&l), b"space", &d.public_key(), &syn, draw()).unwrap();
    let (state, own) = handshake::dial_start(b"space", &l.public_key(), draw());
    let first = [d.public_key().to_vec(), own, d.public_key().to_vec()];
    let answer = run(now(&l), None, &first).0.remove(0);
    let (ack, _) = handshake::dial_end(&now(&d), state, &answer).unwrap();
    for k in 0..18 {
        let frames = [changed(&syn_ack, k), Vec::new()];
        let dialed = run(now(&d), Some(l.public_key()), &frames);
        assert_eq!(dialed, run(then(&d), Some(l.public_key()), &frames));
        ends.insert(dialed.1);
        for at in 0..3 {
            let mut frames = [first[0].clone(), first[1].clone(), ack.clone(), first[0].clone()];
            frames[at] = changed(&frames[at], k);
            let heard = run(now(&l), None, &frames);
            assert_eq!(heard, run(then(&l), None, &frames));
            ends.insert(heard.1);
        }
    }
    assert!(ends.iter().filter(|end| end.starts_with("Ok")).count() == 2 && ends.len() >= 7, "{ends:?}");
    assert_ne!(run(now(&d), Some(l.public_key()), &[]), run(then(&l), Some(d.public_key()), &[]));
}

#[test]
fn both_sides_send_and_end_alike() {
    frames_alike::<lib::NamedKey>();
    frames_alike::<lib::PrivateKey>();
    frames_alike::<ed25519::PrivateKey>();
}

#[test]
fn a_record_passes_between_the_forms() {
    deterministic::Runner::timed(Duration::from_secs(10)).start(|context| async move {
        let (d, l): (lib::NamedKey, lib::NamedKey) = (Signer::from_seed(1), Signer::from_seed(2));
        let name = l.public_key();
        let ((sink_d, stream_l), (sink_l, stream_d)) = (mocks::Channel::init(), mocks::Channel::init());
        let heard = context.child("listener").spawn(move |context| async move {
            let link = links(l).listen(context, b"space", 1024, |_| async { true }, stream_l, sink_l);
            link.await.unwrap().2.recv().await.unwrap().coalesce()
        });
        let link = alt_stream::links(d).dial(context.child("dialer"), b"space", 1024, name, stream_d, sink_d);
        let (mut sender, _receiver) = link.await.unwrap();
        sender.send(&b"record"[..]).await.unwrap();
        assert_eq!(heard.await.unwrap(), &b"record"[..]);
    });
}

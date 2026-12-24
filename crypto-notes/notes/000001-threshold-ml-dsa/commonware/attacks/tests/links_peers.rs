//! The peer links beside a false name, a source and a clock that repeat, and a known source. Both peers run the calls of
//! chain-handshake and chain-links. The attacker is the network, with the key of an admitted peer in the first play and
//! a stolen identity key in the last. Sources give one byte, clocks stand, channels lie in memory, and L admits all
//! names. The record layer asks for a fresh key, which the repeat takes away.
#![cfg(feature = "links")]
use chain_attacks::played;
use chain_links::handshake::{Draw, Identity, KEY, dial_end, dial_start, hash, listen_end, listen_start};
use chain_links::{Error, Hybrid, identity::NamedKey, links};
use commonware_cryptography::Signer;
use commonware_runtime::{Clock, Runner as _, Sink as _, Stream as _, deterministic, mocks};
use commonware_stream::utils::codec::{recv_frame, send_frame};
use commonware_stream::{Receiver, Sender, Upgrader};
use core::convert::Infallible;
use harness::seed::fixed;
use rand_core::{TryCryptoRng, TryRng};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

const SPACE: &[u8] = b"chain-a";

/// Notes the body that a step asks it to verify, and refuses it.
struct Notes<'a, I>(&'a I, std::cell::RefCell<Vec<Vec<u8>>>);

impl<I: Identity> Identity for Notes<'_, I> {
    fn name(&self) -> Vec<u8> {
        self.0.name()
    }
    fn signature_len(&self) -> usize {
        self.0.signature_len()
    }
    fn sign(&self, namespace: &[u8], message: &[u8]) -> Vec<u8> {
        self.0.sign(namespace, message)
    }
    fn verify(&self, _: &[u8], _: &[u8], message: &[u8], _: &[u8]) -> bool {
        self.1.borrow_mut().push(message.to_vec());
        false
    }
}

/// D dials L. The admitted peer M puts its own name in the Hello, and its own signature beside D's confirmation.
#[test]
fn a_false_name_in_the_hello() {
    let [d, l, m]: [Hybrid<NamedKey>; 3] = [1, 2, 3].map(|seed| Hybrid::new(NamedKey::from_seed(seed)));
    let draw = |k| Draw { entropy: fixed("entropy", k).into(), hedge: fixed("hedge", k).into(), time: 0 };
    let (dialer, syn) = dial_start(SPACE, &l.name(), draw(0));
    let (listener, syn_ack) = listen_start(&l, SPACE, &m.name(), &syn, draw(1)).unwrap();
    let gave = match dial_end(&d, dialer, &syn_ack) {
        Err(why) => format!("D refuses: {why:?}"),
        Ok((ack, key)) => {
            // M forms the body from public bytes. Its own run of the step has another key, which it replaces.
            let notes = Notes(&m, Default::default());
            let (own, other) = dial_start(SPACE, &l.name(), draw(2));
            assert!(dial_end(&notes, own, &syn_ack).is_err());
            let mut body = notes.1.take().remove(0);
            let at = body.windows(other.len()).position(|w| w == other).unwrap();
            body[at..at + syn.len()].copy_from_slice(&syn);
            let signature = m.sign(&[SPACE, b"pq-links/dialer"].concat(), &body);
            let end = listen_end(&l, listener, &[&signature, &ack[ack.len() - KEY..]].concat());
            let shared = end.is_ok_and(|theirs| theirs.bytes() == key.bytes());
            format!("D accepts L; L accepts M under the key of D: {shared}")
        }
    };
    played("M renames the dialer", &gave, "D refuses: Signature");
}

/// A source that gives one byte, and a clock that stands.
#[derive(Clone, Copy)]
struct Stuck(u8, u64);

impl TryRng for Stuck {
    type Error = Infallible;
    fn try_next_u32(&mut self) -> Result<u32, Infallible> {
        Ok(u32::from_le_bytes([self.0; 4]))
    }
    fn try_next_u64(&mut self) -> Result<u64, Infallible> {
        Ok(u64::from_le_bytes([self.0; 8]))
    }
    fn try_fill_bytes(&mut self, out: &mut [u8]) -> Result<(), Infallible> {
        out.fill(self.0);
        Ok(())
    }
}
impl TryCryptoRng for Stuck {}

impl governor::clock::Clock for Stuck {
    type Instant = SystemTime;
    fn now(&self) -> SystemTime {
        self.current()
    }
}
impl governor::clock::ReasonablyRealtime for Stuck {}
impl Clock for Stuck {
    fn current(&self) -> SystemTime {
        UNIX_EPOCH + Duration::from_nanos(self.1)
    }
    fn sleep(&self, _: Duration) -> impl Future<Output = ()> + Send + 'static + use<> {
        core::future::pending()
    }
    fn sleep_until(&self, _: SystemTime) -> impl Future<Output = ()> + Send + 'static + use<> {
        core::future::pending()
    }
}

/// A number below 2^130 - 5, as its bits from 128 on and the lower ones.
type Number = (u8, u128);
const PRIME: Number = (3, u128::MAX - 4);

fn less(a: Number, b: Number) -> Number {
    let (low, borrow) = a.1.overflowing_sub(b.1);
    (a.0 - b.0 - borrow as u8, low)
}

fn plus(a: Number, b: Number) -> Number {
    let (low, carry) = a.1.overflowing_add(b.1);
    let sum = (a.0 + b.0 + carry as u8, low);
    if sum >= PRIME { less(sum, PRIME) } else { sum }
}

/// Double and add, or square and multiply.
fn ladder(one: Number, a: Number, by: Number, join: fn(Number, Number) -> Number) -> Number {
    let bit = |k: u32| if k < 128 { by.1 >> k & 1 == 1 } else { by.0 >> (k - 128) & 1 == 1 };
    (0..130).rev().fold(one, |x, k| if bit(k) { join(join(x, x), a) } else { join(x, x) })
}

fn times(a: Number, b: Number) -> Number {
    ladder((0, 0), a, b, plus)
}

fn power(a: Number, e: Number) -> Number {
    ladder((0, 1), a, e, times)
}

fn word(bytes: &[u8]) -> u128 {
    u128::from_le_bytes(bytes.try_into().unwrap())
}

/// The tag on a third block, from two blocks of 16 bytes with their tags. Under one key (r, s) of Poly1305 a tag is
/// c r^2 + l r + s, for the block c and the block l of lengths.
fn third_tag(one: &[u8], two: &[u8], block: u128) -> Option<u128> {
    let minus = |a, b| plus(a, less(PRIME, b));
    let by = power(minus((1, word(&one[..16])), (1, word(&two[..16]))), less(PRIME, (0, 2)));
    let gap = word(&one[16..]).wrapping_sub(word(&two[16..]));
    let lifts = (0..4).flat_map(|k| {
        [plus((k, 0), (0, gap)), minus((0, gap), ladder((0, 0), (1, 0), (0, k as u128 + 1), plus))]
    });
    let roots = lifts.map(|gap| power(times(gap, by), (0, u128::MAX))).flat_map(|r| [r, less(PRIME, r)]);
    let sum = |c, r| times(plus(times((1, c), r), (1, 16 << 64)), r).1;
    let clamped = |r: &Number| r.0 == 0 && r.1 & !0x0ffffffc_0ffffffc_0ffffffc_0fffffff == 0;
    let fits = |r: &Number| sum(word(&one[..16]), *r).wrapping_sub(sum(word(&two[..16]), *r)) == gap;
    let r = roots.filter(clamped).find(fits)?;
    Some(sum(block, r).wrapping_add(word(&one[16..])).wrapping_sub(sum(word(&one[..16]), r)))
}

async fn frame(from: &mut mocks::Stream) -> Vec<u8> {
    recv_frame(from, u32::MAX).await.unwrap().coalesce().as_ref().to_vec()
}

/// D dials, the network answers, and D sends one message of 16 bytes. It gives the Ack and the record, whose header
/// has 20 bytes.
async fn record(
    d: &NamedKey,
    l: &NamedKey,
    at: Stuck,
    message: &'static [u8; 16],
    answer: impl AsyncFnOnce(Vec<u8>, Vec<u8>) -> Vec<u8>,
) -> Result<(Vec<u8>, Vec<u8>), Error> {
    let ((sink, mut sent), (mut to, stream)) = (mocks::Channel::init(), mocks::Channel::init());
    let dial = links(d.clone()).dial(at, SPACE, 64, l.public_key(), stream, sink);
    let network = async {
        let (hello, syn) = (frame(&mut sent).await, frame(&mut sent).await);
        send_frame(&mut to, answer(hello, syn).await, u32::MAX).await.unwrap();
    };
    let (mut sender, _receiver) = futures::join!(dial, network).0?;
    let ack = frame(&mut sent).await;
    Sender::send(&mut sender, &message[..]).await.unwrap();
    Ok((ack, sent.recv(52).await.unwrap().coalesce().as_ref().to_vec()))
}

/// A link from D to L, whose first record the network keeps back. It gives SynAck, Ack, record and both ends at L.
async fn link(
    d: &NamedKey,
    l: &NamedKey,
    (at, at_l): (Stuck, Stuck),
    message: &'static [u8; 16],
) -> ([Vec<u8>; 3], mocks::Sink, impl Receiver) {
    let ((sink, mut sent), (mut to, stream)) = (mocks::Channel::init(), mocks::Channel::init());
    let listen = links(l.clone()).listen(at_l, SPACE, 64, |_| async { true }, stream, sink);
    let mut syn_ack = Vec::new();
    let network = async {
        let relay = async |hello, syn| {
            send_frame(&mut to, hello, u32::MAX).await.unwrap();
            send_frame(&mut to, syn, u32::MAX).await.unwrap();
            syn_ack = frame(&mut sent).await;
            syn_ack.clone()
        };
        let (ack, record) = record(d, l, at, message, relay).await.unwrap();
        send_frame(&mut to, ack.clone(), u32::MAX).await.unwrap();
        (ack, record)
    };
    let (listened, (ack, record)) = futures::join!(listen, network);
    ([syn_ack, ack, record], to, listened.ok().unwrap().2)
}

/// D sends a secret on a first link, whose record the network keeps back, and dials again. The network replays the
/// answer of L, or lets D reach L. On the second link D sends a message that the network knows. Each message is one
/// block, and the forged record takes the place of the one that was kept back.
async fn again(at: Stuck, replay: bool) -> String {
    let (d, l): (NamedKey, NamedKey) = (NamedKey::from_seed(1), NamedKey::from_seed(2));
    let (secret, known, forged) = (b"a share of a key", b"nothing new here", b"never sent by D.");
    let ([syn_ack, _, first], mut to_l, mut at_l) = link(&d, &l, (Stuck(7, 5), Stuck(9, 5)), secret).await;
    let replayed = if replay { Some(record(&d, &l, at, known, async |_, _| syn_ack).await) } else { None };
    let (how, second) = match replayed {
        Some(Ok((_, record))) => ("D takes the replay".into(), record),
        other => {
            let [_, _, record] = link(&d, &l, (at, Stuck(10, 5)), known).await.0;
            (other.map_or("L answers".into(), |refused| refused.unwrap_err().to_string()), record)
        }
    };
    let stream = word(&second[20..36]) ^ word(known);
    let read = word(&first[20..36]) ^ stream == word(secret);
    let block = stream ^ word(forged);
    let tag = third_tag(&first[20..], &second[20..], block).unwrap_or(word(&first[36..]));
    to_l.send([&first[..20], &block.to_le_bytes(), &tag.to_le_bytes()].concat()).await.unwrap();
    let taken = at_l.recv().await.is_ok_and(|got| got.coalesce().as_ref() == forged);
    format!("{how}; the secret is read: {read}, L takes a forged record: {taken}")
}

#[test]
fn a_source_and_a_clock_that_repeat() {
    deterministic::Runner::timed(Duration::from_secs(10)).start(|_| async move {
        let refused = "handshake refused: Signature";
        for (name, at, replay, how, gain) in [
            ("source, clock and answer repeat", Stuck(7, 5), true, "D takes the replay", true),
            ("the clock moves", Stuck(7, 6), true, refused, false),
            ("the source is fresh", Stuck(8, 5), true, refused, false),
            ("the answer is fresh", Stuck(7, 5), false, "L answers", false),
        ] {
            let wanted = format!("{how}; the secret is read: {gain}, L takes a forged record: {gain}");
            played(name, &again(at, replay).await, &wanted);
        }
    });
}

/// The network records a link. Later it runs the steps of D again on what it knows of D: the bytes of its source, or its
/// identity key, which gives the hedge, or both. It knows the clock. A byte that it is not told stands for 32 unknown
/// bytes. The step forms confirmation and key by one hash of the shared secret, so the judge compares confirmations.
#[test]
fn a_known_source_and_a_later_theft_of_the_key() {
    deterministic::Runner::timed(Duration::from_secs(10)).start(|_| async move {
        let [d, l, other]: [NamedKey; 3] = [1, 2, 3].map(NamedKey::from_seed);
        let [syn_ack, ack, _] = link(&d, &l, (Stuck(7, 5), Stuck(9, 5)), b"a share of a key").await.0;
        for (known, byte, key, wanted) in [
            ("source and identity key", 7, &d, true),
            ("the identity key alone", 0, &d, false),
            ("the source alone", 7, &other, false),
        ] {
            let hedge = hash::hedge(&key.sign(b"pq-links/hedge", &[])).into();
            let draw = Draw { entropy: [byte; 32].into(), hedge, time: 5 };
            let thief = Named(d.public_key().to_vec(), Hybrid::new(key.clone()));
            let again = dial_end(&thief, dial_start(SPACE, &l.public_key(), draw).0, &syn_ack);
            let found = again.is_ok_and(|(again, _)| again[again.len() - KEY..] == ack[ack.len() - KEY..]);
            played(known, &format!("the old key: {found}"), &format!("the old key: {wanted}"));
        }
    });
}

/// A signer under the name of another.
struct Named(Vec<u8>, Hybrid<NamedKey>);

impl Identity for Named {
    fn name(&self) -> Vec<u8> {
        self.0.clone()
    }
    fn signature_len(&self) -> usize {
        self.1.signature_len()
    }
    fn sign(&self, namespace: &[u8], message: &[u8]) -> Vec<u8> {
        Identity::sign(&self.1, namespace, message)
    }
    fn verify(&self, name: &[u8], namespace: &[u8], message: &[u8], signature: &[u8]) -> bool {
        self.1.verify(name, namespace, message, signature)
    }
}

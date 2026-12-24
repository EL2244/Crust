//! Moves on aggregates that the provers make. Stock signers sign, and a log of what they signed judges each verdict.
use aggregate::{
    Header, Id, KeyList, Message, Need, PublicKey, Salt, Signers, any_keys, level3, ring, two_layer,
};
use aggregate_reference::aggregate as second;
use aggregate_reference::oracle::{Key, framed, outer_key, round};
use aggregate_vectors::file;
use aggregate_verify::prover as read;
use attacks_moraine::*;
use core::num::{NonZeroU64, NonZeroUsize};
use field::{E2, E4, Field, eq_table};
use harness::stock::Signer;
use rayon::prelude::*;
use std::ops::Range;

const ANY: Need = Need::AtLeast(NonZeroU64::MIN);
fn threads() -> NonZeroUsize {
    std::thread::available_parallelism().unwrap()
}
fn text(body: &[u8]) -> Vec<u8> {
    [&[0, 0][..], body].concat()
}

/// The signers, and each pair of a key and a message that one of them signed.
struct World {
    signers: Vec<Signer>,
    log: Vec<(Vec<u8>, Vec<u8>)>,
}
impl World {
    fn new(n: usize) -> Self {
        Self {
            signers: (0..n).into_par_iter().map(|i| aggregate_vectors::signer(7, i)).collect(),
            log: vec![],
        }
    }
    fn list(&self, weight: impl Fn(usize) -> u64) -> Vec<(PublicKey, NonZeroU64)> {
        let key = |s: &Signer| PublicKey::new(s.public_key()[..].try_into().unwrap());
        self.signers.iter().enumerate().map(|(i, s)| (key(s), NonZeroU64::new(weight(i)).unwrap())).collect()
    }
    fn sign(&mut self, i: usize, body: &[u8]) -> Vec<u8> {
        self.log.push((self.signers[i].public_key(), text(body)));
        self.signers[i].sign(b"", body)
    }
    fn counted(&self, pairs: impl Iterator<Item = (Vec<u8>, Vec<u8>)>) -> String {
        let (all, forged) = pairs.fold((0, 0), |n, p| (n.0 + 1, n.1 + usize::from(!self.log.contains(&p))));
        format!("{forged} of {all} pairs forged")
    }
    fn first(&self, keys: &KeyList, got: Result<Signers, aggregate::Refusal>) -> String {
        let pair =
            |p: (u32, Message)| (read::key(keys, p.0).unwrap().to_vec(), read::bytes_of(&p.1).to_vec());
        let got = got.map(|s| self.counted(s.pairs().map(pair)));
        format!("verify: {}", got.unwrap_or_else(|e| format!("{e:?}")))
    }
    /// The verdicts of both verifiers of the main form.
    fn both(&self, v: &Verifiers, keys: &KeyList, body: &[u8], bytes: &[u8]) -> String {
        let c = keys.header();
        let one = match Message::new(b"", body) {
            Ok(m) => self.first(keys, two_layer::verify(&v.0, c, &m, bytes, ANY)),
            Err(e) => format!("verify: {e:?}"),
        };
        let h = aggregate_reference::register::open(&c.to_bytes(), &id(c).try_into().unwrap()).unwrap();
        let two = second::verify(&h, &v.1, &text(body), bytes, second::Need::AtLeast(1));
        let pair = |i: usize| (read::key(keys, i as u32).unwrap().to_vec(), text(body));
        let two = two.map(|s| self.counted(s.into_iter().map(pair)));
        format!("{one}; reference: {}", two.unwrap_or_else(|e| format!("{e:?}")))
    }
}
fn id(c: &Header) -> Vec<u8> {
    oracle::bytes_of(read::id_words(c))
}
fn drawn() -> Salt {
    Salt::Drawn(core::array::from_fn(|i| 3 * i as u8 + 1))
}
type Verifiers = (two_layer::Systems, [aggregate_reference::tables::Tied; 1]);
fn verifiers(c: &Header, byte: u8) -> Verifiers {
    let pin = read::pins_module().iter().find(|p| p.class == byte).unwrap();
    (
        two_layer::load_for(c),
        [aggregate_reference::tables::load(&read::plain_terms(&pin.pin).unwrap()).unwrap()],
    )
}
/// An honest aggregate under the fast set, over an inner proof for each set.
macro_rules! honest {
    ($form:ident, $world:expr, $keys:expr, $sets:expr, $body:expr) => {{
        let (m, mut prover) =
            (Message::new(b"", $body).unwrap(), $form::Prover::new($keys, threads()).unwrap());
        let aggregator = $form::Aggregator::new($keys.header(), threads()).unwrap();
        let inner = $sets.map(|set| {
            let check =
                |i: usize| $form::check_signature($keys, &m, i as u32, &$world.sign(i, $body)).unwrap();
            let checked: Vec<_> = set.map(check).collect();
            aggregator.check_inner(&m, &prover.prove_inner(&checked).unwrap()).unwrap()
        });
        aggregator.aggregate(&inner.each_ref().map(|x| (x, 0)), $form::ParameterSet::Fast).unwrap()
    }};
}

const SIGNED: &[u8] = b"some keys signed this";
const OTHER: &[u8] = b"no key signed this";

type Judge<'a> = &'a dyn Fn(&[u8], &[u8]) -> String;
/// Runs a play on three systems at 256 keys. It gets an honest aggregate of one or two signers, sets that name the
/// most signers that the system admits, and the verdicts on a message and bytes.
fn on_systems(play: impl Fn(&Target, &[u8], Vec<Vec<usize>>, Judge)) {
    let on = |what: &str, c: &Header, bytes: &[u8], sets: &[Range<usize>], judge: Judge| {
        println!("play: system {} ({what}), the honest aggregate: {}", bytes[0], judge(SIGNED, bytes));
        let sets = sets.iter().map(|r| r.clone().collect()).collect();
        play(&Target::new(bytes[0], &c.to_bytes(), &id(c)), bytes, sets, judge)
    };
    let mut w = World::new(256);
    let keys = two_layer::register(&w.list(|_| 1), drawn(), &Pool).unwrap();
    let (bytes, v) = (honest!(two_layer, w, &keys, [7..8], SIGNED), verifiers(keys.header(), 18));
    on("one inner proof", keys.header(), &bytes, &[64..256], &|body, b| w.both(&v, &keys, body, b));
    let (bytes, v) = (honest!(two_layer, w, &keys, [7..8, 8..9], SIGNED), verifiers(keys.header(), 22));
    let four = [0..64, 64..128, 128..192, 192..256];
    on("four inner proofs", keys.header(), &bytes, &four, &|body, b| w.both(&v, &keys, body, b));
    let keys = ring::register(&w.list(|_| 1), drawn(), &Pool).unwrap();
    let (bytes, systems) = (honest!(ring, w, &keys, [7..8], SIGNED), ring::load_for(keys.header()));
    on("ring digest", keys.header(), &bytes, &[16..256], &|body, b| {
        w.first(&keys, ring::verify(&systems, keys.header(), &Message::new(b"", body).unwrap(), b, ANY))
    })
}

/// A coordinate of the accumulator's point moves so that the new statement keeps the sum of the old one under the
/// weights of step 6. Where a hash reads the statement, the old proof fails at its first nonce. So a forger with no
/// witness makes the move too, with a new proof for each statement that it tries, and reaches the last test.
#[test]
fn statement_any_message() {
    on_systems(|target, bytes, sets, judge| {
        let (old, proof) = target.parts(bytes, &text(SIGNED));
        let (weights, stmt) = (target.weights(&old, &proof), target.statement(&old));
        let end = stmt.len() - 7;
        let other = [&stmt[..end], &[0; 7]].concat();
        let keyed = outer_key(bytes[0], &target.id, &stmt).0 != outer_key(bytes[0], &target.id, &other).0;
        let absorbed = DESK.with_borrow(|d| d.first_message.windows(7).any(|w| w == &stmt[end..]));
        println!(
            "play:   the end of the statement is in the name (the key st): {keyed}; in the first message: {absorbed}"
        );

        let new = Claim { sets, message: text(OTHER), ..old.clone() };
        let shift =
            solved(|x| target.weighed(&weights, &target.shifted(&new, x)), target.weighed(&weights, &old));
        let moved = |x| judge(OTHER, &target.bytes(&target.shifted(&new, x), &proof));
        println!("play:   its proof on another message and set: {}", moved(shift));
        println!("play:   control, the accumulator not solved: {}", moved([0, 0]));

        let shift = solved(|x| Bare::new(target, &target.shifted(&new, x)).last(), E2::ZERO);
        let bare = |x| {
            let claim = target.shifted(&new, x);
            judge(OTHER, &target.bytes(&claim, &Bare::new(target, &claim).proof()))
        };
        println!("play:   no witness, the accumulator fitted to the last test: {}", bare(shift));
        println!("play:   control, no witness and nothing fitted: {}", bare([0, 0]))
    })
}

/// A forger with no witness fits one of the last values at samples to the last test.
#[test]
fn samples() {
    on_systems(|target, _, sets, judge| {
        let claim = target.claim(sets, &text(OTHER));
        let bare = Bare::new(target, &claim);
        let verdict = || judge(OTHER, &target.bytes(&claim, &bare.proof()));
        println!("play:   control, no witness and nothing fitted: {}", verdict());
        bare.fit_sample();
        println!("play:   no witness, a value at a sample fitted: {}", verdict())
    })
}

/// An aggregate of the first 150 of 300 keys goes to another set of 150. Index i gives way to index 150 + i for a set
/// of i whose weights cancel. The message digest and the accumulator stay. Here and in the next two plays no new
/// proof is made, so where a hash reads the statement a nonce is the first test to meet the moved draws.
#[test]
fn statement_other_set() {
    let mut w = World::new(300);
    let keys = two_layer::register(&w.list(|_| 1), drawn(), &Pool).unwrap();
    let (c, bytes) = (keys.header(), honest!(two_layer, w, &keys, [0..150], SIGNED));
    let (target, v) = (Target::new(26, &c.to_bytes(), &id(c)), verifiers(c, 26));
    let (old, proof) = target.parts(&bytes, &text(SIGNED));
    let weights = target.weights(&old, &proof);
    let pair = |i: usize| {
        (target.bit_weight(&weights, i) + target.bit_weight(&weights, 150 + i)).0.map(|k| k.0).to_vec()
    };
    let gone = sum_to(&[0, 0], (0..150).map(pair)).unwrap();
    let moved = |gone: &[usize]| {
        let set = (0..150).filter(|i| !gone.contains(i)).chain(gone.iter().map(|i| 150 + i)).collect();
        target.bytes(&Claim { sets: vec![set], ..old.clone() }, &proof)
    };
    println!(
        "play: system 26 (one inner proof, 300 keys), the honest aggregate: {}",
        w.both(&v, &keys, SIGNED, &bytes)
    );
    println!("play:   its proof on another set: {}", w.both(&v, &keys, SIGNED, &moved(&gone)));
    println!("play:   control, one index fewer moved: {}", w.both(&v, &keys, SIGNED, &moved(&gone[1..])))
}

/// The statement that the last check built, and the draws that weigh it in the last check that reached them. Both are
/// public, since anyone can run a check.
fn shown() -> [Vec<u64>; 2] {
    aggregate_verify::SHOWN.lock().unwrap().clone()
}
fn put(bytes: &mut [u8], at: usize, words: &[u64]) {
    bytes[at..at + 8 * words.len()].copy_from_slice(&oracle::bytes_of(words))
}

/// Near category 3 the statement ends in 2,064 words of the digest, which the aggregate carries after its bitmap. Bits
/// of the first five are changed so that the statement keeps its sum. Four of them fill one element of E4.
#[test]
fn statement_near_category_3() {
    let mut w = World::new(256);
    let keys = level3::register(&w.list(|_| 1), drawn(), &Pool).unwrap();
    let (c, m) = (keys.header(), Message::new(b"", SIGNED).unwrap());
    let checked = [level3::check_signature(&keys, &m, 7, &w.sign(7, SIGNED)).unwrap()];
    let inner = level3::Prover::new(&keys, threads()).unwrap().prove_inner(&checked).unwrap();
    let aggregator = level3::Aggregator::new(c, threads()).unwrap();
    let inner = aggregator.check_inner(&m, &inner).unwrap();
    let (bytes, systems) =
        (aggregator.aggregate(&inner, level3::ParameterSet::Fast).unwrap(), level3::load_for(c));
    let check = |body, b: &[u8]| level3::verify(&systems, c, &Message::new(b"", body).unwrap(), b, ANY);
    let judge = |body, b: &[u8]| w.first(&keys, check(body, b));
    println!("play: system {} (near category 3), the honest aggregate: {}", bytes[0], judge(SIGNED, &bytes));

    let _ = check(SIGNED, &bytes);
    let [old, tau] = shown();
    let tau: Vec<E4> = tau.chunks(4).map(E4::from_words).collect();
    let high = eq_table(&tau[2..]);
    let weight = |i: usize, x: u64| {
        let unit: [u64; 4] = core::array::from_fn(|l| if l == i % 4 { x } else { 0 });
        E4::from_words(&unit) * [E4::ONE, tau[0]][i % 8 / 4] * high[i / 8]
    };
    // The bitmap takes bytes 1 to 32, and now names the indices from 16 on.
    let mut unsolved = bytes.clone();
    unsolved[1..3].fill(0);
    unsolved[3..33].fill(255);
    let _ = check(OTHER, &unsolved);
    let gap = shown()[0].iter().zip(&old).enumerate().fold(E4::ZERO, |s, (i, x)| s + weight(i, x.0 ^ x.1));
    let bits = (0..5 * 64).map(|b| weight(old.len() - 2064 + b / 64, 1 << (b % 64)).words().to_vec());
    let mut moved = unsolved.clone();
    sum_to(&gap.words(), bits).unwrap().into_iter().for_each(|b| moved[33 + b / 8] ^= 1 << (b % 8));
    println!("play:   its proof on another message and set: {}", judge(OTHER, &moved));
    println!("play:   control, the shown words not solved: {}", judge(OTHER, &unsolved))
}

/// For unregistered keys the identifier and the salts follow the keys in the order of their records. So the keys stay,
/// and each gets a new message under which it keeps its place.
#[test]
fn statement_unregistered() {
    let (mut w, n) = (World::new(8), 8);
    let keys: Vec<_> = w.signers.iter().map(Signer::public_key).collect();
    let held: Vec<_> = keys.iter().map(|k| any_keys::Key::new(k).unwrap()).collect();
    let signed = vec![any_keys::Message::new(b"", SIGNED).unwrap(); n];
    // Records rise by mu, which follows the 244 words of the key. Its top three bits give a place among eight.
    let mu = |i: usize, m: &any_keys::Message| read::any::rows(&[(&held[i], m)])[0][244];
    let place = |i: usize| (0..n).filter(|&j| mu(j, &signed[j]) < mu(i, &signed[i])).count() as u64;
    let tries = || (0..).map(|j| any_keys::Message::new(b"", &[OTHER, &[j]].concat()).unwrap());
    let other: Vec<_> = (0..n).map(|i| tries().find(|m| mu(i, m) >> 61 == place(i)).unwrap()).collect();
    let signatures: Vec<_> = (0..n).map(|i| w.sign(i, SIGNED)).collect();
    let entry = |i: usize| any_keys::Signed {
        pk: keys[i][..].try_into().unwrap(),
        message: &signed[i],
        sig: signatures[i][..].try_into().unwrap(),
    };
    let inner =
        any_keys::Prover::new(6, threads()).unwrap().prove_inner(&(0..n).map(entry).collect::<Vec<_>>());
    let aggregator = any_keys::Aggregator::new(threads()).unwrap();
    let inner =
        aggregator.check_inner(&held.iter().zip(&signed).collect::<Vec<_>>(), &inner.unwrap()).unwrap();
    let (bytes, systems) =
        (aggregator.aggregate(&[&inner], any_keys::ParameterSet::Fast).unwrap(), any_keys::load());
    let check = |m: &[any_keys::Message], b: &[u8]| {
        any_keys::verify(&systems, &held.iter().zip(m).collect::<Vec<_>>(), b)
    };
    let judge = |m: &[any_keys::Message], b: &[u8]| {
        let got = check(m, b)
            .map(|()| w.counted(keys.iter().cloned().zip(m.iter().map(|m| m.as_bytes().to_vec()))));
        format!("verify: {}", got.unwrap_or_else(|e| format!("{e:?}")))
    };
    println!(
        "play: system {} (unregistered keys), the honest aggregate: {}",
        bytes[0],
        judge(&signed, &bytes)
    );

    let _ = check(&signed, &bytes);
    let [old, ts] = shown();
    let weights = eq_table(&ts.chunks(2).map(E2::from_words).collect::<Vec<_>>());
    let sum = |stmt: &[u64]| stmt.iter().zip(&weights).fold(E2::ZERO, |s, (&x, &w)| s + w * code::lift(x));
    let pin = read::any::pins().iter().find(|p| p.class == bytes[0]).unwrap();
    let terms = tables::parse(&read::plain_terms(&pin.pin).unwrap()).unwrap();
    // After the system byte, the bitmap and the point of the list come 43 coordinates, by falling index, and the value.
    let at = |[a, b]: [u64; 2]| {
        let mut point: Vec<E4> = old[32..32 + 4 * terms.nv()].chunks(4).rev().map(E4::from_words).collect();
        point[0] += E4::from_words(&[a, b, 0, 0]);
        let mut moved = bytes.clone();
        put(&mut moved, 2 + 8 * (4 + 4 * 42), &[point[0].words(), terms.tab(&point).words()].concat());
        moved
    };
    let weighed = |x| {
        let _ = check(&other, &at(x));
        sum(&shown()[0])
    };
    println!("play:   its proof on other messages: {}", judge(&other, &at(solved(weighed, sum(&old)))));
    println!("play:   control, the accumulator not solved: {}", judge(&other, &at([0, 0])))
}

/// Known answers and a stored aggregate show that the system byte and the identifier are hashed. Three tries then carry
/// a proof to another header or byte.
#[test]
fn names() {
    let hex = |w: &[u8]| harness::hex(&w[..8]);
    let words: Vec<u64> = (1..=18).collect();
    let st = outer_key(24, &oracle::bytes_of(&words[..8]).try_into().unwrap(), &[1, 65535, 7, 8]);
    let key = framed(
        constants::LABEL_OUTER_KEY,
        &[0; 64],
        [18, 0, 0, 0, 0, 0, 24, 0],
        &[&oracle::bytes_of(&words)],
    );
    let block = round(&Key(key), 24, 0, &[0; 8], &words).cv[0].to_le_bytes();
    let held = [hex(&st.0) == "c4f5825f19ac40d6", hex(&block) == "7e2f8224f9e949e3"];
    println!("play: known answers of the reference verifier: name {}, round {}", held[0], held[1]);

    let mut w = World::new(256);
    let keys = two_layer::register(&w.list(|_| 1), Salt::Hashed, &Pool).unwrap();
    let (mut bytes, v) = (honest!(two_layer, w, &keys, [0..40], SIGNED), verifiers(keys.header(), 18));
    let [header, named, stored] =
        [("header", "253"), ("id", "253"), ("aggregate", "one")].map(|x| file("two-layer", x.0, x.1));
    let m = Message::new(b"cases", &[0x5e; 32]).unwrap();
    let opened = two_layer::open(&header, &Id::trusted(&named).unwrap()).unwrap();
    let one = two_layer::verify(&v.0, &opened, &m, &stored, ANY).map(drop);
    let opened = aggregate_reference::register::open(&header, &named.try_into().unwrap()).unwrap();
    let two = second::verify(&opened, &v.1, read::bytes_of(&m), &stored, second::Need::AtLeast(1)).map(drop);
    println!("play: a stored aggregate: verify: {one:?}; reference: {two:?}");

    println!("play: the honest aggregate: {}", w.both(&v, &keys, SIGNED, &bytes));
    // Weights change the identifier alone, and the same inner proof can be aggregated under either header.
    let heavy = two_layer::register(&w.list(|i| 1 + i as u64 % 3), Salt::Hashed, &Pool).unwrap();
    println!("play: under the same keys with other weights: {}", w.both(&v, &heavy, SIGNED, &bytes));
    let mut list = w.list(|_| 1);
    list.swap(0, 255);
    let swapped = two_layer::register(&list, Salt::Hashed, &Pool).unwrap();
    println!("play: under a list with two keys swapped: {}", w.both(&v, &swapped, SIGNED, &bytes));
    // The statement holds the system's key, which names the byte as well.
    bytes[0] = 16;
    println!("play: under the byte of the small set: {}", w.both(&v, &keys, SIGNED, &bytes))
}

/// An aggregate of one signature whose inner proof and statement hold the digest of another message.
fn under_digest(keys: &KeyList, index: usize, signed: &Message, signature: &[u8], named: &[u8]) -> Vec<u8> {
    use prove::forms::common::{InnerWitness, check_inner_each, key_table, prove_inner_each, salt_of};
    use prove::forms::two_layer::{Class, ParamSet, Witness};
    use prove::outer::field::E;
    let (c, sigma) = (keys.header(), read::sigma(keys.header()));
    let salt = salt_of(&sigma);
    let named = aggregate_reference::message::digest(&salt, &[named]);
    let make = || {
        let mut base = prove::lattice::inner::system::InnerSystem::registered(8).for_version(0x7d);
        let listed: Vec<_> = (0..read::indices(c)).map(|i| read::key(keys, i).unwrap()).collect();
        let table = key_table(&base, &listed, &sigma).unwrap();
        base.set_each();
        base.set_salt(&salt);
        let slots = prove::forms::messages::slots([*read::words_of(signed)]);
        let made =
            prove_inner_each(&base, &table, &[index], &[signature.try_into().unwrap()], &named, &slots, 0)
                .unwrap();
        let limbs = |x: &[E]| x.iter().map(|e| e.0).collect::<Vec<_>>();
        let value = |slot: &[E], row: &[E]| {
            E(read::message_table_value(read::version(c), &[signed], &limbs(slot), &limbs(row)).unwrap())
        };
        let value = check_inner_each(&base, &salt, &named, &made, value).unwrap();
        let w =
            Witness::filled(1, &salt, vec![InnerWitness { lanes: [&named[..], &value.0].concat(), ..made }]);
        let q = &prove::forms::pinned::pinned_two_layer(Class { lc: 8, ln: 8 }).unwrap()[0];
        let proof = q.prove(ParamSet::Fast, &w, &[&slots], read::id_words(c), 0).unwrap();
        prove::api::two_layer::aggregate_bytes(q, ParamSet::Fast, c, &[(&w.proofs[0], 0)], &proof).unwrap()
    };
    rayon::ThreadPoolBuilder::new().stack_size(64 << 20).build().unwrap().install(make)
}

/// A signature on a message of 102 bytes, proved under the digest of another message.
#[test]
fn digest_of_another_message() {
    let (mut w, body) = (World::new(256), [0x5a; 100]);
    let keys = two_layer::register(&w.list(|_| 1), drawn(), &Pool).unwrap();
    let (signature, v) = (w.sign(7, &body), verifiers(keys.header(), 18));
    let under =
        |named: &[u8]| under_digest(&keys, 7, &Message::new(b"", &body).unwrap(), &signature, &text(named));
    let own = under(&body);
    println!("play: under the digest of the signed message: {}", w.both(&v, &keys, &body, &own));
    println!("play:   control, checked on a short message: {}", w.both(&v, &keys, OTHER, &own));
    println!("play: under the digest of the short message: {}", w.both(&v, &keys, OTHER, &under(OTHER)));

    // The signed message, its first byte of padding and zeros. At 208 bytes this string has the row of the signed
    // message. With no limit, verify adds the last byte of padding twice, once before its digest, so it takes the
    // string that ends in 80. It panics on longer strings.
    let padded = |len: usize, last: u8| [&body[..], &[0x1f], &vec![0; len - 104], &[last]].concat();
    let bytes = under(&padded(208, 0));
    println!("play: 208 bytes that end in 00: {}", w.both(&v, &keys, &padded(208, 0), &bytes));
    println!("play: 208 bytes that end in 80: {}", w.both(&v, &keys, &padded(208, 0x80), &bytes));
    println!(
        "play: 207 bytes, which have another row: {}",
        w.both(&v, &keys, &padded(207, 0), &under(&padded(207, 0)))
    )
}

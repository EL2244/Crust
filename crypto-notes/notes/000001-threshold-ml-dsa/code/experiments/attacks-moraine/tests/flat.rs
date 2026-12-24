//! What flat Moraine leaves to its caller, played through the calls of the crates as they are built: a copied key, a
//! key at two indices, a bitmap over two messages, and an entry of the half form that is no signature.
#![cfg(feature = "flat")]
use attacks_moraine::report;
use harness::seed::Seeds;
use harness::stock::{Set, Signer};
use mldsa::Set::MlDsa65;

const CONTEXT: &[u8] = b"flat";
const TEXT: &[u8] = b"a block";
type Key = [u8; 1952];
type Signature = [u8; 3309];

fn signer(i: usize) -> Signer {
    Signer::from_seed(Set::MlDsa65, &Seeds::Fixed("flat limits").get("key", i, 0))
}
fn vote(i: usize, text: &[u8]) -> Signature {
    signer(i).sign(CONTEXT, text).try_into().unwrap()
}
fn formatted(text: &[u8]) -> Vec<u8> {
    flat_verify::statement::formatted(CONTEXT, text).unwrap()
}
/// Eight places. The party at place 7 lists the key of place 2. A cheating aggregator proves as if place 6 did too.
fn with_copies(places: &[usize]) -> Vec<Key> {
    (0..8).map(|i| signer(if places.contains(&i) { 2 } else { i }).public_key().try_into().unwrap()).collect()
}
type Votes<'a> = &'a [(usize, Signature)];
/// The plays on a list with a copied key. honest is Aggregate on TEXT, and check is Verify. cheating fills its slots
/// from the list with two copies, states the true list and does not check the object.
fn copied(
    (form, digest, refusal): (&str, bool, &str),
    honest: impl Fn(Votes) -> Result<Vec<u8>, String>,
    cheating: impl Fn(Votes) -> Vec<u8>,
    check: impl Fn(&[u8]) -> String,
) {
    let told = |name: &str, outcome: String, with: &str, without: &str| {
        report(&format!("{form}, {name}"), &outcome, if digest { with } else { without })
    };
    let run = |votes: Votes| honest(votes).map_or_else(|why| why, |object| check(&object));
    let (a, b, address) = ((0, vote(0, TEXT)), (2, vote(2, TEXT)), "Aggregate: Statement(Address)");
    told("votes of 0 and 2", run(&[a, b]), "Ok([0, 2])", "Ok([0, 2])");
    told(
        "and bytes of zeros from the copy",
        run(&[a, b, (7, [0; 3309])]),
        address,
        "Aggregate: Signature(2)",
    );
    told("the vote of 2 at the place of the copy", run(&[a, (7, b.1)]), "Ok([0, 7])", "Ok([0, 7])");
    told("the vote of 2 at both places", run(&[a, b, (7, b.1)]), address, "Ok([0, 2, 7])");
    if digest {
        let mut both = honest(&[a, b]).unwrap();
        both[0] |= 1 << 7;
        told("Verify on a bitmap with both places", check(&both), "Err(Address)", "")
    }
    told(
        "the vote of 2 proved at the place of another key",
        check(&cheating(&[a, (6, b.1)])),
        refusal,
        refusal,
    )
}
macro_rules! held {
    ($prove:ident, $verify:ident, $kind:ident, $form:expr) => {{
        let (prover, pool, kind) = ($prove::Prover::default(), &$prove::Pool, $verify::Kind::$kind);
        let (lists, message) = ([with_copies(&[7]), with_copies(&[6, 7])], formatted(TEXT));
        let (held, messages) = (
            lists.each_ref().map(|x| $verify::Held::hold(x, pool).unwrap()),
            $verify::Messages::One(&message),
        );
        let made = |votes: Votes, cheat: bool| {
            let (indices, signatures): (Vec<_>, Vec<_>) = votes.iter().map(|v| (v.0, &v.1)).unzip();
            let on = |i: usize| $prove::Votes {
                keys: &lists[i],
                held: &held[i],
                indices: &indices,
                messages,
                signatures: &signatures,
            };
            let pin = $verify::pins::pin(kind, votes.len()).unwrap();
            let made = if cheat {
                prover.attempt(&pin, on(1), on(0), 0, &|_| ())
            } else {
                prover.aggregate(kind, on(0))
            };
            made.map_err(|why| format!("Aggregate: {why:?}"))
        };
        let check = |object: &[u8]| format!("{:?}", $verify::verify(kind, &held[0], messages, object, pool));
        copied($form, |v| made(v, false), |v| made(v, true).unwrap(), check)
    }};
}
macro_rules! registered {
    ($prove:ident, $verify:ident, $form:expr) => {{
        let (prover, pool) = ($prove::registered::Prover::default(), &$prove::Pool);
        let (lists, message) = ([with_copies(&[7]), with_copies(&[6, 7])], formatted(TEXT));
        let tables = lists.each_ref().map(|x| $verify::registered::KeyTable::derive(x, pool).unwrap());
        let made = |votes: Votes, cheat: bool| {
            let (indices, signatures): (Vec<_>, Vec<_>) = votes.iter().map(|v| (v.0, &v.1)).unzip();
            let on = |i: usize| $prove::registered::Votes {
                keys: &lists[i],
                key_table: &tables[i],
                indices: &indices,
                message: &message,
                signatures: &signatures,
            };
            let pin = $verify::pins::registered(8, votes.len()).unwrap();
            let made =
                if cheat { prover.attempt(&pin, on(1), on(0), 0, &|_| ()) } else { prover.aggregate(on(0)) };
            made.map_err(|why| format!("Aggregate: {why:?}"))
        };
        let (id, header) = (tables[0].id(), tables[0].header().bytes());
        let check = |object: &[u8]| {
            format!("{:?}", $verify::registered::verify(&id, &header, &message, object, pool))
        };
        copied($form, |v| made(v, false), |v| made(v, true).unwrap(), check)
    }};
}
const LINK: &str = "Err(Proof(\"carried claims\"))";
const ROWS: &str = "Err(Proof(\"the rows' sum over F\"))";
const FOLDS: &str = "Err(Proof(\"the folds' sum over F\"))";
#[test]
fn a_copied_key_at_category_1() {
    held!(flat_prove, flat_verify, NoDigest, ("no digest", false, LINK));
    held!(flat_prove, flat_verify, WithDigest, ("digest", true, LINK))
}
#[test]
#[cfg_attr(not(target_feature = "avx512f"), ignore = "takes minutes without vector instructions")]
fn a_copied_key_in_the_other_forms() {
    held!(flat_prove_203, flat_verify_203, Whole, ("whole, category 3", true, LINK));
    held!(flat_prove_203, flat_verify_203, Half, ("half", true, ROWS));
    registered!(flat_prove_registered, flat_verify_registered, ("registered, category 1", true, FOLDS));
    registered!(flat_prove_203, flat_verify_203, ("registered, category 3", true, FOLDS))
}

/// Four keys sign one block and four sign another. One object names all eight.
#[test]
fn a_full_bitmap_over_two_messages() {
    use flat_verify::{Kind::NoDigest, Messages};
    let text = |i: usize| if i < 4 { TEXT } else { b"another block" };
    let keys: Vec<Key> = (0..8).map(|i| signer(i).public_key().try_into().unwrap()).collect();
    let (held, votes) = (
        flat_verify::Held::hold(&keys, &flat_prove::Pool).unwrap(),
        Vec::from_iter((0..8).map(|i| vote(i, text(i)))),
    );
    let strings: Vec<_> = (0..8).map(|i| formatted(text(i))).collect();
    let each: Vec<&[u8]> = strings.iter().map(|m| &m[..]).collect();
    let (indices, signatures) = (&Vec::from_iter(0..8), &Vec::from_iter(&votes));
    let votes = flat_prove::Votes {
        keys: &keys,
        held: &held,
        indices,
        messages: Messages::ByIndex(&each),
        signatures,
    };
    let (prover, pin) = (flat_prove::Prover::default(), flat_verify::pins::pin(NoDigest, 8).unwrap());
    let check = |messages| {
        let object =
            prover.attempt(&pin, votes, flat_prove::Votes { messages, ..votes }, 0, &|_| ()).unwrap();
        format!(
            "{:?}",
            flat_verify::verify(NoDigest, &held, messages, &object, &flat_prove::Pool).map(|x| x.len())
        )
    };
    report("a message for each index, four on each block", &check(Messages::ByIndex(&each)), "Ok(8)");
    report("the same votes proved for the first block", &check(Messages::One(each[0])), LINK)
}

/// An attempt of the signing loop of FIPS 204: its response, the high bits that it hashed, and A z - c t1 2^d.
struct Attempt {
    seed: [u8; 64],
    z: [mldsa::Poly; 7],
    w1: [mldsa::Poly; 8],
    seen: [mldsa::Poly; 8],
}
impl Attempt {
    fn number(kappa: u32, pk: &Key, sk: &[u8], mu: &[u8; 64]) -> Self {
        let (parts, mut t1) = (mldsa::encode::sk_decode(MlDsa65, sk), [[0; 256]; 8]);
        let a = mldsa::sample::expand_a(MlDsa65, &mldsa::encode::pk_decode(MlDsa65, pk, &mut t1));
        let (mut z, mut w, mut seen) = ([[0; 256]; 7], [[0; 256]; 8], [[0; 256]; 8]);
        let rho = mldsa::Xof::shake256().with(&parts.key).with(&[0; 32]).with(mu).digest64();
        mldsa::sample::expand_mask(MlDsa65, &rho, 5 * kappa, &mut z);
        a.times(&z, &mut w);
        let w1 = w.map(|p| mldsa::round::high_bits(MlDsa65, &p));
        let seed = mldsa::hash::commitment_hash(MlDsa65, mu, &w1);
        let c = mldsa::sample::challenge(MlDsa65, &seed[..48]);
        (0..5).for_each(|m| mldsa::ring::add_assign(&mut z[m], &mldsa::ring::multiply(&c, &parts.s1[m])));
        mldsa::PublicKey::expand(MlDsa65, pk).unwrap().estimate(&seed[..48], &z, &mut seen);
        Self { seed, z, w1, seen }
    }
    fn places(&self) -> impl Iterator<Item = (u32, u32)> + '_ {
        (0..6 * 256).map(|i| (self.seen[i / 256][i % 256], self.w1[i / 256][i % 256]))
    }
    /// The places at which the high bits differ, so that a signature with this response needs a hint there.
    fn hints(&self) -> usize {
        self.places().filter(|(w, w1)| mldsa::round::use_hint(MlDsa65, false, *w) != *w1).count()
    }
    /// Whether a stock verifier accepts the response with the first 55 of these hints.
    fn stock(&self, pk: &Key) -> bool {
        let (mut hint, mut left, mut bytes) = ([[false; 256]; 8], 55, [0; 3309]);
        for (i, (w, w1)) in self.places().enumerate() {
            if mldsa::round::use_hint(MlDsa65, false, w) != w1 && left > 0 {
                (hint[i / 256][i % 256], left) = (true, left - 1)
            }
        }
        assert!(mldsa::encode::sig_encode(MlDsa65, &self.seed[..48], &self.z, &hint, &mut bytes));
        harness::stock::verdicts(pk, CONTEXT, TEXT, &bytes).iter().any(|v| v.1)
    }
    /// r + 523,777 at each place.
    fn rests(&self) -> Vec<u32> {
        self.places().map(|(w, w1)| (w + 523_777 + mldsa::Q - 523_776 * w1) % mldsa::Q).collect()
    }
    /// The planes of the half form's slot (moraine-flat.md, section 4), for values inside their ranges.
    fn planes(&self) -> Vec<u64> {
        let z = self.z[..5].iter().flatten().map(|x| ((x + 524_091) % mldsa::Q, 523_895));
        let mut words = vec![0; 1024];
        for (i, (x, top)) in z.chain(self.rests().into_iter().map(|x| (x, 523_267))).enumerate() {
            let bits = if x >> 19 == 0 { x } else { (x - top) | 1 << 19 };
            for e in 0..20 {
                let (plane, u) = (20 * (i / 256) + e, i % 256);
                words[16 * (plane / 4) + u / 16] |= u64::from(bits >> e & 1) << (4 * (u % 16) + plane % 4)
            }
        }
        words
    }
}
/// A signer hands over an attempt that needs more hints than a signature may hold, and nothing else on this text. A
/// lighter attempt goes to the stock verifier alone, as a control of the encoding.
#[test]
fn the_half_form_takes_a_refused_attempt() {
    use flat_prove_203::held::Stage;
    use flat_verify_203::{Kind::Half, Messages};
    let (mut pk, mut sk, mut started) = ([0; 1952], vec![0; MlDsa65.sk_len()], [0; 3309]);
    assert!(mldsa::sign::keygen(MlDsa65, &[5; 32], &mut pk, &mut sk));
    let (message, first) = (formatted(TEXT), formatted(b"an older block"));
    let mu = mldsa::hash::mu_internal(&mldsa::hash::tr(&pk), &message);
    let short = |a: &Attempt| mldsa::ring::vector_norm(&a.z, 5) <= 524_091;
    let attempts = || (0..).map(|kappa| Attempt::number(kappa, &pk, &sk, &mu)).filter(short);
    let (light, heavy) =
        (attempts().find(|a| a.hints() <= 55).unwrap(), attempts().find(|a| a.hints() > 55).unwrap());
    assert!(heavy.rests().iter().all(|x| *x <= 2 * 523_777));
    report(
        "a stock verifier accepts an attempt with 55 hints or fewer",
        &light.stock(&pk).to_string(),
        "true",
    );
    report("hints that the refused attempt needs", &heavy.hints().to_string(), "61");
    report("a stock verifier accepts it with the first 55", &heavy.stock(&pk).to_string(), "false");
    // The prover starts from a signature on an older block, and the attempt takes its place.
    assert!(mldsa::sign::sign(MlDsa65, &sk, CONTEXT, b"an older block", &[0; 32], &mut started));
    let (keys, signatures, pool) = ([pk], [&started], &flat_prove_203::Pool);
    let held = flat_verify_203::Held::hold(&keys, pool).unwrap();
    let votes = |m| flat_prove_203::Votes {
        keys: &keys,
        held: &held,
        indices: &[0],
        messages: Messages::One(m),
        signatures: &signatures,
    };
    let check = |moved: u8| {
        let tamper = |at: Stage| {
            if let Stage::Built(slots, w1) = at {
                let n = slots.words.n;
                heavy.planes().iter().enumerate().for_each(|(x, word)| slots.block_mut()[x << n] = *word);
                mldsa::encode::w1_encode(MlDsa65, &heavy.w1, &mut w1[0]);
                w1[0][0] ^= moved
            }
        };
        let pin = flat_verify_203::pins::pin(Half, 1).unwrap();
        let object =
            flat_prove_203::Prover::default().attempt(&pin, votes(&first), votes(&message), 0, &tamper);
        format!("{:?}", flat_verify_203::verify(Half, &held, Messages::One(&message), &object.unwrap(), pool))
    };
    report("the half form on the attempt", &check(0), "Ok([0])");
    report("the same with one value of w1 changed", &check(8), ROWS)
}

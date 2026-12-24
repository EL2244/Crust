//! Keys, messages and the forms of a build, for tests, demos and benches.
#![allow(dead_code, reason = "each target uses a part")]
use flat_verify::mldsa::KEY_BYTES;
use flat_verify::statement::formatted;
use flat_verify::{Refused, Runner};
use harness::seed::Seeds;
use harness::stock::{Set, Signer};
use harness::unhex;

pub type Key = [u8; KEY_BYTES];
pub const CATEGORY: usize = if cfg!(any(feature = "gf128", feature = "gf192")) { 1 } else { 3 };
pub const CONTEXT: &[u8] = b"flat";

/// Spreads jobs over the machine's threads. The crate calls it under feature threads alone.
pub struct Threads;
impl Threads {
    pub fn map<T: Send>(&self, jobs: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
        let (each, f) = (jobs.div_ceil(self.threads()).max(1), &f);
        std::thread::scope(|s| {
            let part = |at: usize| s.spawn(move || (at..jobs.min(at + each)).map(f).collect::<Vec<_>>());
            let parts: Vec<_> = (0..jobs).step_by(each).map(part).collect();
            parts.into_iter().flat_map(|p| p.join().unwrap()).collect()
        })
    }
    pub fn threads(&self) -> usize {
        std::thread::available_parallelism().map_or(1, usize::from)
    }
}
impl Runner for Threads {
    #[cfg(feature = "threads")]
    fn map<T: Send>(&self, jobs: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
        Threads::map(self, jobs, f)
    }
    #[cfg(feature = "threads")]
    fn threads(&self) -> usize {
        Threads::threads(self)
    }
}

/// Runs the second of two checks first, so that its refusal shows.
#[cfg(feature = "threads")]
pub struct Backwards;
#[cfg(feature = "threads")]
impl Runner for Backwards {
    fn both<A: Send, B: Send>(
        &self,
        a: impl FnOnce() -> flat_verify::Res<A> + Send,
        b: impl FnOnce() -> flat_verify::Res<B> + Send,
    ) -> flat_verify::Res<(A, B)> {
        let b = b()?;
        Ok((a()?, b))
    }
}

/// The signer at an index, from a public ML-DSA crate.
pub fn signer(seeds: Seeds, index: usize) -> Signer {
    Signer::from_seed(Set::MlDsa65, &seeds.get("flat/key", index, 0))
}
pub fn keys(seeds: Seeds, n: usize) -> Vec<Key> {
    Threads.map(n, |i| signer(seeds, i).public_key().try_into().unwrap())
}
/// The indices of s signers, spread over n keys.
pub fn spread(s: usize, n: usize) -> Vec<usize> {
    (0..s).map(|j| j * n / s).collect()
}
/// M' of a text under CONTEXT.
pub fn message(text: &[u8]) -> Vec<u8> {
    formatted(CONTEXT, text).unwrap()
}

/// A form of this build.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Form {
    #[cfg(not(feature = "gf192"))]
    Held(flat_verify::Kind),
    #[cfg(not(feature = "gf128"))]
    Registered,
}
/// The forms of this build, each with its name and the id on its benchmark rows. benchmarks/designs.toml has no
/// design for the half form, so rows.py prints those rows and does not store them.
#[cfg(feature = "gf128")]
pub const FORMS: [(Form, &str, &str); 4] = {
    use flat_verify::Kind::*;
    [
        (Form::Held(NoDigest), "no-digest", "moraine-flat"),
        (Form::Held(WithDigest), "digest", "agg-flat-digest"),
        (Form::Held(NoDigestSmall), "no-digest-small", "moraine-flat"),
        (Form::Held(WithDigestSmall), "digest-small", "agg-flat-digest"),
    ]
};
#[cfg(not(any(feature = "gf128", feature = "gf192")))]
pub const FORMS: [(Form, &str, &str); 3] = [
    (Form::Held(flat_verify::Kind::Whole), "whole", "agg-flat-digest"),
    (Form::Held(flat_verify::Kind::Half), "half", "agg-half-digest"),
    (Form::Registered, "registered", "agg-flat-registered"),
];
#[cfg(feature = "gf192")]
pub const FORMS: [(Form, &str, &str); 1] = [(Form::Registered, "registered", "agg-flat-registered")];

/// What a verifier holds for one list of keys.
pub enum Verifier {
    #[cfg(not(feature = "gf192"))]
    Held(flat_verify::Kind, flat_verify::Held),
    #[cfg(not(feature = "gf128"))]
    Registered { id: Vec<u8>, header: Vec<u8> },
}
impl Verifier {
    /// Checks an object in which all signers sign the one message M'.
    pub fn check(&self, message: &[u8], object: &[u8], run: &impl Runner) -> Result<Vec<usize>, Refused> {
        match self {
            #[cfg(not(feature = "gf192"))]
            Self::Held(kind, held) => {
                flat_verify::verify(*kind, held, flat_verify::Messages::One(message), object, run)
            }
            #[cfg(not(feature = "gf128"))]
            Self::Registered { id, header } => {
                flat_verify::registered::verify(id, header, message, object, run)
            }
        }
    }
}

/// A published set: a form, its name, and its counts of keys and signers. Sets on 12 keys hold forged objects too.
pub type Published = (Form, &'static str, usize, usize);
#[cfg(feature = "gf128")]
pub const SETS: [Published; 8] = {
    use flat_verify::Kind::*;
    [
        (Form::Held(NoDigest), "no-digest", 64, 43),
        (Form::Held(WithDigest), "digest", 64, 43),
        (Form::Held(NoDigestSmall), "no-digest-small", 64, 43),
        (Form::Held(WithDigestSmall), "digest-small", 64, 43),
        (Form::Held(NoDigest), "no-digest-12", 12, 9),
        (Form::Held(WithDigest), "digest-12", 12, 9),
        (Form::Held(WithDigestSmall), "digest-small-256", 256, 171),
        (Form::Held(WithDigest), "unrounded", 1024, 1024),
    ]
};
#[cfg(not(any(feature = "gf128", feature = "gf192")))]
pub const SETS: [Published; 4] = [
    (Form::Held(flat_verify::Kind::Whole), "whole", 64, 43),
    (Form::Held(flat_verify::Kind::Half), "half", 64, 43),
    (Form::Registered, "registered", 64, 43),
    (Form::Held(flat_verify::Kind::Half), "half-12", 12, 9),
];
#[cfg(feature = "gf192")]
pub const SETS: [Published; 2] =
    [(Form::Registered, "registered", 64, 43), (Form::Registered, "registered-12", 12, 9)];

/// The keys of a published set. On 12 keys the last one, which does not sign, repeats the first.
pub fn listed(n: usize) -> Vec<Key> {
    let mut all = keys(Seeds::Fixed("vectors"), n);
    if n == 12 {
        all[11] = all[0]
    }
    all
}
/// A published object with its inputs.
pub struct Vector {
    pub form: Form,
    pub keys: Vec<Key>,
    pub verifier: Verifier,
    pub signers: Vec<usize>,
    pub message: Vec<u8>,
    pub object: Vec<u8>,
    /// A byte, the mask that changes it, and the verdicts in the usual order of checks and backwards.
    pub changes: Vec<(usize, u8, String)>,
    /// The name of a cheat, the object of the prover that cheats so, and the two verdicts.
    pub forged: Vec<(String, Vec<u8>, String)>,
}
/// Changes of one bit with their verdicts, in the usual order of checks and backwards. Each run of words with one
/// verdict gives its first and last word and one in each 512. Each byte of the nonces counts as a word.
pub fn changes(
    check: impl Fn(&[u8]) -> [Refused; 2] + Sync,
    object: &[u8],
    step: usize,
    nonces: core::ops::Range<usize>,
) -> Vec<(usize, u8, String)> {
    let words = (0..object.len() / (8 * step)).map(|i| (8 * step * i + i % 8, 1 << (i / 8 % 8)));
    let mut places: Vec<(usize, u8)> = words.filter(|p| !nonces.contains(&p.0)).collect();
    places.extend(nonces.map(|at| (at, 1)));
    places.sort();
    let all = Threads.map(places.len(), |i| {
        let (mut x, (at, mask)) = (object.to_vec(), places[i]);
        x[at] ^= mask;
        let [first, back] = check(&x);
        (at, mask, format!("{first:?}, {back:?}"))
    });
    let kept = |run: &[(usize, u8, String)]| {
        let wanted = |i: &usize| i.is_multiple_of(512) || i + 1 == run.len();
        (0..run.len()).filter(wanted).map(|i| run[i].clone()).collect::<Vec<_>>()
    };
    all.chunk_by(|a, b| a.2 == b.2).flat_map(kept).collect()
}
/// The bytes of an object that hold the block of nonces, which the forms at category 1 with held keys have.
pub fn nonce_bytes(form: Form, keys: usize, signers: usize) -> core::ops::Range<usize> {
    match form {
        #[cfg(feature = "gf128")]
        Form::Held(kind) => {
            let pin = flat_verify::pins::pin(kind, signers).unwrap();
            let at = flat_verify::object::bitmap_bytes(keys) + flat_verify::primes::ct_bytes(&pin);
            at..at + 8 * pin.nonce_bits().div_ceil(64)
        }
        #[cfg(not(feature = "gf128"))]
        _ => keys + signers..keys + signers,
    }
}
/// Reads a published set from the verifier's folders vectors and data.
pub fn published((form, name, n, s): Published) -> Vector {
    let folder = env!("CARGO_PKG_NAME").replace("aggregate-", "").replace("prove", "verify");
    let folder = format!("{}/../{folder}", env!("CARGO_MANIFEST_DIR"));
    let lines = harness::vectors::read(format!("{folder}/vectors/{name}.txt"));
    let value = |name: &str| &lines.iter().find(|l| l.0 == name).unwrap().1;
    let file = |name: &str, digest: &str| {
        let bytes = std::fs::read(format!("{folder}/data/{name}.dat")).unwrap();
        assert_eq!(harness::vectors::digest(&bytes)[..], unhex(digest), "{name}");
        bytes
    };
    let keys = listed(n);
    assert_eq!(harness::vectors::digest(keys.as_flattened())[..], unhex(value("keys digest")));
    let verifier = match form {
        #[cfg(not(feature = "gf192"))]
        Form::Held(kind) => Verifier::Held(kind, flat_verify::Held::hold(&keys, &Threads).unwrap()),
        #[cfg(not(feature = "gf128"))]
        Form::Registered => Verifier::Registered { id: unhex(value("id")), header: unhex(value("header")) },
    };
    let change = |(name, verdict): &(String, String)| {
        let (at, mask) = name.strip_prefix("xor ")?.split_once(' ')?;
        Some((at.parse().unwrap(), mask.parse().unwrap(), verdict.clone()))
    };
    let forged = |(cheat, rest): &(String, String)| {
        let (cheat, (digest, verdict)) = (cheat.strip_prefix("forged ")?, rest.split_once(' ')?);
        Some((cheat.to_string(), file(&format!("{name}-{cheat}"), digest), verdict.to_string()))
    };
    Vector {
        form,
        keys,
        verifier,
        signers: spread(s, n),
        message: unhex(value("message")),
        object: file(name, value("object")),
        changes: lines.iter().filter_map(change).collect(),
        forged: lines.iter().filter_map(forged).collect(),
    }
}

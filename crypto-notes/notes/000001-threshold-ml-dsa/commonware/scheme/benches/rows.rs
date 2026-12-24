//! Rows for the certificate schemes of Simplex: sizes and times of lists beside Commonware's own
//! schemes. Each check starts from bytes, as they arrive from a peer. The argument `quick` runs only the
//! cell of four validators. All BLS schemes take the variant MinSig. Validators decode the keys of a
//! committee once, and the setting `keys` of each row that checks a peer's signature says how far.

use chain_core::committee::{faults, quorum};
use chain_scheme::{AwsLc, Backend, Digest48, Party, Plain, RustCrypto, mocks, simplex};
use commonware_codec::{Decode, DecodeExt, Encode, FixedSize};
use commonware_consensus::{
    simplex::{
        scheme::{
            bls12381_multisig,
            bls12381_threshold::{standard, vrf},
            ed25519,
        },
        types::{Proposal, Subject},
    },
    types::{Epoch, Round, View},
};
use commonware_cryptography::{
    bls12381::primitives::variant::MinSig,
    certificate::{Attestation, Scheme, mocks::Fixture},
};
use commonware_parallel::{Rayon, Sequential, Strategy};
use commonware_utils::{NZUsize, iter::NonEmpty, test_rng};
use harness::{Row, Setting, bench::cells};

const CELLS: [(usize, usize); 6] = [(3, 4), (7, 10), (17, 25), (25, 37), (43, 64), (67, 100)];

/// The library whose keys are parsed beforehand and expanded at each check, and for which mldsa signs.
const AWS_LC: &str = "aws-lc";

/// The setting of rows that check the signatures of peers.
fn checks(setting: &Setting, library: &str) -> Setting {
    setting.clone().with_text("keys", if library == AWS_LC { "parsed" } else { "cached" })
}

fn proposal(view: u64) -> Proposal<Digest48> {
    Proposal::new(Round::new(Epoch::new(1), View::new(view)), View::new(view - 1), Digest48([3; 48]))
}

/// The rows of one scheme at one size. `fresh` gives a verifier that has checked nothing yet.
fn rows<S>(design: &str, library: &str, fixture: &Fixture<S>, fresh: impl Fn() -> S)
where
    S: for<'a> Scheme<Subject<'a, Digest48> = Subject<'a, Digest48>>,
{
    let n = fixture.schemes.len();
    let setting = Setting::new(quorum(n), n, faults(n)).with_text("library", library);
    let first = proposal(1);
    let subject = Subject::Notarize { proposal: &first };
    let sign = |s: &S| s.sign::<Digest48>(subject).unwrap();
    // A scattered quorum, since the first places make the recovery of a threshold signature cheap.
    let mut places: Vec<usize> = (0..n).collect();
    places.sort_by_key(|i| (*i as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15));
    let votes: Vec<Attestation<S>> = places[..quorum(n)].iter().map(|i| sign(&fixture.schemes[*i])).collect();
    let assemble =
        || fixture.verifier.assemble(NonEmpty::try_new(votes.iter().cloned()).unwrap(), &Sequential);
    let certificate = assemble().unwrap().encode();
    let wire: Vec<_> = votes.iter().map(|vote| vote.encode()).collect();
    let read = |bytes: &bytes::Bytes| Attestation::<S>::decode(bytes.clone()).unwrap();
    let rng = &mut test_rng();

    Row::exact(design, &setting, "vote-bytes", S::Signature::SIZE, "B").print();
    Row::exact(design, &setting, "cert-bytes", certificate.len(), "B").print();
    // The number of attempts of ML-DSA varies with the message, so each call signs another view.
    let mut view = 1;
    let signs = if library == AWS_LC { setting.clone().with_text("signs", "mldsa") } else { setting.clone() };
    let checked = checks(&setting, library);
    Row::time(design, &signs, "cpu-sign-vote", || {
        view += 1;
        fixture.schemes[0].sign::<Digest48>(Subject::Notarize { proposal: &proposal(view) }).unwrap()
    })
    .print();
    Row::time(design, &checked, "cpu-verify-vote", || {
        assert!(fresh().verify_attestation::<_, Digest48>(rng, subject, &read(&wire[1]), &Sequential))
    })
    .print();
    Row::time(design, &setting, "cpu-assemble", assemble).print();

    let on = |threads: usize, strategy: &dyn Fn(&S, bool) -> bool| {
        let setting = checked.clone().with("threads", threads);
        Row::time(design, &setting, "wall-form-notarization", || assert!(strategy(&fresh(), true))).print();
        Row::time(design, &setting, "verify-time", || assert!(strategy(&fresh(), false))).print();
    };
    // From a quorum of unchecked votes to a certificate, or the check of a certificate.
    fn work<S>(
        scheme: &S,
        certify: bool,
        wire: &[bytes::Bytes],
        list: &bytes::Bytes,
        on: &impl Strategy,
    ) -> bool
    where
        S: for<'a> Scheme<Subject<'a, Digest48> = Subject<'a, Digest48>>,
    {
        let (first, rng) = (proposal(1), &mut test_rng());
        let subject = Subject::Notarize { proposal: &first };
        if certify {
            let votes: Vec<_> = wire.iter().map(|b| Attestation::<S>::decode(b.clone()).unwrap()).collect();
            scheme.optimistic_assemble::<_, Digest48, _, _>(rng, subject, votes, [], on).is_ok()
        } else {
            let config = scheme.certificate_codec_config();
            let certificate = S::Certificate::decode_cfg(list.clone(), &config).unwrap();
            scheme.verify_certificate::<_, Digest48>(rng, subject, &certificate, on)
        }
    }
    on(1, &|scheme, certify| work(scheme, certify, &wire, &certificate, &Sequential));
    let four = Rayon::new(NZUsize!(4)).unwrap();
    on(4, &|scheme, certify| work(scheme, certify, &wire, &certificate, &four));
    if design == "list-certificate" {
        // A validator that has checked each vote of the list before, and so reads no key.
        let known = || assert!(work(&fixture.verifier, false, &wire, &certificate, &Sequential));
        Row::time(design, &setting, "verify-time-known", known).print();
    }
}

fn lists<B: Backend>(backend: &str, n: u32) {
    let fixture = mocks::simplex::<B, _>(&mut test_rng(), b"bench", n);
    let voters = fixture.verifier.party().voters().clone();
    rows("list-certificate", backend, &fixture, || simplex::Scheme::new(Party::verifier(voters.clone())));
    if n == 4 {
        // The backend alone: sign, check, and read a key.
        let (secret, key) = B::generate(&[1; 32]);
        let (public, signature) = (B::expand(&key), B::sign(&secret, &[0; 138]));
        let setting = Setting::default().with_text("library", backend);
        let (mut message, mut count) = ([0u8; 138], 0u64);
        if backend != AWS_LC {
            Row::time("list-certificate", &setting, "cpu-sign", || {
                count += 1;
                message[..8].copy_from_slice(&count.to_be_bytes());
                B::sign(&secret, &message)
            })
            .print();
        }
        let check = || assert!(B::verify(&public, &[0; 138], &signature));
        Row::time("list-certificate", &checks(&setting, backend), "cpu-verify", check).print();
        let read = if backend == AWS_LC { "cpu-parse-key" } else { "cpu-expand-key" };
        Row::time("list-certificate", &setting, read, || B::expand(&key)).print();
    }
}

fn main() {
    for n in cells(&CELLS).into_iter().map(|(_, n)| n as u32) {
        lists::<Plain>("mldsa", n);
        lists::<RustCrypto>("ml-dsa", n);
        lists::<AwsLc>(AWS_LC, n);
        let rng = &mut test_rng();
        let fixture = ed25519::fixture(rng, b"bench", n);
        rows("ed25519-list", "commonware", &fixture, || fixture.verifier.clone());
        let fixture = bls12381_multisig::fixture::<MinSig, _>(rng, b"bench", n);
        rows("bls-aggregate", "commonware", &fixture, || fixture.verifier.clone());
        let fixture = standard::fixture::<MinSig, _>(rng, b"bench", n);
        rows("bls-threshold", "commonware", &fixture, || fixture.verifier.clone());
        let fixture = vrf::fixture::<MinSig, _>(rng, b"bench", n);
        rows("bls-threshold", "commonware-seed", &fixture, || fixture.verifier.clone());
    }
}

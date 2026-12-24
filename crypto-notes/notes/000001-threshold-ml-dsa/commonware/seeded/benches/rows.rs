//! Bytes and elapsed times on one thread of one validator's work on votes and certificates, for lists
//! alone and for Commonware's threshold scheme with a seed. Checks run on keys that
//! are decoded beforehand, and each row that checks a peer's signature says so.

#[path = "../tests/all/common/mod.rs"]
mod common;

use common::{Digest, Id, Keys, NAMESPACE, round};
use commonware_codec::{Decode, DecodeExt, Encode};
use commonware_consensus::{
    simplex::{
        scheme::{Scheme, bls12381_threshold::vrf},
        types::{Proposal, Subject},
    },
    types::View,
};
use commonware_cryptography::{
    Hasher, Sha256,
    bls12381::{
        dkg::feldman_desmedt::deal,
        primitives::{sharing::Mode, variant::MinSig},
    },
    certificate::Attestation,
};
use commonware_parallel::Sequential;
use commonware_utils::{N3f1, TestRng};
use harness::bench::{self, Row, Setting};
use std::time::Instant;

type Bls = vrf::Scheme<Id, MinSig>;

const CELLS: [(usize, usize); 6] = [(3, 4), (7, 10), (17, 25), (25, 37), (43, 64), (67, 100)];

fn timed<T>(step: impl FnOnce() -> T) -> (T, (f64, u64)) {
    let start = Instant::now();
    let out = step();
    (out, (start.elapsed().as_secs_f64(), 1))
}

/// A scattered quorum, since the first places make the recovery of a threshold signature cheap.
fn scattered((t, n): (usize, usize)) -> impl Iterator<Item = usize> {
    let mut places: Vec<usize> = (0..n).collect();
    places.sort_by_key(|i| (*i as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15));
    places.into_iter().take(t)
}

/// One calm view for each repeat: sign two votes, form the notarization and the finalization from a
/// quorum of votes as they come off the wire, and check the finalization at a node that saw no vote.
fn votes<S: Scheme<Digest>>(
    (design, setting): (&str, Setting),
    (t, n): (usize, usize),
    signer: impl Fn(usize) -> S,
    observer: impl Fn() -> S,
) {
    let mut rng = TestRng::new(1);
    let signers: Vec<_> = scattered((t, n)).map(signer).collect();
    let (mut sign, mut form, mut whole, mut check) = (vec![], [vec![], vec![]], vec![], vec![]);
    let (mut vote_bytes, mut certificate_bytes) = (0, 0);
    for view in 1..=if bench::quick() { 3 } else { 31 } {
        let about = Proposal::new(round(view), View::new(view - 1), Sha256::hash(&[&view.to_be_bytes()]));
        let subjects = [Subject::Notarize { proposal: &about }, Subject::Finalize { proposal: &about }];
        let (node, mut certificate, mut total) = (observer(), None, 0.0);
        for (subject, times) in subjects.into_iter().zip(&mut form) {
            let (votes, (all, _)) =
                timed(|| signers.iter().map(|s| s.sign::<Digest>(subject).unwrap()).collect::<Vec<_>>());
            sign.push((all, t as u64));
            vote_bytes = votes[0].signature.encode().len();
            let wire: Vec<_> = votes.iter().map(Encode::encode).collect();
            let (formed, time) = timed(|| {
                let pending: Vec<_> =
                    wire.into_iter().map(|v| Attestation::<S>::decode(v).unwrap()).collect();
                node.optimistic_assemble::<_, Digest, _, _>(&mut rng, subject, pending, [], &Sequential)
            });
            times.push(time);
            total += all / t as f64 + time.0;
            certificate = formed.ok();
        }
        whole.push((total, 1));
        let (wire, cold) = (certificate.unwrap().encode(), observer());
        certificate_bytes = wire.len();
        let (passed, time) = timed(|| {
            let certificate = S::Certificate::decode_cfg(wire, &cold.certificate_codec_config()).unwrap();
            cold.verify_certificate::<_, Digest>(&mut rng, subjects[1], &certificate, &Sequential)
        });
        assert!(passed);
        check.push(time);
    }
    Row::exact(design, &setting, "vote-bytes", vote_bytes, "B").print();
    Row::exact(design, &setting, "cert-bytes", certificate_bytes, "B").print();
    Row::median(design, &setting, "cpu-sign-vote", &sign).print();
    let cached = setting.with_text("keys", "cached");
    Row::median(design, &cached, "cpu-form-notarization", &form[0]).print();
    Row::median(design, &cached, "cpu-form-finalization", &form[1]).print();
    Row::median(design, &cached, "cpu-view", &whole).print();
    Row::median(design, &cached, "verify-time", &check).print();
}

fn main() {
    for cell in bench::cells(&CELLS) {
        let mut rng = TestRng::new(0);
        let keys = Keys::new(&mut rng, cell.1 as u32);
        let (output, shares) = deal::<MinSig, _, N3f1>(rng, Mode::NonZeroCounter, keys.set()).unwrap();
        let (sharing, shares) = (output.public(), shares.values());
        let bls = |i: usize| Bls::signer(NAMESPACE, keys.set(), sharing.clone(), shares[i].clone()).unwrap();
        let setting = Setting::new(cell.0, cell.1, cell.1 - cell.0);
        let with_seed = setting.clone().with_text("variant", "simplex-seed");
        let in_simplex = setting.with_text("variant", "simplex");
        votes(("bls-threshold", with_seed), cell, bls, || {
            Bls::verifier(NAMESPACE, keys.set(), sharing.clone())
        });
        votes(("list-certificate", in_simplex), cell, |i| keys.lists(i), || keys.lists_observer());
    }
}

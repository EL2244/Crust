//! The digest beside a report.
#[path = "common/record.rs"]
mod record;

use mldsa::Set::MlDsa65;
use nunatak_cores::import::{handed, keep, matched, split, take};
use nunatak_cores::key::{GROUP_BYTES, Share};
use nunatak_cores::profile::{Form, Profile};
use seed_engine::hash;
use seed_engine::keys::{Long, Terms};

/// The strings of a split, and the stored shares.
fn import(p: &Profile, fresh: u8) -> (Vec<Vec<u8>>, Vec<Vec<u8>>) {
    let record = record::Record::dealt(p.n);
    let keys =
        record.deal(&Terms { n: p.n, f: p.f, holders: [0; 64], long: Long::Aes, slots: p.slots }, &[1; 64]);
    let (mut pk, mut sk) = (vec![0; MlDsa65.pk_len()], vec![0; MlDsa65.sk_len()]);
    assert!(mldsa::keygen(MlDsa65, &[3; 32], &mut pk, &mut sk));
    let sent =
        split(p, &keys[0].terms, (&record.kems, &[9; 64], &keys[0].name), &keep(&sk), &[fresh; 64]).unwrap();
    let one = |j: usize| take(p, (&[9; 64], &[]), record.with(&keys[j]), &pk, &sent[j], &[2; 32]).unwrap();
    (sent.iter().map(|b| b.to_vec()).collect(), (0..p.n).map(|j| one(j).encode().to_vec()).collect())
}

fn of(stored: &[u8]) -> [u8; 64] {
    *handed(&Share::decode(stored).unwrap())
}

#[test]
fn a_digest_matches_its_own_string_and_number_alone() {
    for p in [Profile::row(Form::Exact, 1, 3, 3), Profile::packed(Form::Coarse, 2, 3)] {
        let p = p.unwrap();
        let ((sent, stored), (other, _)) = (import(&p, 1), import(&p, 2));
        for (j, share) in stored.iter().enumerate() {
            let parts = [&share[68..132], &[j as u8], &share[GROUP_BYTES + 33..share.len() - 129]];
            assert_eq!(of(share), hash::digest("nunatak-cores/handed", &parts));
            for (l, b) in sent.iter().enumerate() {
                assert_eq!([matched(b, l, &of(share)), matched(b, j, &of(share))], [j == l; 2]);
            }
            assert!(!matched(&other[j], j, &of(share)) && !matched(&sent[j], j + 256, &of(share)));
        }
    }
}

#[test]
fn a_changed_store_string_or_digest_does_not_match() {
    let (sent, stored) = import(&Profile::row(Form::Exact, 1, 3, 3).unwrap(), 1);
    let (b, digest) = (&sent[1], of(&stored[1]));
    for at in [70, GROUP_BYTES + 33, stored[1].len() - 161] {
        let mut torn = stored[1].clone();
        torn[at] ^= 1;
        assert!(!matched(b, 1, &of(&torn)), "{at}");
    }
    // The digest does not read the name of the split, so only the end of the string shows this change.
    let mut torn = b.clone();
    torn[GROUP_BYTES + 1] ^= 1;
    assert!(matched(b, 1, &digest) && !matched(&torn, 1, &digest));
    let mut last = digest;
    last[63] ^= 1;
    assert!(!matched(b, 1, &last) && !matched(b, 1, &digest[..63]) && !matched(b, 1, &[]));
    for len in [0, GROUP_BYTES, GROUP_BYTES + 64] {
        let mut short = b[..len].to_vec();
        hash::end("nunatak-cores/string", &mut short);
        assert!(!matched(&short, 1, &digest));
    }
}

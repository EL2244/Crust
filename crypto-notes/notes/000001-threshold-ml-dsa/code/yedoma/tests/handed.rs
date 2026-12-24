//! The digest beside a holder's report, and the owner's test of it.
mod common;

use common::OWNER;
use common::keys::Record;
use harness::seed::Seeds;
use seed_engine::hash;
use seed_engine::keys::Long;
use yedoma::import::{handed, keep, matched, split, take};
use yedoma::key::{GROUP_BYTES, Share};
use yedoma::profile::Profile;

fn ended(b: &[u8]) -> Vec<u8> {
    let mut b = b.to_vec();
    hash::end("yedoma/string", &mut b);
    b
}

#[test]
fn the_owner_matches_the_stored_vectors_alone() {
    let (pk, sk) = common::stock_key(&[1; 32]);
    for p in [Profile::least(1), Profile::packed(1)] {
        let record = Record::dealt(p.n, Seeds::Run(0));
        let keys = record.deal(&common::terms(&p, Long::Aes), &[1; 64]);
        let strings = |fresh| {
            split(&p, &keys[0].terms, (&record.kems, OWNER, &keys[0].name), &keep(&sk), &[fresh; 64]).unwrap()
        };
        let (dealt, other) = (strings(2), strings(3));
        let taken = |j: usize, b: &[u8]| take(&p, (OWNER, &[]), record.with(&keys[j]), &pk, b).unwrap();
        let stored = taken(1, &dealt[1]).encode();
        let (digest, end) = (handed(&Share::decode(&stored).unwrap()), stored.len() - 129);
        let text = hash::digest("yedoma/handed", &[&stored[72..136], &[1], &stored[GROUP_BYTES + 1..end]]);
        assert!(*digest == text && matched(&dealt[1], 1, &digest[..]));
        // Another number of the link, another holder's string or share, and another split.
        assert!(!matched(&dealt[1], 0, &digest[..]) && !matched(&dealt[1], 257, &digest[..]));
        assert!(!matched(&dealt[2], 1, &digest[..]) && !matched(&dealt[2], 2, &digest[..]));
        assert!(
            !matched(&dealt[1], 1, &handed(&taken(2, &dealt[2]))[..]) && !matched(&other[1], 1, &digest[..])
        );
        // A torn store at the holder: kid, the number and both ends of both vectors.
        let vectors = GROUP_BYTES + 1;
        for at in [72, 135, GROUP_BYTES, vectors, vectors + 8094, vectors + 8096, end - 2] {
            let mut b = stored.to_vec();
            b[at] ^= 1;
            assert!(!matched(&dealt[1], 1, &handed(&Share::decode(&b).unwrap())[..]), "{at}");
        }
        // A holder that took other vectors under this kid.
        let (body, first) = (&dealt[1][..dealt[1].len() - 64], GROUP_BYTES + 65);
        for at in [first, body.len() - 2] {
            let mut b = body.to_vec();
            b[at] ^= 1;
            let false_one = handed(&taken(1, &ended(&b)));
            assert!(!matched(&dealt[1], 1, &false_one[..]) && matched(&ended(&b), 1, &false_one[..]));
        }
        // A torn store at the owner, short strings, and digests of another length or end.
        let mut torn = dealt[1].to_vec();
        *torn.last_mut().unwrap() ^= 1;
        let short = [ended(&body[..first - 1]), ended(&body[..GROUP_BYTES]), ended(&[]), vec![0; 63], vec![]];
        for b in [&torn, body].into_iter().chain(short.iter().map(|b| &b[..])) {
            assert!(!matched(b, 1, &digest[..]));
        }
        let mut last = *digest;
        last[63] ^= 1;
        for d in [&last, &digest[..63], &[&digest[..], &[0]].concat(), &[]] {
            assert!(!matched(&dealt[1], 1, d));
        }
    }
}

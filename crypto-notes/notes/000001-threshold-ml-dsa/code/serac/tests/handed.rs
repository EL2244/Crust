//! The digest beside a report, and the dealer in the stream of a deal.
mod common;

use common::keys::{known, set_up};
use harness::seed::Seeds;
use seed_engine::hash;
use seed_engine::keys::Long;
use serac::dealer::{deal, handed, matched, take};
use serac::key::{GROUP_BYTES, Share};
use serac::profile::Profile;

#[test]
fn the_dealer_matches_the_digest_of_the_holder_on_this_link_alone() {
    for (t, n) in [(2, 3), (3, 4)] {
        let p = Profile::row(t, n, 1, 2).unwrap();
        let (keys, known) = (set_up(&p, Long::Aes, Seeds::Fixed("handed")), known(&p));
        let names = (&keys[0].name, &known.dealer);
        let strings =
            (1..).find_map(|i| deal(&p, &keys[0].terms, &known.kems, names, &[i; 64]).ok()).unwrap();
        let digest = |j: usize, fresh| {
            let share = take(&known, &[], &keys[j], &strings[j], &[fresh; 32]).unwrap();
            *handed(&Share::decode(&share.encode()).unwrap())
        };
        let (sent, own) = (&strings[1][..], digest(1, 2));
        assert!(matched(&[9; 64], sent, 1, &own) && own == digest(1, 3));
        // Another dealer, link, string or digest.
        assert!(!matched(&[8; 64], sent, 1, &own) && !matched(&[9; 64], sent, 2, &own));
        assert!(!matched(&[9; 64], sent, 257, &own) && !matched(&[9; 64], &strings[2], 1, &own));
        assert!(!matched(&[9; 64], sent, 1, &digest(2, 2)) && !matched(&[9; 64], sent, 2, &digest(2, 2)));
        for other in [&own[..63], &[&own[..], &[0]].concat(), &[&own[..63], &[!own[63]]].concat(), &[]] {
            assert!(!matched(&[9; 64], sent, 1, other));
        }
        let ended = |change: &dyn Fn(&mut Vec<u8>)| {
            let mut b = sent[..sent.len() - 64].to_vec();
            change(&mut b);
            hash::end("serac/string", &mut b);
            matched(&[9; 64], &b, 1, &own)
        };
        assert!(ended(&|_| {}) && !ended(&|b| b.push(0)));
        for at in [0, 140, GROUP_BYTES - 1, GROUP_BYTES, GROUP_BYTES + 1, sent.len() - 65] {
            assert!(!ended(&|b| b[at] ^= 1) && !ended(&|b| b.truncate(at)), "{at}");
        }
        // A torn store of the dealer.
        for at in [0, sent.len() - 64, sent.len() - 1] {
            let mut b = sent.to_vec();
            b[at] ^= 1;
            assert!(!matched(&[9; 64], &b, 1, &own) && !matched(&[9; 64], &sent[..at], 1, &own));
        }
    }
}

/// The twin is the same dealer, which deals the same strings again.
#[test]
fn bytes_that_repeat_at_another_dealer_give_another_key() {
    let p = Profile::row(2, 3, 1, 2).unwrap();
    let (keys, known) = (set_up(&p, Long::Aes, Seeds::Fixed("next")).remove(0), known(&p));
    let by = |dealer, i| deal(&p, &keys.terms, &known.kems, (&keys.name, &[dealer; 64]), &[i; 64]).ok();
    let (i, one, other) = (1..).find_map(|i| Some((i, by(9, i)?, by(8, i)?))).unwrap();
    let parts =
        |b: &[u8]| [133..197, 197..229, 229..GROUP_BYTES, GROUP_BYTES + 1..b.len()].map(|r| b[r].to_vec());
    assert!(by(9, i).unwrap() == one);
    assert!(parts(&one[0]).iter().zip(parts(&other[0])).all(|(a, b)| *a != b));
}

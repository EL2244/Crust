//! A holder's test of a string that comes again.
mod common;

use common::OWNER;
use common::keys::Record;
use harness::seed::Seeds;
use seed_engine::hash;
use seed_engine::keys::{Keys, Long};
use yedoma::Abort;
use yedoma::import::{holds, keep, split, take};
use yedoma::key::{GROUP_BYTES, Share};
use yedoma::profile::Profile;

fn set_up(p: &Profile, seed: u8, j: usize) -> Keys {
    Record::dealt(p.n, Seeds::Run(0)).deal(&common::terms(p, Long::Aes), &[seed; 64]).remove(j)
}

/// These bytes with their digest, as each party that knows the name of a split can write them.
fn ended(b: &[u8]) -> Vec<u8> {
    let mut b = b.to_vec();
    hash::end("yedoma/string", &mut b);
    b
}

#[test]
fn a_string_that_comes_again_passes_on_the_stored_share_alone() {
    let (pk, sk) = common::stock_key(&[1; 32]);
    for p in [Profile::least(1), Profile::packed(1)] {
        let (own, record) = (set_up(&p, 1, 1), Record::dealt(p.n, Seeds::Run(0)));
        let strings = |fresh| {
            split(&p, &own.terms, (&record.kems, OWNER, &own.name), &keep(&sk), &[fresh; 64]).unwrap()
        };
        let (dealt, other) = (strings(2), strings(3));
        let known = || record.with(&own);
        let share = take(&p, (OWNER, &[]), known(), &pk, &dealt[1]).unwrap();
        let again = |b: &[u8]| take(&p, (OWNER, &[share.group().kid]), known(), &pk, b).err();
        assert!(again(&dealt[1]) == Some(Abort::Used) && holds(&share, &own, &dealt[1]));
        assert!(holds(&Share::decode(&share.encode()).unwrap(), &own, &dealt[1]));
        let (body, vectors) = (&dealt[1][..dealt[1].len() - 64], GROUP_BYTES + 65);
        assert!(holds(&share, &own, &ended(body)));
        // Both ends of the vectors modulo q and modulo p, and other lengths: take gives Used on each.
        for at in [vectors, vectors + 8095, vectors + 8096, body.len() - 1] {
            let mut b = body.to_vec();
            b[at] ^= 1;
            assert!(again(&ended(&b)) == Some(Abort::Used) && !holds(&share, &own, &ended(&b)), "{at}");
        }
        for b in [&body[..vectors], &body[..body.len() - 1], &[body, &[0]].concat()] {
            assert!(again(&ended(b)) == Some(Abort::Used) && !holds(&share, &own, &ended(b)));
        }
        // The profile, the holders, kid, rho, t and the number.
        for at in [0, 8, 72, 136, GROUP_BYTES - 1, GROUP_BYTES] {
            let mut b = body.to_vec();
            b[at] ^= 1;
            assert!(!holds(&share, &own, &ended(&b)), "{at}");
        }
        // A share does not keep the name of its split, so only take sees another one.
        let mut b = body.to_vec();
        b[GROUP_BYTES + 1] ^= 1;
        assert!(again(&ended(&b)) == Some(Abort::Order) && holds(&share, &own, &ended(&b)));
        // Another end, short strings, and the strings of another holder and of another split.
        let mut torn = dealt[1].to_vec();
        *torn.last_mut().unwrap() ^= 1;
        let short =
            [ended(&body[..vectors - 1]), ended(&body[..GROUP_BYTES]), ended(&[]), vec![0; 63], vec![]];
        for b in [&torn, body, &dealt[2], &other[1]].into_iter().chain(short.iter().map(|b| &b[..])) {
            assert!(!holds(&share, &own, b));
        }
        // Keys of another set-up and of another holder, and a torn store.
        assert!(!holds(&share, &set_up(&p, 2, 1), &dealt[1]) && !holds(&share, &set_up(&p, 1, 2), &dealt[1]));
        let mut stored = share.encode();
        *stored.last_mut().unwrap() ^= 1;
        assert!(!holds(&Share::decode(&stored).unwrap(), &own, &dealt[1]));
    }
}

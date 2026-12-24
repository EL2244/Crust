//! The holder's test of a string that comes again.
#[path = "common/record.rs"]
mod record;

use mldsa::Set::MlDsa65;
use nunatak_cores::Abort;
use nunatak_cores::import::{holds, keep, split, take};
use nunatak_cores::key::{GROUP_BYTES, Share};
use nunatak_cores::profile::{Form, Profile};
use record::Record;
use seed_engine::hash;
use seed_engine::keys::{Keys, Long, Terms};

const HEAD: usize = GROUP_BYTES + 65;

struct Import {
    p: Profile,
    pk: Vec<u8>,
    keys: Vec<Keys>,
    sent: Vec<Vec<u8>>,
    shares: Vec<Share>,
}

fn set_up(p: &Profile, seed: u8) -> Vec<Keys> {
    let terms = Terms { n: p.n, f: p.f, holders: [0; 64], long: Long::Aes, slots: p.slots };
    Record::dealt(p.n).deal(&terms, &[seed; 64])
}

fn import(p: Profile, keys: Vec<Keys>, fresh: u8) -> Import {
    let (mut pk, mut sk) = (vec![0; MlDsa65.pk_len()], vec![0; MlDsa65.sk_len()]);
    assert!(mldsa::keygen(MlDsa65, &[3; 32], &mut pk, &mut sk));
    let record = Record::dealt(p.n);
    let names = (&record.kems[..], &[9; 64], &keys[0].name);
    let sent = split(&p, &keys[0].terms, names, &keep(&sk), &[fresh; 64]).unwrap();
    let one = |(k, b): (&Keys, &Vec<u8>)| {
        let share = take(&p, (&[9; 64], &[]), record.with(k), &pk, b, &[2; 32]).unwrap();
        Share::decode(&share.encode()).unwrap()
    };
    let sent: Vec<Vec<u8>> = sent.iter().map(|b| b.to_vec()).collect();
    let shares = keys.iter().zip(&sent).map(one).collect();
    Import { p, pk, keys, sent, shares }
}

fn plain() -> Import {
    let p = Profile::row(Form::Exact, 1, 3, 3).unwrap();
    import(p, set_up(&p, 1), 1)
}

/// The string with a changed body, under its true end.
fn ended(b: &[u8], change: impl Fn(&mut Vec<u8>)) -> Vec<u8> {
    let mut b = b[..b.len() - 64].to_vec();
    change(&mut b);
    hash::end("nunatak-cores/string", &mut b);
    b
}

impl Import {
    /// What take and then holds give holder 0 on a string, once its share is stored.
    fn again(&self, b: &[u8]) -> (Option<Abort>, bool) {
        let (k, list) = (&self.keys[0], [self.shares[0].group().kid]);
        let end =
            take(&self.p, (&[9; 64], &list), Record::dealt(self.p.n).with(k), &self.pk, b, &[2; 32]).err();
        (end, holds(&self.shares[0], k, b))
    }

    /// Each share holds its own string on its own keys, and nothing else.
    fn pairs(&self) {
        for (j, share) in self.shares.iter().enumerate() {
            for (l, (k, b)) in self.keys.iter().zip(&self.sent).enumerate() {
                assert_eq!(holds(share, &self.keys[j], b), j == l, "{j} {l}");
                assert_eq!(holds(share, k, &self.sent[j]), j == l, "{j} {l}");
            }
        }
    }
}

#[test]
fn a_share_holds_its_own_string_alone() {
    plain().pairs();
    let p = Profile::packed(Form::Coarse, 2, 3).unwrap();
    import(p, set_up(&p, 1), 1).pairs();
}

#[cfg(feature = "sealed")]
#[test]
fn a_sealed_share_holds_its_own_string_alone() {
    use seed_engine::sealed::{Process, attach};
    let p = Profile::row(Form::Exact, 1, 3, 3).unwrap().with_seals();
    let seal = |k: Keys| attach(k, &[4; 32], &mut Process::new(&[0; 64])).unwrap();
    let all = import(p, set_up(&p, 1).into_iter().map(seal).collect(), 1);
    all.pairs();
    assert!(!holds(&all.shares[0], &set_up(&p, 1)[0], &all.sent[0]));
}

/// take gives Used on all strings of the true length, so holds alone tells them from the true one.
#[test]
fn other_vectors_under_a_listed_kid_are_refused_beside_the_true_ones() {
    let all = plain();
    let (b, used) = (&all.sent[0], Some(Abort::Used));
    assert_eq!([all.again(b), all.again(&ended(b, |_| ()))], [(used, true); 2]);
    let last = b.len() - 65;
    for at in (HEAD..last).step_by(997).chain([last]) {
        assert_eq!(all.again(&ended(b, |x| x[at] ^= 1)), (used, false), "{at}");
    }
    let other = ended(b, |x| x[HEAD..].copy_from_slice(&all.sent[1][HEAD..last + 1]));
    let (less, more) = (ended(b, |x| x.truncate(last)), ended(b, |x| x.push(0)));
    assert_eq!(all.again(&other), (used, false));
    for other in [less, more, ended(b, |x| x.truncate(HEAD))] {
        assert_eq!(all.again(&other), (Some(Abort::Malformed), false));
    }
}

#[test]
fn another_group_or_number_is_refused_and_the_name_is_left_to_take() {
    let all = plain();
    for at in [1, 4, 68, 132, 164, GROUP_BYTES - 1, GROUP_BYTES] {
        assert!(!all.again(&ended(&all.sent[0], |x| x[at] ^= 1)).1, "{at}");
    }
    for at in [GROUP_BYTES + 1, HEAD - 1] {
        assert_eq!(all.again(&ended(&all.sent[0], |x| x[at] ^= 1)), (Some(Abort::Order), true));
    }
    let second = import(all.p, set_up(&all.p, 1), 2);
    assert!(!all.again(&second.sent[0]).1 && second.again(&second.sent[0]).1);
}

#[test]
fn torn_and_short_strings_are_refused() {
    let all = plain();
    let b = &all.sent[0];
    for at in [GROUP_BYTES + 1, b.len() - 64, b.len() - 1] {
        let mut torn = b.clone();
        torn[at] ^= 1;
        assert_eq!(all.again(&torn), (Some(Abort::Malformed), false), "{at}");
    }
    for len in [0, 1, 63, 64, 65, GROUP_BYTES, HEAD - 1] {
        assert_eq!(all.again(&b[..len]), (Some(Abort::Malformed), false), "{len}");
        assert_eq!(all.again(&ended(b, |x| x.truncate(len))), (Some(Abort::Malformed), false), "{len}");
    }
}

/// The string holds the vectors of these shares, so only the test on the keys can refuse.
#[test]
fn a_share_that_does_not_fit_its_keys_holds_nothing() {
    let all = plain();
    let (share, keys, b) = (&all.shares[0], &all.keys[0], &all.sent[0]);
    assert!(holds(share, keys, b) && !holds(share, &set_up(&all.p, 2)[0], b));
    let changed = |at: usize| {
        let mut stored = share.encode();
        stored[at] ^= 1;
        Share::decode(&stored).unwrap()
    };
    let end = share.stored_bytes();
    for at in [GROUP_BYTES + 1, end - 65, end - 1] {
        assert!(!holds(&changed(at), keys, b), "{at}");
    }
    // A torn store beside a string with the same change.
    let at = 11 * 736 + 32 * 256;
    assert!(!holds(&changed(GROUP_BYTES + 33 + at), keys, &ended(b, |x| x[HEAD + at] ^= 1)));
}

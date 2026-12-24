//! The authentication of round 1. V is the honest party that the adversary aims at, L the other honest party and C
//! the corrupt one, which runs the network and cannot sign for L. The callers here sign and check a part of each
//! message, and the control is a caller that signs and checks it whole. Each play runs on the numberings that suit it.
use attacks_nunatak::group::ROLES;
use attacks_nunatak::runs::{Setting, Whole, with_digest_of};
use attacks_nunatak::wire::{self, Heard};
use attacks_nunatak::{judge, report};
use harness::seed::{Seeds, fixed};
use kem::Set::MlKem1024;
use mldsa::Xof;
use nunatak::Abort;
use nunatak::hash::Key;
use nunatak::keygen::{Bound, HEAD, S1_LEN};
use rayon::prelude::*;
use std::collections::{HashMap, HashSet};

/// What the signatures of a caller cover.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Cover {
    Whole,
    Ciphertexts,
    Apart,
    Head,
}

/// A message of round 1 with its signatures.
#[derive(Clone, Default)]
struct Signed {
    message: Vec<u8>,
    tokens: Vec<Vec<u8>>,
}

fn parts(cover: Cover, message: &[u8]) -> Vec<&[u8]> {
    match cover {
        Cover::Whole => vec![message],
        Cover::Ciphertexts => vec![&message[HEAD..]],
        Cover::Apart => vec![&message[..HEAD], &message[HEAD..]],
        Cover::Head => vec![&message[..HEAD]],
    }
}

fn sign(s: &Setting, cover: Cover, i: usize, message: &[u8]) -> Signed {
    let tokens = parts(cover, message).into_iter().map(|part| s.links.token(i, part)).collect();
    Signed { message: message.to_vec(), tokens }
}

/// The own message of V, which V does not check.
fn unsigned(message: &[u8]) -> Signed {
    Signed { message: message.to_vec(), tokens: Vec::new() }
}

fn by_number<T: Clone + Default>(three: [(usize, &T); 3]) -> [T; 3] {
    let mut out: [T; 3] = Default::default();
    three.into_iter().for_each(|(i, x)| out[i] = x.clone());
    out
}

/// V checks and takes the messages of L and C. The adversary then sends V all later messages of both, from the own
/// seed of C and the shared secret that it has for the link of V and L. It gives whether it signs under the key of V.
fn lead(s: &Setting, cover: Cover, [v, l, c]: [usize; 3], state: Bound, seen: Seen) -> Result<bool, Abort> {
    let Seen { hello, signed, secret } = seen;
    let holds = |i: usize| {
        let parts = parts(cover, &signed[i].message);
        parts.len() == signed[i].tokens.len()
            && parts.iter().zip(&signed[i].tokens).all(|(part, token)| s.links.holds(i, part, token))
    };
    if !holds(l) || !holds(c) {
        return Err(Abort::Mac);
    }
    let (state, _) = state.checked(&signed[l.min(c)].message, &signed[l.max(c)].message)?;
    let heard = s.heard(&hello, &signed.map(|x| x.message));
    let pairs = heard.pairs(&[(l, heard.secret(&s.own(c, 9), c, v)), (c, secret(&heard)), (v, [0; 32])]);
    let share = Whole::new(&pairs, ROLES).lead(v, state)?;
    Ok(judge::signs(share.pk(), &pairs.key()[..S1_LEN]))
}

/// What V is shown in rounds 0 and 1, and how the adversary forms the secret of V and L.
struct Seen<'a> {
    hello: [Vec<u8>; 3],
    signed: [Signed; 3],
    secret: &'a dyn Fn(&Heard) -> Key,
}

fn tally(outcomes: Vec<Result<bool, Abort>>) -> String {
    let word = |o: &Result<bool, Abort>| match o {
        Ok(true) => "key".to_string(),
        Ok(false) => "no key".to_string(),
        Err(why) => format!("{why:?}"),
    };
    outcomes.iter().map(word).collect::<Vec<String>>().join(", ")
}

fn setting() -> Setting {
    Setting::generation(ROLES, Seeds::Fixed("attacks-nunatak/links"))
}

/// The message of round 1 that L signed in an earlier run with the two others.
fn earlier(s: &Setting, cover: Cover, l: usize) -> Signed {
    sign(s, cover, l, &s.opened([(1, 1); 3]).signed[l][..HEAD + 1568 * l])
}

/// No seed leaks. The network sends V a broadcast of its own in the name of a lower L, so V encapsulates to the
/// network. It puts a head on V's digest before the ciphertexts that L signed in an earlier run. Party 0 has none,
/// and signed the empty string.
#[test]
fn signatures_that_leave_out_the_head() {
    let s = setting();
    let stranger = Setting::generation(ROLES, Seeds::Fixed("attacks-nunatak/links/stranger"));
    for (cover, expected) in [(Cover::Ciphertexts, "key, key, key"), (Cover::Whole, "Mac, Mac, Mac")] {
        let play = |[v, l, c]: [usize; 3]| {
            let ((sv, hv), (sc, hc)) = (s.start(v, (2, 2)), s.start(c, (9, 9)));
            let hello = by_number([(v, &hv), (l, &stranger.start(l, (0, 0)).1), (c, &hc)]);
            let ((bv, mv), (_, mc)) = (s.bind(v, sv, &hello), s.bind(c, sc, &hello));
            let old = earlier(&s, cover, l);
            let joined = Signed { message: with_digest_of(l, &old.message, &mv), tokens: old.tokens };
            let signed = by_number([(v, &unsigned(&mv)), (l, &joined), (c, &sign(&s, cover, c, &mc))]);
            let secret = |heard: &Heard| heard.secret(&stranger.own(l, 0), l, v);
            lead(&s, cover, [v, l, c], bv, Seen { hello, signed, secret: &secret })
        };
        let outcomes = [[1, 0, 2], [2, 0, 1], [2, 1, 0]].into_iter().map(play).collect();
        report(&format!("an old signature on ciphertexts, cover {cover:?}"), &tally(outcomes), expected);
    }
}

/// The own seed of a higher L in an earlier run has leaked. The fresh seed of V repeats at a later clock, so V keeps
/// its encapsulation keys, and L draws anew. The network joins the old ciphertexts of L to its new head, or carries
/// the new message or the old one as it is. The new one passes at the caller, and V then refuses a later tag.
#[test]
fn signatures_on_head_and_ciphertexts_apart() {
    let s = setting();
    for (cover, which, expected) in [
        (Cover::Apart, "joined", "key, key, key"),
        (Cover::Whole, "joined", "Mac, Mac, Mac"),
        (Cover::Whole, "new", "Mac, Mac, Mac"),
        (Cover::Whole, "old", "Order, Order, Order"),
    ] {
        let play = |[v, l, c]: [usize; 3]| {
            let [(sv, hv), (sl, hl), (sc, hc)] =
                [(v, (1, 2)), (l, (4, 4)), (c, (9, 9))].map(|(i, n)| s.start(i, n));
            let hello = by_number([(v, &hv), (l, &hl), (c, &hc)]);
            let [(bv, mv), (_, ml), (_, mc)] = [(v, sv), (l, sl), (c, sc)].map(|(i, x)| s.bind(i, x, &hello));
            let (old, new) = (earlier(&s, cover, l), sign(&s, cover, l, &ml));
            let message = [&new.message[..HEAD], &old.message[HEAD..]].concat();
            let tokens = new.tokens.iter().take(1).chain(old.tokens.iter().skip(1)).cloned().collect();
            let from_l = match which {
                "joined" => Signed { message, tokens },
                "new" => new,
                _ => old,
            };
            let signed = by_number([(v, &unsigned(&mv)), (l, &from_l), (c, &sign(&s, cover, c, &mc))]);
            let secret = |heard: &Heard| heard.secret(&s.own(l, 1), l, v);
            lead(&s, cover, [v, l, c], bv, Seen { hello, signed, secret: &secret })
        };
        let outcomes = [[0, 1, 2], [0, 2, 1], [1, 2, 0]].into_iter().map(play).collect();
        report(&format!("the {which} message of L, cover {cover:?}"), &tally(outcomes), expected);
    }
}

/// No seed leaks. The network puts its own ciphertext for a lower V behind the head that L signed in this run.
#[test]
fn signatures_that_leave_out_the_ciphertexts() {
    let s = setting();
    for (cover, expected) in [(Cover::Head, "key, key, key"), (Cover::Whole, "Mac, Mac, Mac")] {
        let play = |[v, l, c]: [usize; 3]| {
            let [(sv, hv), (sl, hl), (sc, hc)] = [(v, 2), (l, 2), (c, 9)].map(|(i, n)| s.start(i, (n, n)));
            let hello = by_number([(v, &hv), (l, &hl), (c, &hc)]);
            let [(bv, mv), (_, ml), (_, mc)] = [(v, sv), (l, sl), (c, sc)].map(|(i, x)| s.bind(i, x, &hello));
            let ek = &hello[v][32 + 1568 * (l - v - 1)..][..1568];
            let (ciphertext, shared) = kem::encapsulate(MlKem1024, ek, &[5; 32]).unwrap();
            let mut changed = sign(&s, cover, l, &ml);
            changed.message[HEAD + 1568 * v..][..1568].copy_from_slice(&ciphertext);
            let signed = by_number([(v, &unsigned(&mv)), (l, &changed), (c, &sign(&s, cover, c, &mc))]);
            lead(&s, cover, [v, l, c], bv, Seen { hello, signed, secret: &|_| *shared })
        };
        let outcomes = [[0, 1, 2], [0, 2, 1], [1, 2, 0]].into_iter().map(play).collect();
        report(&format!("a ciphertext of the network, cover {cover:?}"), &tally(outcomes), expected);
    }
}

/// The first four bytes of a run digest, with the fresh string that gave it.
type Short = ([u8; 4], Key);

/// The first four bytes of the run digest for count fresh strings of party 2, after these two broadcasts.
fn short_digests(s: &Setting, first: &[u8], second: &[u8], label: &str, count: u64) -> Vec<Short> {
    let start = Xof::sha3_512().with(&wire::digest_head(s.job, &s.links.keys)).with(first).with(second);
    let one = |i| {
        let string: Key = fixed(label, i);
        (start.clone().with(&string).digest64()[..4].try_into().unwrap(), string)
    };
    (0..count).into_par_iter().map(one).collect()
}

/// The calls of the hash, in both lists together, up to the first pair that agrees on the first bytes.
fn calls_to_a_collision(a: &[Short], b: &[Short], bytes: usize) -> usize {
    let (mut seen_a, mut seen_b) = (HashSet::new(), HashSet::new());
    let met = |(x, y): (&Short, &Short)| {
        seen_a.insert(x.0[..bytes].to_vec());
        seen_b.insert(y.0[..bytes].to_vec());
        seen_a.contains(&y.0[..bytes]) || seen_b.contains(&x.0[..bytes])
    };
    2 * (a.iter().zip(b).position(met).unwrap() + 1)
}

/// No seed leaks, and signatures cover whole messages. V = 1 is shown an encapsulation key of the network in the name
/// of L = 0. C = 2 seeks one fresh string for the view of V and one for that of L, on which the first four bytes of
/// both digests agree. L signs its own digest. A search on n bits takes about 2^(n / 2 + 1) calls in the mean,
/// and each printed count is one draw.
#[test]
fn a_collision_of_run_digests() {
    let (s, [v, l, c]) = (setting(), [1, 0, 2]);
    let stranger = Setting::generation(ROLES, Seeds::Fixed("attacks-nunatak/links/stranger"));
    let [(sv, hv), (sl, hl), (sc, _)] = [(v, 2), (l, 2), (c, 9)].map(|(i, n)| s.start(i, (n, n)));
    let false_l = stranger.start(l, (0, 0)).1;
    let toward_l = short_digests(&s, &hl, &hv, "L", 1 << 17);
    let toward_v = short_digests(&s, &false_l, &hv, "V", 1 << 17);
    let calls = [2, 3, 4].map(|bytes| calls_to_a_collision(&toward_l, &toward_v, bytes));
    report("calls to a collision on 16, 24 and 32 bits", &format!("{calls:?}"), "[248, 8554, 58880]");
    let toward_l: HashMap<[u8; 4], Key> = toward_l.into_iter().collect();
    let (short, string) = toward_v.iter().find(|x| toward_l.contains_key(&x.0)).expect("a collision");
    let (_, ml) = s.bind(l, sl, &[hl, hv.clone(), toward_l[short].to_vec()]);
    let hello = [false_l, hv, string.to_vec()];
    let ((bv, mv), (_, mc)) = (s.bind(v, sv, &hello), s.bind(c, sc, &hello));
    let from_c = sign(&s, Cover::Whole, c, &with_digest_of(c, &mc, &mv));
    let signed = [sign(&s, Cover::Whole, l, &ml), unsigned(&mv), from_c];
    let secret = |heard: &Heard| heard.secret(&stranger.own(l, 0), l, v);
    let outcome = lead(&s, Cover::Whole, [v, l, c], bv, Seen { hello, signed, secret: &secret });
    report("after the collision on 32 bits", &tally(vec![outcome]), "Order");
}

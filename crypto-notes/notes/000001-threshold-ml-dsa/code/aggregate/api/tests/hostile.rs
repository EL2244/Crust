//! CheckInner and CheckMiddle read bytes from another party. In each form but the main one, whose test is among those
//! of the provers, altered bytes cause no panic, and none is accepted.
mod common;
use aggregate::*;
use common::*;
use core::sync::atomic::{AtomicUsize, Ordering::Relaxed};

static PANICS: AtomicUsize = AtomicUsize::new(0);

/// Changes each byte of the head and 200 others, fills tails, and cuts and pads. A check catches a panic and refuses,
/// so a hook counts them.
fn refuses(honest: &[u8], taken: impl Fn(&[u8]) -> bool) {
    static HOOK: std::sync::Once = std::sync::Once::new();
    HOOK.call_once(|| {
        let before = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            PANICS.fetch_add(1, Relaxed);
            before(info)
        }))
    });
    assert!(taken(honest));
    let n = honest.len();
    let tried = |what: &str, at: usize, change: &dyn Fn(&mut Vec<u8>)| {
        let mut bytes = honest.to_vec();
        change(&mut bytes);
        assert!(bytes == honest || !taken(&bytes), "{what} {at}")
    };
    (0..64).chain((64..n).step_by(n / 200)).for_each(|i| tried("a bit", i, &|b| b[i] ^= 1 << (i % 8)));
    (0..=255).for_each(|x| (0..2).for_each(|i| tried("a first byte", i, &|b| b[i] = x)));
    for from in [0, 2, 64, 1000, n / 4, n / 2, n - 8] {
        [0, 1, 0x80, 0xff].into_iter().for_each(|x| tried("a tail", from, &|b| b[from..].fill(x)))
    }
    [0, 1, 2, 33, n - 8, n - 1, n + 1, n + 8]
        .into_iter()
        .for_each(|k| tried("a length", k, &|b| b.resize(k, 0)));
    assert_eq!(PANICS.load(Relaxed), 0)
}
/// The list of six keys, and an inner proof for each given index.
macro_rules! proved {
    ($form:ident, $m:ident, $indices:expr) => {{
        let (keys, t) = (signers(3, 6), text(b"yes"));
        let listed = $form::register(&list(&keys), drawn(), &Threads).unwrap();
        let mut prover = $form::Prover::new(&listed, threads()).unwrap();
        let inner = $indices.map(|i: usize| {
            let sig = keys[i].sign(&t.ctx, &t.body);
            prover.prove_inner(&[$form::check_signature(&listed, &$m, i as u32, &sig).unwrap()]).unwrap()
        });
        ($form::Aggregator::new(listed.header(), threads()).unwrap(), inner)
    }};
}

#[test]
#[cfg_attr(not(target_feature = "avx512vbmi2"), ignore = "takes minutes without vector instructions")]
fn ring() {
    let m = message(&text(b"yes"));
    let (aggregator, [inner]) = proved!(ring, m, [4]);
    refuses(&inner, |b| aggregator.check_inner(&m, b).is_ok());
    let pairs = pair_list(&[1, 4], &|_| text(b"yes"));
    refuses(&inner, |b| aggregator.check_inner(&pairs, b).is_ok())
}

#[test]
#[cfg_attr(not(target_feature = "avx512vbmi2"), ignore = "takes minutes without vector instructions")]
fn level3() {
    let m = message(&text(b"yes"));
    let (aggregator, [inner]) = proved!(level3, m, [4]);
    refuses(&inner, |b| aggregator.check_inner(&m, b).is_ok())
}

#[test]
#[cfg_attr(not(target_feature = "avx512vbmi2"), ignore = "takes minutes without vector instructions")]
fn tree() {
    let m = message(&text(b"yes"));
    let (aggregator, inner) = proved!(tree, m, [0, 1]);
    refuses(&inner[0], |b| aggregator.check_inner(&m, b).is_ok());
    let wraps = inner.map(|b| aggregator.wrap(&aggregator.check_inner(&m, &b).unwrap()).unwrap());
    let [x, y] = wraps.each_ref().map(|b| aggregator.check_middle(&m, b).unwrap());
    let [straight, crossed] =
        [tree::Order::Straight, tree::Order::Crossed].map(|o| aggregator.join(&x, &y, o).unwrap());
    for middle in [&wraps[0], &straight, &crossed] {
        refuses(middle, |b| aggregator.check_middle(&m, b).is_ok())
    }
}

#[test]
#[cfg_attr(not(target_feature = "avx512vbmi2"), ignore = "takes minutes without vector instructions")]
fn any_keys() {
    use any_keys::{Aggregator, Message, Prover, Signed};
    let keys = signers(3, 2);
    let held = entries(&keys, |_| text(b"yes"));
    let both: Vec<_> = held.iter().map(|x| (&x.0, &x.1)).collect();
    let made = [0, 1].map(|i| {
        let pair = (keys[i].public_key().try_into(), keys[i].sign(b"cases", b"yes").try_into());
        (pair.0.unwrap(), pair.1.unwrap())
    });
    let signed = [0, 1].map(|i| Signed { pk: &made[i].0, message: &held[i].1, sig: &made[i].1 });
    let inner = Prover::new(6, threads()).unwrap().prove_inner(&signed).unwrap();
    let aggregator = Aggregator::new(threads()).unwrap();
    refuses(&inner, |b| aggregator.check_inner(&both, b).is_ok());
    let verdict = |entries: &[_], b: &[u8]| aggregator.check_inner(entries, b).err();
    let refused = Some(Refusal::Proof(Failure::Check(Check::InnerProof)));
    for len in [0, 1, inner.len() - 8, inner.len() - 1] {
        assert_eq!(verdict(&both, &inner[..len]), Some(Refusal::Length))
    }
    assert_eq!(verdict(&both, &[&inner[..], &[0; 8]].concat()), Some(Refusal::Length));
    assert_eq!(verdict(&both, &[&[8], &inner[1..]].concat()), Some(Refusal::Length), "another size");
    assert_eq!(verdict(&both, &[&[7], &inner[1..]].concat()), refused, "no such size");
    assert_eq!(verdict(&[], &inner), Some(Refusal::Bitmap));
    assert_eq!(verdict(&[both[0]; 49], &inner), Some(Refusal::Bitmap));
    assert_eq!([verdict(&[both[0]; 48], &inner), verdict(&both[..1], &inner)], [refused; 2]);
    let long = Message::new(b"", &vec![0; 136 << 16]).unwrap();
    assert_eq!(verdict(&[(both[0].0, &long)], &inner), refused);
    assert_eq!(verdict(&[(both[0].0, &long); 2], &inner), Some(Refusal::Unsupported));
    assert_eq!(PANICS.load(Relaxed), 0)
}

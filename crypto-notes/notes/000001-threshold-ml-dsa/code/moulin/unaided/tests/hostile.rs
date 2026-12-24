//! One altered message in one session: it causes no panic, and it either ends the session or leaves a result that
//! still serves. HOSTILE_LIST=1 with --nocapture lists the changes that a session bore.
mod common;

use common::{Ended, Group, STANDARD, batch, keygen, last_signers, lucky, reshare, sign, spend};
use harness::hostile::{Watch, campaign};
use harness::seed::Seeds;
use harness::{Meter, stock};
use moulin_unaided::Crs;
use moulin_unaided::engine::{Engine, Plain};
use std::cell::RefCell;
use std::collections::HashMap;

#[global_allocator]
static WATCH: Watch = Watch;

const MESSAGE: &[u8] = b"the message that the signers approve";

/// A network that alters nothing, for the sessions around the one under test.
fn calm() -> Meter {
    Meter::new(7).with_threaded_parties()
}

/// A key of 2 of 3 with the number of the key generation that made it. Each thread makes it once for each seed and engine.
struct Start {
    crs: Crs,
    group: Group,
    number: u64,
}

fn started<E: Engine + Send, T>(seeds: Seeds, work: impl FnOnce(&mut Crs, &Group, u64) -> T) -> T {
    thread_local!(static KEPT: RefCell<HashMap<([u8; 8], &'static str), Start>> = RefCell::default());
    KEPT.with_borrow_mut(|kept| {
        let start = kept.entry((seeds.get("start", 0, 0), std::any::type_name::<E>())).or_insert_with(|| {
            let mut crs = Crs::new();
            let made =
                |n| keygen::<E>(&mut calm(), &mut crs, (2, 3), STANDARD, seeds, n).map(|group| (group, n));
            let (group, number) = lucky(made).expect("a key");
            Start { crs, group, number }
        });
        work(&mut start.crs, &start.group, start.number)
    })
}

/// A group that came out of an altered session must still sign.
fn serves(crs: &mut Crs, group: &Group, seeds: Seeds) {
    assert!(
        group.shares.iter().all(|share| share.group_key().write() == group.key.write()),
        "parties hold one key"
    );
    spend::<Plain>(&mut calm(), crs, group, 1, 4, seeds).expect("the shares sign");
}

#[test]
fn key_generation() {
    keying::<Plain>();
}

fn keying<E: Engine + Send>() {
    let run = |meter: &mut Meter, seeds: Seeds| {
        started::<E, _>(seeds, |crs, honest, number| {
            let group = keygen::<E>(meter, crs, (2, 3), STANDARD, seeds, number)?;
            assert_eq!(group.key.public_key(), honest.key.public_key(), "an altered run gives another key");
            serves(crs, &group, seeds);
            Ok::<_, Ended>(())
        })
    };
    campaign(|| Meter::new(7), run).assert_clean();
}

/// A batch may bear an error in the masked w or in a product that only an online round reads. Its attempts then give
/// no false signature.
#[test]
fn preprocessing() {
    preparing::<Plain>();
}

fn preparing<E: Engine + Send>() {
    let run = |meter: &mut Meter, seeds: Seeds| {
        started::<E, _>(seeds, |crs, group, _| {
            let mut ready = batch::<E>(meter, crs, group, &last_signers(group), 4, seeds, 0)?;
            for number in ready.coordinator.left() {
                for signature in sign(&mut calm(), &mut ready, &[number], MESSAGE)? {
                    stock::assert_verifies(group.key.public_key(), b"", MESSAGE, &signature);
                }
            }
            Ok::<_, Ended>(())
        })
    };
    campaign(|| Meter::new(7), run).assert_clean();
}

/// The online rounds on an attempt that passes. An altered run gives the honest signature or none.
#[test]
fn signing() {
    type Passing = (u64, u8, Vec<u8>);
    thread_local!(static PASSING: RefCell<HashMap<[u8; 8], Passing>> = RefCell::default());
    let run = |meter: &mut Meter, seeds: Seeds| {
        started::<Plain, _>(seeds, |crs, group, _| {
            let mut ready =
                |n| batch::<Plain>(&mut calm(), crs, group, &last_signers(group), 4, seeds, n).unwrap();
            let mut signs = |n| {
                let mut honest = ready(n);
                let first = honest.coordinator.left()[0];
                Some((n, first, sign(&mut calm(), &mut honest, &[first], MESSAGE).unwrap().pop()?))
            };
            let find = || (0..16).find_map(&mut signs).expect("some attempt passes");
            let (n, first, honest) = PASSING
                .with_borrow_mut(|kept| kept.entry(seeds.get("start", 0, 0)).or_insert_with(find).clone());
            let signed = sign(meter, &mut ready(n), &[first], MESSAGE)?.pop();
            assert_eq!(
                signed.ok_or(Ended::Nothing("no signature"))?,
                honest,
                "an altered run gives another signature"
            );
            Ok::<_, Ended>(())
        })
    };
    campaign(|| Meter::new(7), run).assert_clean();
}

#[test]
fn resharing() {
    moving::<Plain>();
}

fn moving<E: Engine + Send>() {
    let run = |meter: &mut Meter, seeds: Seeds| {
        started::<E, _>(seeds, |crs, old, _| {
            let new = reshare::<E>(meter, crs, old, &[1, 3], (2, 3), seeds, 0)?;
            assert_eq!(new.key.public_key(), old.key.public_key());
            serves(crs, &new, seeds);
            Ok::<_, Ended>(())
        })
    };
    campaign(|| Meter::new(7), run).assert_clean();
}

/// The three sessions of the engine again, on the wire form of carries.
#[cfg(feature = "carries")]
mod by_carries {
    use moulin_unaided::engine::PlainCarried;

    #[test]
    fn key_generation() {
        super::keying::<PlainCarried>();
    }

    #[test]
    fn preprocessing() {
        super::preparing::<PlainCarried>();
    }

    #[test]
    fn resharing() {
        super::moving::<PlainCarried>();
    }
}

//! Keys, starts and the last steps that the plays on set-ups share. A test names the crate under attack real, and its
//! own root holds the build of the cheater.
use real::zq::{Zq, lagrange};

pub const KEY: [u8; 64] = [7; 64];

/// The pair keys of a party, with its own key at its own place.
pub fn pairs(parties: usize, i: usize) -> Vec<[u8; 32]> {
    let pair = |j: usize| harness::seed::fixed("attacks-glaze/pair", (64 * i.min(j) + i.max(j)) as u64);
    (0..parties).map(pair).collect()
}

/// A start on the set-up of a build that runs on the lattice engine.
#[allow(unused_macros)]
macro_rules! on_engine {
    ($build:ident, $member:expr, $request:expr, $task:expr, $crs:expr, $count:expr, $fresh:expr) => {{
        use $build::setup::{Party, Step};
        let started = Party::<Lattice>::start($crs, &$member, &$request, $task, $count, $fresh);
        let ((mut party, first), crs) = (started.expect("a start"), $crs);
        let step = move |reply: &[u8]| match party.round(crs, reply).map_err(|e| format!("{e:?}"))? {
            Step::Send(message) => Ok(Said::Send(message)),
            Step::Done(store) => {
                let (store, marks) = store.write();
                Ok(Said::Stored([store.to_vec(), marks]))
            }
        };
        (first, Box::new(step) as Box<_>)
    }};
}

/// The same on modules.
#[allow(unused_macros)]
macro_rules! on_modules {
    ($build:ident, $member:expr, $request:expr, $task:expr, $count:expr, $fresh:expr) => {{
        use $build::setup::{Party, Step};
        let (mut party, first) = Party::start(&$member, &$request, $task, $count, $fresh).expect("a start");
        let step = move |reply: &[u8]| match party.round(reply).map_err(|e| format!("{e:?}"))? {
            Step::Send(message) => Ok(Said::Send(message)),
            Step::Done(made) => {
                let files = made.files();
                Ok(Said::Stored([files.store.to_vec(), files.marks]))
            }
        };
        (first, Box::new(step) as Box<_>)
    }};
}

/// The coordinator of the crate.
macro_rules! hub {
    ($new:expr) => {{
        let mut hub = $new.0;
        Box::new(move |messages: &[Vec<u8>]| {
            let taken = messages.iter().enumerate().try_for_each(|(p, m)| hub.take(p, m));
            taken.and_then(|()| hub.close()).map_err(|e| format!("{e:?}"))
        }) as Box<_>
    }};
}

/// The engine key from the shares of two parties, at T = 2.
pub fn key(set: [usize; 2], shares: [&[Zq]; 2]) -> Vec<Zq> {
    let weights = [lagrange(&set, 0, 0), lagrange(&set, 1, 0)];
    (0..shares[0].len()).map(|x| weights[0] * shares[0][x] + weights[1] * shares[1][x]).collect()
}

/// The judge's key, from two honest partners. Its entries are short.
pub fn true_key(set: [usize; 2], shares: [&[Zq]; 2]) -> Vec<Zq> {
    let out = key(set, shares);
    assert!(out.iter().all(|x| (*x + Zq::from_i64(128)).value().bits() <= 8));
    out
}

/// Whether the cheater grows or holds the base transfers toward party 0.
pub fn role(cheater: usize) -> &'static str {
    if cheater % 2 == 1 { "a grower" } else { "a holder" }
}

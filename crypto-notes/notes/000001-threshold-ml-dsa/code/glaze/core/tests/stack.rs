//! The dealer, a load, the check and the seed of a list leave no secret on the stack, but for results by value.
#![cfg(target_os = "linux")]
#[path = "../../../common/ct/tests/support/left.rs"]
mod left;
use glaze::check::{self, Steps};
use glaze::fips::Public;
use glaze::key::{self, Rest};
use glaze::list::{self, List};
use glaze::{dealer, params, session};
use glaze_proof::Params;

#[test]
fn a_deal_wipes_its_frames() {
    let row = glaze::params::row(8, 8).unwrap();
    let plain = left::left(|| drop(dealer::deal_for(row, Params::level192(), &[1; 32])));
    assert!(plain.wiped(), "{plain:?}");
    // Values of the public key stay below the wipe.
    let list = List::new(&list::row(17).unwrap(), &[17, 112], &[]).unwrap();
    let listed = left::left(|| drop(dealer::deal_listed(&list, Params::level192(), &[7; 32])));
    assert!(listed.short == 0, "{listed:?}");
}

/// A set whose shares miss the key is refused after the deepest call on secrets.
#[test]
fn a_refused_set_wipes_its_frames() {
    let row = params::row(8, 8).unwrap();
    let (group, keys) =
        (0..8).find_map(|s| dealer::deal_for(row, Params::level192(), &[s; 32]).ok()).unwrap();
    let member = |k: &session::Key| {
        let (mut share, pairs) = (k.share.clone(), k.pairs.clone());
        share[0][0] += 1;
        dealer::Member { id: k.id, rest: share.clone(), share, scale: 1, pairs }
    };
    let p = group.public();
    let t1: Vec<[i64; 256]> = p.t1.iter().map(|x| x.map(i64::from)).collect();
    let mut given =
        Some((Public::from_parts(p.format, p.rho, &t1, &p.t0), keys.iter().map(member).collect()));
    let refused = left::left(|| {
        let (public, members) = given.take().unwrap();
        assert!(dealer::assemble(row, Params::level192(), public, None, members).is_err());
    });
    // Some 70 kB of values of the public key stay below the wipe.
    assert!(refused.short == 0 && refused.bytes < 90_000, "{refused:?}");
}

#[test]
fn a_load_and_a_check_wipe_their_frames() {
    let list = List::new(&list::row(17).unwrap(), &[17, 112], &[]).unwrap();
    let (public, mut entries) = dealer::deal_listed(&list, Params::level192(), &[7; 32]).unwrap();
    let (g, mut entry) = (session::key_name(&public), entries[0].pop());
    let rest = Rest { x: entries[0][0].rest.clone(), scale: 1 };
    let load = left::left(|| assert!(list::load(&g, &list, entry.take().unwrap()).is_ok()));
    assert!(load.wiped() && load.bytes < 256, "{load:?}");
    // The check gives kappa and Gamma by value.
    let (d, mut steps) = (params::derive(&list::row(17).unwrap()), Steps { upper: [0; 3], target: [0; 128] });
    let run = left::left(|| assert!(check::run(&d, &rest, &mut steps).is_ok()));
    assert!(run.bytes < 4096 && run.short <= 3, "{run:?}");
}

/// Calls f below the part of the stack that is not read, so that small frames show too.
#[inline(never)]
fn deeper(f: &mut dyn FnMut()) {
    let room = [0u8; 4096];
    std::hint::black_box(&room);
    f();
    std::hint::black_box(&room);
}

#[test]
fn a_verdict_and_a_taking_wipe_their_frames() {
    let row = params::row(8, 8).unwrap();
    let deal = |s| dealer::deal_for(row, Params::level192(), &[s; 32]).ok();
    let (d, keys) = (params::derive(&row), (0..8).find_map(deal).unwrap().1);
    let t = &keys[0].tested;
    let verdict = left::left(|| deeper(&mut || assert!(key::passes(&row, &d, &t.rest).is_ok())));
    assert!(verdict.wiped() && verdict.bytes < 256, "{verdict:?}");
    let half = Box::new(std::array::from_fn(|i| t.kappa[i]));
    let take = || {
        key::from_dealer(
            &row,
            &d,
            Rest { x: t.rest.x.clone(), scale: 1 },
            &half,
            t.variances,
            t.bound,
            list::VERSION,
        )
    };
    let taken = left::left(|| deeper(&mut || assert!(take().is_ok())));
    // The frames that free the rest stay, with addresses and sizes: up to 256 bytes on AArch64.
    assert!(taken.short == 0 && taken.bytes < 320, "{taken:?}");
    // The control: design leaves kappa and Gamma with its caller.
    let given = left::left(|| deeper(&mut || assert!(key::design(&row, &d, &t.rest).is_ok())));
    assert!(given.bytes > 1024, "{given:?}");
}

#[test]
fn the_seed_of_a_list_wipes_its_frames() {
    let list = List::new(&list::row(17).unwrap(), &[17, 112], &[]).unwrap();
    let (fresh, mut out) = (Box::new([7; 32]), Box::new([0; 64]));
    let seeded = left::left(|| deeper(&mut || list.seed(&fresh, &mut out)));
    assert!(*out != [0; 64] && seeded.bytes < 128, "{seeded:?}");
}

//! Signing on real batches, under the stock verifiers.
mod common;

use common::{Fail, World};
use harness::Meter;
use harness::meter::Phase;
use harness::seed::Seeds;
use seed_engine::keys::Long;
use yedoma::profile::Profile;

fn signs(p: &Profile, at_once: usize, ahead: bool) {
    let (mut w, mut m) = (World::dealt(p, Long::Aes, Seeds::Run(1)), Meter::new(p.n));
    (w.coordinator.at_once, w.coordinator.ahead) = (at_once, ahead);
    for i in 0..4u8 {
        w.sign(&mut m, b"ctx", &[i], 6).unwrap();
    }
    println!(
        "{p:?}: {:?}, {} batches, {} rounds ahead",
        w.coordinator.counts,
        w.batches,
        m.of(Phase::Offline).rounds
    );
}

#[test]
fn the_least_groups_sign() {
    for f in [1, 2, 3, 4] {
        signs(&Profile::least(f), 1, false);
    }
    signs(&Profile::least(1), 3, true);
    signs(&Profile::least(4), 3, true);
}

/// A code with a minus sign and a third vector.
#[test]
fn fifteen_parties_sign() {
    World::dealt(&Profile::least(7), Long::Aes, Seeds::Run(1))
        .sign(&mut Meter::new(15), b"", b"m", 4)
        .unwrap();
}

#[test]
fn groups_with_spare_parties_sign() {
    signs(&Profile { n: 4, m: 4, t: 3, fixed: false, ..Profile::least(1) }, 1, false);
    signs(&Profile { n: 5, m: 4, t: 3, approval: true, ..Profile::least(1) }, 2, false);
    signs(&Profile { n: 5, m: 5, t: 4, flat: true, fixed: false, ..Profile::least(1) }, 1, true);
}

#[test]
fn groups_on_slots_sign() {
    for f in [1, 2, 3, 4] {
        signs(&Profile::packed(f), 1, false);
    }
    signs(&Profile::packed(2), 3, true);
    signs(&Profile::packed(4), 1, true);
}

/// One changed or lost byte fails a batch or a run, and the group goes on.
#[test]
fn a_group_goes_on_after_faults() {
    for p in [Profile::least(1), Profile::packed(1)] {
        let mut w = World::dealt(&p, Long::Keccak, Seeds::Run(2));
        for (phase, step) in
            [(Phase::Online, 1), (Phase::Offline, 40), (Phase::Online, 0), (Phase::Offline, 1)]
        {
            let mut m = Meter::new(p.n);
            m.tamper(move |hop, mut message| {
                if (hop.phase, hop.step, hop.party, hop.from_party) == (phase, step, 1, false) {
                    // A changed bit of w_1 may only close the run at a mark.
                    if (phase, step) == (Phase::Online, 1) {
                        message.pop();
                    } else {
                        message[1] ^= 1;
                    }
                }
                Some(message)
            });
            assert_eq!(w.batch(&mut m, 4).is_err(), phase == Phase::Offline);
            if phase == Phase::Online {
                assert!(matches!(
                    w.sign(&mut m, b"", b"first", 0),
                    Err(Fail::Party(..) | Fail::Coordinator(_))
                ));
            }
            w.sign(&mut Meter::new(p.n), b"", b"next", 4).unwrap();
        }
    }
}

/// Each run ends as the standard's pass on the nonce behind the points, and a release gives its bytes.
#[cfg(feature = "lab")]
#[test]
fn runs_end_as_the_standard_ends() {
    use common::standard::End;
    use yedoma::ideal::open;
    use yedoma::{rule::Limits, sign::Stage};
    for p in [Profile::least(1), Profile::least(4), Profile::packed(2), Profile::packed(4)] {
        let (mut w, all) = (World::dealt(&p, Long::Aes, Seeds::Run(3)), (1 << p.n) - 1);
        w.batch(&mut Meter::new(p.n), 15).unwrap();
        let mut signed = 0;
        for (a, name) in w.coordinator.ready().0.iter().enumerate() {
            if signed == 4 {
                break;
            }
            let held: Vec<_> = w.parties.iter().map(|x| x.attempt(name).unwrap()).collect();
            let kept: Vec<_> = w.parties.iter().map(|x| x.part(&held[0].1).unwrap()).collect();
            let mut y = open(all, kept[0].new.slot, &kept.iter().map(|x| &x.y[..]).collect::<Vec<_>>());
            y.extend(open(all, held[0].2.new.slot, &held.iter().map(|x| &x.2.y[..]).collect::<Vec<_>>()));
            w.clear.nonces.push((*name, y));
            let message = w.message(&[*name], 0, 55, |e| a % 2 == 0 || *e != End::Low).unwrap_or_default();
            let ask = common::hand::Ask { message, ..w.ask(a, signed) };
            let pass = w.pass(name, &ask.message, 55);
            let signs = matches!(pass.end, End::Signed(_)) && w.whole(name);
            let seen = w.run(&ask, Limits::ALL, &mut |_, _, _| {});
            assert_eq!(
                (seen.refused, seen.first(Stage::Release)),
                (None, signs.then_some(pass.z.as_flattened()))
            );
            signed += seen.first(Stage::Low).is_some() as usize;
        }
        assert!(signed > 0);
    }
}

/// The same on slots among 10 and 16 holders, on one of 256 messages: a failure within 1 of the bound on z or
/// the low part or, until two sign, a pass 1 under it, else the nearest that signs until four do, else the
/// nearest failure. Batches run until failures of both tests and a pass by the least amount have come.
#[cfg(feature = "lab")]
#[test]
fn runs_near_the_bounds_end_as_the_standard_ends() {
    use common::standard::{End, Pass};
    use mldsa::ring::{centre, vector_norm};
    use yedoma::ideal::open;
    use yedoma::profile::{BETA, G, GAMMA1};
    use yedoma::{rule::Limits, sign::Stage};
    // By how much the worse of the two tests fails, or a number under zero.
    let over = |x: &Pass| {
        let low = x.u.iter().map(|&u| centre(u).abs_diff(G as i32 / 2)).max().unwrap();
        ((low + BETA) as i32 - G as i32 / 2).max((vector_norm(&x.z, 5) + BETA) as i32 - GAMMA1 as i32)
    };
    for p in [Profile::packed(3), Profile::packed(5)] {
        let mut near = [0; 3];
        for run in 6..24 {
            let (mut w, all) = (World::dealt(&p, Long::Aes, Seeds::Run(run)), (1 << p.n) - 1);
            w.batch(&mut Meter::new(p.n), 24).unwrap();
            let mut signed = 0;
            for (a, name) in w.coordinator.ready().0.iter().enumerate() {
                let held: Vec<_> = w.parties.iter().map(|x| x.attempt(name).unwrap()).collect();
                let kept: Vec<_> = w.parties.iter().map(|x| x.part(&held[0].1).unwrap()).collect();
                let mut y = open(all, kept[0].new.slot, &kept.iter().map(|x| &x.y[..]).collect::<Vec<_>>());
                y.extend(open(all, held[0].2.new.slot, &held.iter().map(|x| &x.2.y[..]).collect::<Vec<_>>()));
                w.clear.nonces.push((*name, y));
                let rank = |x: &(u8, Pass)| match (over(&x.1), &x.1.end) {
                    (d, End::Low | End::Z) => d + 1000 * (d > 1) as i32,
                    (-1, End::Signed(_)) if signed < 2 => 0,
                    (d, End::Signed(_)) if signed < 4 => 2 - d.max(-900),
                    _ => G as i32,
                };
                let (i, pass) = (0..=255u8).map(|i| (i, w.pass(name, &[i], 55))).min_by_key(rank).unwrap();
                if over(&pass) < 0 && signed == 4 {
                    continue;
                }
                let signs = matches!(pass.end, End::Signed(_)) && w.whole(name);
                let ask = common::hand::Ask { message: vec![i], ..w.ask(a, signed) };
                let seen = w.run(&ask, Limits::ALL, &mut |_, _, _| {});
                assert_eq!(
                    (seen.refused, seen.first(Stage::Low).is_some()),
                    (None, signs),
                    "{a} among {}",
                    p.n
                );
                assert_eq!(seen.first(Stage::Release), signs.then_some(pass.z.as_flattened()));
                signed += signs as usize;
                near[2 * signs as usize + (pass.end == End::Z) as usize] +=
                    (over(&pass) + signs as i32 == 0) as usize;
            }
            if near.iter().all(|x| *x > 0) {
                break;
            }
        }
        assert!(near.iter().all(|x| *x > 0), "{near:?}");
    }
}

/// No key of the sealed form lies on whitened streams.
#[cfg(all(feature = "whitened", feature = "sealed"))]
#[test]
fn sealed_profiles_get_no_whitened_keys() {
    let p = Profile::least(1).under(yedoma::sealed::Seals::All);
    for (long, end) in [(Long::Aes, None), (Long::Whitened, Some(yedoma::Abort::Order))] {
        assert_eq!(World::generated(&mut Meter::new(p.n), &p, long, Seeds::Run(1)).err(), end);
    }
}

/// The largest batch fits the caps on whitened streams.
#[cfg(feature = "whitened")]
#[test]
fn whitened_streams_sign() {
    for (p, batch) in [(Profile::least(1), 64), (Profile::least(4), 8), (Profile::packed(2), 63)] {
        let mut m = Meter::new(p.n);
        let mut w = World::generated(&mut m, &p, Long::Whitened, Seeds::Run(1)).unwrap();
        w.coordinator.at_once = 16;
        w.sign(&mut m, b"", b"m", batch).unwrap();
    }
}

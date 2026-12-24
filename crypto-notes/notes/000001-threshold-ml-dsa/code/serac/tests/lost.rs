//! Messages and answers that are lost, the bound on what a holder keeps, and a salt that comes again.
mod common;

use common::World;
use harness::{Meter, seed::Seeds};
use seed_engine::keys::Long;
use serac::coordinator::{Turn, Want};
use serac::party::{CLOSE, MOST_HELD, START};
use serac::profile::{Kind, Profile};
use serac::{Abort, Approval};

const SIZES: [usize; 3] = [12, 12, 48];
const CELLS: [(usize, usize); 2] = [(2, 3), (3, 4)];

fn world(t: usize, n: usize) -> (World, Approval) {
    let w = World::dealt(&Profile::row(t, n, 1, 2).unwrap(), Long::Aes, Seeds::Fixed("lost"));
    let signers = w.signers.iter().fold(0, |s, j| s | 1 << j);
    let approval = Approval::new(w.parties[0].group(), signers, b"", b"m").unwrap();
    (w, approval)
}

/// Signs until the coordinator sends a message that spends item number spent of an attempt, and gives this message.
fn until(w: &mut World, a: &Approval, spent: u64) -> Vec<Vec<u8>> {
    let (mut turn, mut steps) = (w.coordinator.begin(b"", b"m").unwrap(), (0, 0));
    loop {
        turn = match turn {
            Turn::Send(entries) => {
                let tried = w.coordinator.counts.tried;
                steps = if steps.0 == tried { (tried, steps.1 + 1) } else { (tried, 0) };
                if steps.1 == spent {
                    return entries;
                }
                let sign = |(&j, e): (&usize, &Vec<u8>)| w.parties[j].sign(a, e).unwrap();
                let sent: Vec<_> = w.signers.clone().iter().zip(&entries).map(sign).collect();
                w.coordinator.round(&sent).unwrap()
            }
            Turn::Signed(_) => w.coordinator.begin(b"", b"m").unwrap(),
            Turn::Empty(want) => {
                w.fill(&mut Meter::new(w.all.len()), want, SIZES).unwrap();
                w.coordinator.resume().unwrap()
            }
        }
    }
}

/// The last signer misses a message that spends a block or the nonce. The coordinator goes on by begin, by resume or
/// after a refused round, and after the next call for salts all signers hold the same items and kits.
#[test]
fn a_signer_that_misses_a_message_is_told_what_it_spent() {
    for ((t, n), spent, how) in CELLS.into_iter().flat_map(|c| (0..9).map(move |i| (c, 1 + i / 3, i % 3))) {
        let (mut w, a) = world(t, n);
        w.coordinator.look_ahead = false;
        let entries = until(&mut w, &a, spent);
        for (&j, e) in w.signers[..t - 1].iter().zip(&entries) {
            w.parties[j].sign(&a, e).unwrap();
        }
        let items = |w: &World| w.signers.iter().map(|&j| w.parties[j].held().0).collect::<Vec<_>>();
        let kept = items(&w)[0];
        assert_eq!(kept + 1, items(&w)[t - 1]);
        let turn = match how {
            0 => w.coordinator.begin(b"", b"m"),
            1 => w.coordinator.resume(),
            _ => w.coordinator.round(&[]).or_else(|_| w.coordinator.resume()),
        };
        w.salts(&mut Meter::new(n), Want::Kits).unwrap();
        assert_eq!(items(&w), vec![kept; t], "{t} {spent} {how}");
        assert_eq!(w.parties[w.signers[0]].held().1, w.parties[w.signers[t - 1]].held().1);
        let end = w.go_on(&mut Meter::new(n), turn.unwrap(), b"", b"m");
        assert!(matches!(end, Ok(_) | Err(common::Fail::Empty(_))));
    }
}

/// All answers are lost, with an attempt ahead. The twin takes them.
#[test]
fn resume_starts_anew_while_answers_are_due() {
    for ((t, n), lost) in CELLS.into_iter().flat_map(|c| [(c, true), (c, false)]) {
        let (mut w, a) = world(t, n);
        let entries = until(&mut w, &a, 1);
        w.fill(&mut Meter::new(n), Want::Attempts, SIZES).unwrap();
        let sign = |(&j, e): (&usize, &Vec<u8>)| w.parties[j].sign(&a, e).unwrap();
        let sent: Vec<_> = w.signers.clone().iter().zip(&entries).map(sign).collect();
        let turn = if lost { w.coordinator.resume() } else { w.coordinator.round(&sent) }.unwrap();
        let starts = |to: &[Vec<u8>]| to.iter().all(|x| x.len() == 30 && x[20] == START);
        assert!(!lost || matches!(&turn, Turn::Send(next) if starts(next)));
        let end = w.go_on(&mut Meter::new(n), turn, b"", b"m");
        assert!(matches!(end, Ok(_) | Err(common::Fail::Empty(_))));
    }
}

/// The last signer misses three messages in a row. The next one that it gets closes all that they closed, and the one
/// after it does not.
#[test]
fn a_lost_close_is_sent_again() {
    for (t, n) in CELLS {
        let (mut w, a) = world(t, n);
        let mut entries = until(&mut w, &a, 1);
        w.fill(&mut Meter::new(n), Want::Attempts, SIZES).unwrap();
        for _ in 0..3 {
            for (&j, e) in w.signers[..t - 1].iter().zip(&entries) {
                w.parties[j].sign(&a, e).unwrap();
            }
            let Ok(Turn::Send(next)) = w.coordinator.resume() else { panic!("a message") };
            entries = next;
        }
        let sign = |(&j, e): (&usize, &Vec<u8>)| w.parties[j].sign(&a, e).unwrap();
        let sent: Vec<_> = w.signers.clone().iter().zip(&entries).map(sign).collect();
        assert_eq!(w.parties[w.signers[0]].held().2, w.parties[w.signers[t - 1]].held().2);
        let Ok(Turn::Send(next)) = w.coordinator.round(&sent) else { panic!("a message") };
        assert!(entries[0][..40].chunks(10).all(|e| e[0] == CLOSE) && next[0][10] != CLOSE);
    }
}

/// The last signer misses all messages until no attempt is ready. Then the closes go out alone, again after a false or
/// a lost answer, and they close all its attempts.
#[test]
fn closes_that_pile_up_go_out_alone() {
    for (t, n) in CELLS {
        let (mut w, a) = world(t, n);
        w.fill(&mut Meter::new(n), Want::Attempts, SIZES).unwrap();
        let mut turn = w.coordinator.begin(b"", b"m");
        let closes = loop {
            let Ok(Turn::Send(entries)) = turn else { panic!("a message") };
            let sign = |(&j, e): (&usize, &Vec<u8>)| w.parties[j].sign(&a, e).unwrap();
            if w.signers.clone()[..t - 1].iter().zip(&entries).map(sign).all(|x| x.is_empty()) {
                break entries;
            }
            turn = w.coordinator.round(&[]).or_else(|_| w.coordinator.resume());
        };
        assert!(closes[0].len() >= 80 && closes[0].chunks(10).all(|e| e[0] == CLOSE));
        let last = &mut w.parties[w.signers[t - 1]];
        assert!(last.held().2 >= 8 && last.sign(&a, &closes[t - 1]) == Ok(Vec::new()) && last.held().2 == 0);
        assert_eq!(w.coordinator.round(&vec![vec![0]; t]).err(), Some(Abort::Malformed));
        for _ in 0..2 {
            assert!(
                matches!(w.coordinator.resume(), Ok(Turn::Send(again)) if again[0].len() == closes[0].len())
            );
        }
        assert!(matches!(w.coordinator.round(&vec![Vec::new(); t]), Ok(Turn::Empty(Want::Attempts))));
        assert_eq!(w.coordinator.round(&vec![Vec::new(); t]).err(), Some(Abort::Order));
        assert!(matches!(w.coordinator.begin(b"", b"m"), Ok(Turn::Empty(Want::Attempts))));
    }
}

/// A signer that refuses closes all its attempts in flight, so the coordinator gives up the attempt ahead too.
#[test]
fn a_refusal_closes_the_attempt_ahead() {
    for (t, n) in CELLS {
        let (mut w, a) = world(t, n);
        let entries = until(&mut w, &a, 2);
        w.fill(&mut Meter::new(n), Want::Attempts, SIZES).unwrap();
        w.parties[w.signers[t - 1]].withdraw();
        let sign = |(&j, e): (&usize, &Vec<u8>)| w.parties[j].sign(&a, e).unwrap_or_default();
        let sent: Vec<_> = w.signers.clone().iter().zip(&entries).map(sign).collect();
        assert!(w.coordinator.round(&sent).is_err());
        let turn = w.coordinator.resume().unwrap();
        let end = w.go_on(&mut Meter::new(n), turn, b"", b"m");
        assert!(matches!(end, Ok(_) | Err(common::Fail::Empty(_))));
    }
}

/// The coordinator asks for no batch that takes a holder past the bound, and for the next smaller one.
#[test]
fn the_coordinator_keeps_the_bound_of_the_holders() {
    for (t, n) in CELLS {
        let (mut w, mut m) = (world(t, n).0, Meter::new(n));
        let pool = (w.parties[0].group().profile.kind == Kind::First) as usize;
        for want in [Want::Nonces, Want::Attempts].into_iter().flat_map(|x| [Want::Kits, x]) {
            w.batch(&mut m, want, 1).unwrap();
        }
        while w.parties[n - 1].held().1 < 6000 {
            w.batch(&mut m, Want::Kits, 1024).unwrap();
        }
        w.batch(&mut m, Want::Nonces, 128).unwrap();
        w.batch(&mut m, Want::Kits, 1000).unwrap();
        // The coordinator counts each pool, and holders of the second kind keep none.
        let (items, kits, open) = w.parties[n - 1].held();
        let left = MOST_HELD - items - kits - open - 2 - 9 * (1 - pool);
        let mut ask = |want, count| {
            let salts = w.salts(&mut m, want).unwrap();
            let end =
                w.coordinator.request(want, count, &salts).map(|r| w.parties[n - 1].join(&[1; 48], &r).err());
            w.parties[n - 1].abandon();
            w.coordinator.fail();
            end
        };
        assert_eq!([ask(Want::Kits, left), ask(Want::Kits, left - 1)], [Err(Abort::Order), Ok(None)]);
        assert_eq!(ask(Want::Kits, usize::MAX), Err(Abort::Order));
        w.batch(&mut m, Want::Kits, left - 101).unwrap();
        let mut ask = |want, count| {
            let salts = w.salts(&mut m, want).unwrap();
            let end = w.coordinator.request(want, count, &salts).err();
            w.coordinator.fail();
            end
        };
        assert_eq!([101, 100].map(|x| ask(Want::Nonces, x)), [Some(Abort::Order), None]);
        assert_eq!([34, 33].map(|x| ask(Want::Attempts, x)), [Some(Abort::Order), None]);
    }
}

/// The refusal comes after the drop and keeps the salt. The twins are other bytes, and the old ones after them.
#[test]
fn a_salt_does_not_come_twice_in_a_row() {
    let (mut w, _) = world(3, 4);
    let salts = w.salts(&mut Meter::new(4), Want::Kits).unwrap();
    let (request, bytes) = (w.coordinator.request(Want::Kits, 1, &salts).unwrap(), w.seeds.get("salt", 0, 0));
    let x = &mut w.parties[0];
    assert_eq!(x.salt(&bytes, &[]), Err(Abort::Used));
    x.join(&[1; 48], &request).unwrap();
    x.discard();
    assert_eq!(x.salt(&bytes, &[]), Err(Abort::Used));
    assert_eq!(x.join(&[1; 48], &request), Err(Abort::Order));
    assert!(x.salt(&[1; 64], &[]).is_ok() && x.salt(&bytes, &[]) == Ok(salts[0].clone()));
}

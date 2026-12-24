//! Each refusal of Commit, lists and marks beside a twin that passes, with what the party holds after it.
mod common;

use common::World;
use common::play::Play;
use frazil::Abort::{Malformed, Order, Test, Used};
use frazil::coordinator::{Schedule, Turn, entry, list_entry};
use frazil::items::{Made, Order as Body};
use frazil::key::{GROUP_BYTES, Share};
use frazil::party::{MOST_ENTRIES, MOST_HELD};
use frazil::profile::{Form, PLACES, Profile};
use frazil::sources::{self, Want};
use frazil::view::{self, CLOSE, Name, SHOW, SPEND, STEP};
use frazil::{Approval, Coordinator, Party, garble, lab, rule};
use harness::{Meter, seed::Seeds};
use mldsa::{Q, ring};
use moulin_core::gauss::{self, WEIGHTS, widths::Gaussian};
use moulin_core::hash::seeded;
use seed_engine::k::K;
use seed_engine::keys::{Keys, Long};
use seed_engine::program::members;
use seed_engine::{fq, gr, hash, large, wire};

const S: u32 = 0b111;

/// Twelve attempts, twelve kits in three rounds and 70 coins.
fn world(form: Form) -> World {
    world_on(form, 5)
}

fn world_on(form: Form, run: u64) -> World {
    let mut w = World::ideal(&Profile::row(form, 3, 4, 1).unwrap(), Seeds::Run(run), 0);
    let kits = 12 * (form == Form::Three) as usize;
    w.batch(&mut Meter::new(4), &Body { attempts: 12, kits, coins: 70, short: false, turn: 0 }).unwrap();
    w
}

/// Five positions, three with bodies sent, whose first passes or fails. In three rounds a fourth is named.
fn played(form: Form, passes: bool) -> (World, Play) {
    for run in 0.. {
        let mut w = world_on(form, run);
        let mut x = Play::fresh(&mut w, S, b"m", 5);
        x.round(&mut w).unwrap();
        x.go(&mut w, 3).unwrap();
        if form == Form::Three {
            x.go(&mut w, 1).unwrap();
        }
        if (x.passed() == Some(0)) == passes {
            return (w, x);
        }
    }
    unreachable!()
}

#[test]
fn a_list_needs_its_signers_its_approval_and_free_distinct_items() {
    for form in [Form::Three, Form::Two] {
        let mut w = world(form);
        let x = Play::fresh(&mut w, S, b"m", 3);
        let (before, group, at) = (w.parties[0].held(), w.parties[0].group().clone(), x.positions.clone());
        let other = World::ideal(&w.p, Seeds::Run(6), 0).parties[0].group().clone();
        let item = |index| Name { index, ..x.coin };
        let list = |s, coin, at: &[(Name, Name)]| list_entry(&w.p, s, &coin, at);
        let ok = |s| Approval::new(&group, s, b"", b"m");
        let (far, cut) = (Name { batch: [9; 64], index: 0 }, |n: usize| x.out[..x.out.len() - n].to_vec());
        let mut cases = vec![
            (ok(0b11), list(0b11, x.coin, &at), Order),
            (ok(0b1111), list(0b1111, x.coin, &at), Order),
            (ok(0b1110), list(0b1110, x.coin, &at), Order),
            (ok(0b10011), list(0b10011, x.coin, &at), Order),
            (ok(0b1011), x.out.clone(), Order),
            (Approval::new(&other, S, b"", b"m"), x.out.clone(), Order),
            (None, x.out.clone(), Order),
            (ok(S), list(S, x.coin, &[]), Malformed),
            (ok(S), list(S, x.coin, &[at[0]; 17]), Malformed),
            (ok(S), cut(1), Malformed),
            (ok(S), cut(x.out.len() - 3), Malformed),
            (ok(S), [&cut(3)[..], &[1, 0, 0]].concat(), Malformed),
            (ok(S), list(S, far, &at), Used),
            (ok(S), list(S, item(70), &at), Used),
            (ok(S), list(S, x.coin, &[(item(12), at[0].1)]), Used),
            (ok(S), list(S, x.coin, &[at[0], (at[0].0, at[1].1)]), Used),
        ];
        if form == Form::Three {
            cases.push((ok(S), list(S, x.coin, &[at[0], (at[1].0, at[0].1)]), Used));
            cases.push((ok(S), list(S, x.coin, &[(at[0].0, item(12))]), Used));
        }
        for (i, (approval, message, why)) in cases.into_iter().enumerate() {
            assert_eq!(
                (i, w.parties[0].sign(approval, &message), w.parties[0].held()),
                (i, Err(why), before)
            );
        }
        assert_eq!(w.parties[0].sign(ok(S), &x.out).unwrap().len(), 64);
        let (listed, kit) = ([12, before[1], 69, 1], before[1] / 12);
        let fresh = (item(5), item(5));
        for taken in [(at[0].0, fresh.1), (fresh.0, at[0].1)].iter().take(1 + kit) {
            let refused = w.parties[0].sign(ok(S), &list_entry(&w.p, S, &item(1), &[*taken]));
            assert_eq!((refused, w.parties[0].held()), (Err(Used), listed));
        }
        let again = w.parties[0].sign(ok(S), &list_entry(&w.p, S, &x.coin, &[fresh]));
        assert_eq!((again, w.parties[0].held()), (Err(Used), [9, 9 * kit, 69, 0]));
    }
}

#[test]
fn a_false_step_closes_the_list() {
    for form in [Form::Three, Form::Two] {
        let kit = (form == Form::Three) as usize;
        let mut high = Vec::new();
        wire::put_wide(&mut high, &[large::P], 49);
        let first: [(usize, &[u8]); 4] = [(1, &[0; 63]), (1, &[0; 65]), (4, &[0; 64]), (0, &[0; 64])];
        let later: [(usize, &[u8]); 3] = [(3, &[0; 7][..7 * kit]), (1, &[0; 8]), (0, &high[..7 * kit])];
        for (steps, (count, reply)) in first.iter().map(|x| (0, x)).chain(later.iter().map(|x| (1, x))) {
            let mut w = world(form);
            let mut x = Play::fresh(&mut w, S, b"m", 3);
            x.round(&mut w).unwrap();
            (0..steps).for_each(|_| x.go(&mut w, 1).unwrap());
            x.step(&w, *count, reply);
            assert_eq!((x.hand(&mut w, 0), w.parties[0].held()), (Err(Malformed), [9, 9 * kit, 69, 0]));
            assert_eq!(x.hand(&mut w, 0), Err(Used));
        }
        let mut w = world(form);
        let mut x = Play::fresh(&mut w, S, b"m", 3);
        x.round(&mut w).unwrap();
        assert_eq!(w.parties[0].sign(None, &entry(STEP, &x.coin, &[])[..10]), Err(Malformed));
        x.go(&mut w, 1).unwrap();
        let replay = w.parties[0].sign(None, &x.out);
        assert_eq!((replay, w.parties[0].held()[3], w.parties[1].held()[3]), (Err(Malformed), 0, 1));
        assert_eq!(w.parties[1].sign(None, &entry(STEP, &x.coin, &[])), Err(Malformed));
        assert_eq!(w.parties[1].held(), [9, 9 * kit, 69, 0]);
    }
}

#[test]
fn only_the_own_accept_key_frees_items() {
    for form in [Form::Three, Form::Two] {
        let (kit, (mut w, x)) = ((form == Form::Three) as usize, played(form, true));
        let closed = [7, 7 * kit, 69, 0];
        assert_eq!(w.parties[0].sign(None, &x.show(0, 0)), Ok(Vec::new()));
        assert_eq!(w.parties[0].held(), [11, 8 * kit, 69, 0]);
        assert_eq!(w.parties[0].sign(None, &x.show(0, 0)), Ok(Vec::new()));
        assert_eq!(
            (w.parties[0].held(), w.parties[3].sign(None, &x.show(0, 0))),
            ([11, 8 * kit, 69, 0], Ok(vec![]))
        );
        assert_eq!((w.parties[1].sign(None, &x.show(0, 0)), w.parties[1].held()), (Err(Test), closed));
        let late = entry(SHOW, &x.coin, &[&[3], &x.opened[0].0[1][2]]);
        assert_eq!((w.parties[2].sign(None, &late), w.parties[2].held()), (Err(Test), closed));
        let (mut w, x) = played(form, false);
        let reject = entry(SHOW, &x.coin, &[&[0], &x.opened[0].0[0][0][..]]);
        assert_eq!((w.parties[0].sign(None, &reject), w.parties[0].held()), (Err(Test), closed));
        let short = w.parties[1].sign(None, &reject[..reject.len() - 1]);
        assert_eq!((short, w.parties[1].held()[3]), (Err(Malformed), 1));
    }
}

#[test]
fn closing_and_spending_erase_items() {
    for form in [Form::Three, Form::Two] {
        let kit = (form == Form::Three) as usize;
        let start = || {
            let mut w = world(form);
            let mut x = Play::fresh(&mut w, S, b"m", 3);
            x.round(&mut w).unwrap();
            (w, x)
        };
        let ((mut w, x), closed) = (start(), [9, 9 * kit, 69, 0]);
        let spend = |index, kind: u8| entry(SPEND, &Name { index, ..x.coin }, &[&[kind]]);
        for (j, message, held) in [
            (0, entry(CLOSE, &x.coin, &[]), closed),
            (1, spend(2, 0), closed),
            (2, spend(7, 0), [11, 12 * kit, 69, 1]),
            (2, spend(7, 2), [11, 12 * kit, 68, 1]),
            (2, spend(99, 2), [11, 12 * kit, 68, 1]),
            (2, spend(7, 1), [11, 11 * kit, 68, 1]),
            (2, spend(1, 1), [11 - 3 * kit, 8 * kit, 68, 1 - kit]),
            (3, entry(CLOSE, &x.coin, &[]), [12, 12 * kit, 70, 0]),
            (2, spend(0, 3), [0; 4]),
        ] {
            assert_eq!((w.parties[j].sign(None, &message), w.parties[j].held()), (Ok(Vec::new()), held));
        }
        let many = |n| entry(CLOSE, &x.coin, &[]).repeat(n);
        for (message, end) in [(spend(0, 4), Err(Malformed)), (vec![5; 12], Err(Malformed)), (many(1), Ok(0))]
        {
            assert_eq!(w.parties[3].sign(None, &message).map(|x| x.len()), end);
        }
        assert_eq!(w.parties[3].sign(None, &many(MOST_ENTRIES + 1)), Err(Malformed));
        assert!(w.parties[3].salt(&[1; 64], &many(MOST_ENTRIES)).is_ok());
        assert_eq!(w.parties[3].salt(&[1; 64], &x.out), Err(Malformed));
        let (mut w, _) = start();
        w.parties[0].withdraw();
        w.parties[1].discard();
        assert_eq!((w.parties[0].held(), w.parties[1].held()), (closed, [0; 4]));
    }
}

#[test]
fn the_first_fault_and_the_first_fit_decide() {
    for form in [Form::Three, Form::Two] {
        let (mut w, kit) = (world(form), (form == Form::Three) as usize);
        let x = Play::fresh(&mut w, S, b"m", 3);
        let (group, far) = (w.parties[0].group().clone(), Name { batch: [9; 64], index: 0 });
        let spend = |index, kind: u8| entry(SPEND, &Name { index, ..x.coin }, &[&[kind]]);
        let broken = [spend(7, 0), spend(8, 4), spend(9, 0)].concat();
        assert_eq!(
            (w.parties[3].sign(None, &broken), w.parties[3].held()),
            (Err(Malformed), [11, 12 * kit, 70, 0])
        );
        let whole = [spend(6, 0), spend(8, 0), spend(9, 0)].concat();
        assert_eq!(
            (w.parties[3].sign(None, &whole), w.parties[3].held()),
            (Ok(vec![]), [8, 12 * kit, 70, 0])
        );
        let ok = || Approval::new(&group, S, b"", b"m");
        let both = list_entry(&w.p, S, &x.coin, &[(far, far), x.positions[1]]);
        let (len, before) = (both.len(), w.parties[0].held());
        let (mut late, mut early) = (both.clone(), both);
        (late[len - 3], early[23]) = (2, 2);
        assert_eq!(
            (w.parties[0].sign(ok(), &late), w.parties[0].sign(ok(), &early)),
            (Err(Used), Err(Malformed))
        );
        let taken = [x.positions[0], x.positions[0], x.positions[2]];
        assert_eq!(w.parties[0].sign(ok(), &list_entry(&w.p, S, &x.coin, &taken)), Err(Used));
        assert_eq!((w.parties[0].held(), w.parties[0].sign(ok(), &x.out).map(|x| x.len())), (before, Ok(64)));
        let (shares, order) =
            (w.ideal.take().unwrap(), Body { attempts: 1, kits: kit, coins: 1, short: false, turn: 0 });
        let mut twin = [1; 64];
        twin[..8].copy_from_slice(&x.coin.batch[..8]);
        let mut made = frazil::ideal::batch(&shares, &w.secret, order, &[1; 64], &twin).0;
        w.parties[1].hold(made.remove(1), &[3; 48]);
        assert_eq!(w.parties[1].sign(None, &spend(0, 3)), Ok(vec![]));
        assert_eq!(w.parties[1].held(), [1, kit, 1, 0]);
    }
}

#[test]
fn a_commitment_is_taken_once_and_after_commit() {
    let mut w = world(Form::Three);
    let (shares, order) =
        (w.ideal.take().unwrap(), Body { attempts: 2, kits: 2, coins: 2, short: false, turn: 0 });
    let made = frazil::ideal::batch(&shares, &w.secret, order, &[1; 64], &[2; 64]).0;
    let sent: Vec<_> = w.parties.iter_mut().zip(made).map(|(p, x)| p.hold(x, &[3; 48])).collect();
    assert_eq!(w.coordinator.hold(&[2; 64], &order, &[&sent[..3], &[vec![]]].concat()), Err(Malformed));
    let shown = w.coordinator.hold(&[2; 64], &order, &sent).unwrap();
    let name = Name { batch: [2; 64], index: 0 };
    let mut x = Play::new(&w, S, b"m", name, &[(name, name)]);
    assert_eq!((x.hand(&mut w, 0), w.parties[0].commit_again(&[2; 64], &[4; 48])), (Err(Used), Err(Used)));
    let mut other = shown.clone();
    other[0] ^= 1;
    for (message, why) in [(&shown[..7], Malformed), (&shown[..shown.len() - 1], Malformed), (&other, Used)] {
        assert_eq!(w.parties[0].take(message), Err(why));
    }
    (other[0], other[8]) = (shown[0], shown[8] ^ 1);
    w.parties.iter_mut().for_each(|p| p.take(&shown).unwrap());
    w.parties[0].take(&other).unwrap();
    x.round(&mut w).unwrap();
    (0..2).for_each(|i| x.go(&mut w, 1 - i).unwrap());
    let (rid, _) = w.parties[1].kit(&name).unwrap();
    let want = frazil::sources::Want { block: frazil::sources::seed(0, 1), slot: 0, owner: 2 };
    let more = frazil::sources::Want { block: want.block + 2, ..want };
    let own = frazil::sources::expand(w.parties[1].secrets().1, &rid, &[want, more], &[]);
    let read = seed_engine::k::K::decode(&x.opened[0].0[0][1]);
    assert!(read == own.own_k[0] || read == own.own_k[0].plus(&own.own_k[1]));
}

#[test]
fn a_second_commitment_leaves_a_listed_attempt_listed() {
    for form in [Form::Three, Form::Two] {
        let (mut w, kits) = (world(form), 2 * (form == Form::Three) as usize);
        let (shares, order) =
            (w.ideal.take().unwrap(), Body { attempts: 2, kits, coins: 2, short: false, turn: 0 });
        let made = frazil::ideal::batch(&shares, &w.secret, order, &[1; 64], &[2; 64]).0;
        let sent: Vec<_> = w.parties.iter_mut().zip(made).map(|(p, x)| p.hold(x, &[3; 48])).collect();
        let shown = w.coordinator.hold(&[2; 64], &order, &sent).unwrap();
        w.parties.iter_mut().for_each(|p| p.take(&shown).unwrap());
        let item = |index| Name { batch: [2; 64], index };
        let mut x = Play::new(&w, S, b"m", item(0), &[(item(0), item(0))]);
        x.round(&mut w).unwrap();
        let before = w.parties[0].held();
        w.parties.iter_mut().for_each(|p| p.take(&shown).unwrap());
        let mut again = Play::new(&w, S, b"n", item(1), &[(item(0), item(1))]);
        assert_eq!((again.hand(&mut w, 0), w.parties[0].held()), (Err(Used), before));
        x.go(&mut w, 1).unwrap();
    }
}

#[test]
fn repeats_and_spends_count_at_each_position() {
    for form in [Form::Three, Form::Two] {
        let (mut w, kit) = (world(form), (form == Form::Three) as usize);
        let mut x = Play::fresh(&mut w, S, b"m", 3);
        let (group, at, before) = (w.parties[0].group().clone(), x.positions.clone(), w.parties[0].held());
        for last in [(at[0].0, at[2].1), (at[2].0, at[0].1)].into_iter().take(1 + kit) {
            let message = list_entry(&w.p, S, &x.coin, &[at[0], at[1], last]);
            let refused = w.parties[0].sign(Approval::new(&group, S, b"", b"m"), &message);
            assert_eq!((refused, w.parties[0].held()), (Err(Used), before));
        }
        x.round(&mut w).unwrap();
        for j in 0..3 {
            let spend = entry(SPEND, &at[j].0, &[&[0]]);
            let end = (w.parties[j].sign(None, &spend), w.parties[j].held());
            assert_eq!(end, (Ok(Vec::new()), [9, 9 * kit, 69, 0]));
        }
    }
}

#[test]
fn batches_lists_and_keys_have_their_bounds() {
    let mut w = World::dealt(&Profile::row(Form::Three, 3, 4, 1).unwrap(), Long::Aes, Seeds::Run(7));
    let (good, mut m) = (Body { attempts: 1, kits: 1, coins: 1, short: true, turn: 0 }, Meter::new(4));
    let salts: Vec<_> = w.parties.iter_mut().map(|p| p.salt(&[1; 64], &[]).unwrap()).collect();
    let request = w.coordinator.request(&good, &salts).unwrap();
    for (at, value, why) in
        [(140, 129, Order), (146, 2, Malformed), (147, 1, Order), (128, 7, Malformed), (0, 0, Order)]
    {
        let mut bad = request.clone();
        bad[at] = value;
        assert_eq!((at, w.parties[0].join(&bad)), (at, Err(why)));
    }
    assert_eq!((w.parties[0].step(&[]), w.parties[0].verdict(&[0; 48], &[])), (Err(Order), Err(Order)));
    w.parties[0].join(&request).unwrap();
    assert_eq!((w.parties[0].join(&request), w.parties[0].salt(&[1; 64], &[])), (Err(Order), Err(Order)));
    assert_eq!((w.parties[0].step(&[]), w.parties[0].step(&[])), (Err(Malformed), Err(Order)));
    assert_eq!(w.parties[0].join(&request), Err(Order));
    let only = Body { attempts: 0, kits: 1, coins: 0, short: true, turn: 0 };
    (0..MOST_HELD).for_each(|_| w.batch(&mut m, &only).unwrap());
    assert!(w.batch(&mut m, &only).is_err());

    let mut w = World::ideal(&w.p, Seeds::Run(8), 0);
    w.batch(&mut m, &Body { attempts: 65, kits: 65, coins: 65, short: false, turn: 0 }).unwrap();
    for i in 0..=MOST_HELD {
        let end = Play::fresh(&mut w, S, b"m", 1).hand(&mut w, 0);
        assert_eq!(end, if i < MOST_HELD { Ok(()) } else { Err(Order) });
    }

    let keys = |run| common::set_up(&w.p, Long::Aes, Seeds::Run(run));
    let share = |j: usize| Share::decode(&w.ideal.as_ref().unwrap()[j].encode()).unwrap();
    assert!(Party::new(share(0), keys(8).remove(0)).is_ok());
    assert!(
        Party::new(share(0), keys(8).remove(1)).is_err() && Party::new(share(0), keys(9).remove(0)).is_err()
    );
    let wide = Profile { n: 5, ..w.p };
    let party = |rules| {
        let mut keys = common::set_up(&wide, Long::Aes, Seeds::Run(1));
        let share = lab::deal(&wide, &keys, &[1; 64]).0.remove(0);
        if rules == 0 {
            Party::new(share, keys.remove(0))
        } else {
            Party::without(share, keys.remove(0), (rules, 0))
        }
    };
    assert!(party(0).is_err() && party(rule::FREE).is_err() && party(rule::SIZES).is_ok());
    let mut long = common::schedule(&w.p);
    long.length = 17;
    assert!(Coordinator::new(w.parties[0].group(), &w.terms, long).is_err());
    assert!(w.coordinator.begin(0b11, b"", b"m").is_err());
}

#[test]
fn each_refused_list_and_each_spend_on_its_coin_closes_a_list() {
    for form in [Form::Three, Form::Two] {
        for case in 0..7 {
            let (mut w, kit) = (world(form), (form == Form::Three) as usize);
            let coins = Body {
                attempts: 1,
                kits: 0,
                coins: 1,
                short: false,
                turn: w.coordinator.order(1, false).turn,
            };
            w.batch(&mut Meter::new(4), &coins).unwrap();
            let at: Vec<_> = (0..13).map(|_| w.coordinator.draw(0)).collect();
            let coin = Name { index: 0, ..at[12] };
            let mut x = Play::new(&w, S, b"m", coin, &[(at[0], at[0])]);
            x.round(&mut w).unwrap();
            let (spend, group) =
                (|name, kind: u8| entry(SPEND, name, &[&[kind]]), w.parties[0].group().clone());
            let (other, ok) = (Name { index: 1, ..at[0] }, |s| Approval::new(&group, s, b"", b"m"));
            let end = match case {
                0 => w.parties[0].sign(None, &x.out),
                1 => w.parties[0].sign(ok(0b1011), &x.out),
                2 => w.parties[0].sign(ok(S), &[&spend(&at[12], 0)[..], &x.out].concat()),
                3 => w.parties[0].sign(None, &spend(&coin, 2)),
                4 => w.parties[0].sign(None, &spend(&coin, 3)),
                5 => w.parties[0].sign(None, &list_entry(&w.p, S, &other, &[(at[1], at[1])])),
                _ => w.parties[0].sign(None, &spend(&other, 2)),
            };
            let open = (case > 4) as usize;
            assert_eq!((end.is_ok(), w.parties[0].held()[3]), (matches!(case, 3 | 4 | 6), open), "{case}");
            assert_eq!(w.parties[0].held()[1], (11 + open) * kit);
        }
    }
}

#[test]
fn the_coordinator_counts_salts_and_answers_and_tests_schedules() {
    let mut w = world(Form::Three);
    let order = w.coordinator.order(1, true);
    assert_eq!((order.coins, w.coordinator.request(&order, &[])), (0, Err(Malformed)));
    assert!(w.coordinator.begin(S, b"", b"m").is_ok());
    assert_eq!(w.coordinator.round(&[]).err(), Some(Malformed));
    let usual = w.coordinator.schedule();
    for (width, least, length) in [(0, 1, 9), (1, 0, 9), (1, 10, 9), (1, 1, 17), (1, 16, 16)] {
        let other = Schedule { width, least, length, ..usual };
        assert_eq!(w.coordinator.reschedule(other).is_ok(), least == 16);
    }
    for (width, ahead) in [(17, 0), (1, 17), (16, 16)] {
        assert_eq!(w.coordinator.reschedule(Schedule { width, ahead, ..usual }).is_ok(), width == 16);
    }
    let seven = World::ideal(&Profile::row(Form::Three, 5, 7, 2).unwrap(), Seeds::Run(1), 0);
    assert_eq!(seven.coordinator.order(128 * 3, false).kits, 510);
}

/// A real batch up to the replies to Verdict.
fn until_verdict(w: &mut World, run: u8) -> Vec<Vec<u8>> {
    let order = Body { attempts: 1, kits: 1, coins: 1, short: true, turn: 0 };
    let asks = w.coordinator.ask();
    let salts: Vec<_> =
        w.parties.iter_mut().zip(&asks).map(|(p, a)| p.salt(&[run + 1; 64], a).unwrap()).collect();
    let request = w.coordinator.request(&order, &salts).unwrap();
    let mut sent: Vec<_> = w.parties.iter_mut().map(|p| p.join(&request).unwrap()).collect();
    loop {
        let (replies, last) = w.coordinator.batch(&sent).unwrap();
        if last {
            return replies;
        }
        sent = w.parties.iter_mut().zip(&replies).map(|(p, r)| p.step(r).unwrap()).collect();
    }
}

#[test]
fn commit_goes_out_once_and_a_failed_one_is_dropped() {
    let mut w = World::dealt(&Profile::row(Form::Three, 3, 4, 1).unwrap(), Long::Aes, Seeds::Run(9));
    for run in 0..4 {
        let replies = until_verdict(&mut w, run);
        assert!(w.parties.iter().all(|p| p.used() == run as u64 + 1));
        assert!(
            w.parties
                .iter()
                .all(|p| p.held() == [(run == 3) as usize, (run == 3) as usize, (run == 3) as usize, 0])
        );
        let mut sent: Vec<_> =
            w.parties.iter_mut().zip(&replies).map(|(p, r)| p.verdict(&[run; 48], r).unwrap()).collect();
        assert_eq!(w.parties[0].verdict(&[9; 48], &replies[0]), Err(Order));
        match run {
            0 => {
                assert_eq!((sent[0].pop().is_some(), w.coordinator.committed(&sent)), (true, Err(Malformed)))
            }
            1 => w.coordinator.fail(),
            _ => assert!(w.coordinator.committed(&sent).is_ok()),
        }
    }
}

#[test]
fn a_recorded_batch_is_held_once_and_not_dropped() {
    let mut w = World::dealt(&Profile::row(Form::Three, 3, 4, 1).unwrap(), Long::Aes, Seeds::Run(9));
    let order = Body { attempts: 1, kits: 1, coins: 1, short: true, turn: 0 };
    let salts: Vec<_> = w.parties.iter_mut().map(|p| p.salt(&[7; 64], &[]).unwrap()).collect();
    let request = w.coordinator.request(&order, &salts).unwrap();
    let mut rounds = vec![w.parties.iter_mut().map(|p| p.join(&request).unwrap()).collect::<Vec<_>>()];
    let commit: Vec<_> = loop {
        let (replies, last) = w.coordinator.batch(rounds.last().unwrap()).unwrap();
        let holders = w.parties.iter_mut().zip(&replies);
        if last {
            break holders.map(|(p, r)| p.verdict(&[7; 48], r).unwrap()).collect();
        }
        rounds.push(holders.map(|(p, r)| p.step(r).unwrap()).collect());
    };
    assert!(w.coordinator.committed(&commit).is_ok());
    for fails in [false, true] {
        w.coordinator.request(&order, &salts).unwrap();
        assert!(rounds.iter().all(|sent| w.coordinator.batch(sent).is_ok()));
        if fails {
            w.coordinator.fail();
        } else {
            assert_eq!(w.coordinator.committed(&commit), Err(Used));
        }
        assert_eq!(w.coordinator.free(), [1, 1, 1]);
        assert!(w.coordinator.ask().iter().all(|owed| owed.is_empty()));
    }
}

/// A holder refuses the bytes of its newest salt. If it meets older bytes again, it passes the recorded batch, and sends
/// no second Commit while it holds a batch under these eight bytes. A batch of kits alone is refused too.
#[test]
fn a_holder_refuses_a_batch_under_a_name_that_it_holds() {
    for (form, attempts, kits) in [(Form::Three, 1, 1), (Form::Two, 1, 0), (Form::Three, 0, 2)] {
        let p = Profile::row(form, 3, 4, 1).unwrap();
        let mut w = World::dealt(&p, Long::Aes, Seeds::Run(9));
        let order = Body { attempts, kits, coins: 1, short: true, turn: 0 };
        let salts: Vec<_> = w.parties.iter_mut().map(|x| x.salt(&[7; 64], &[]).unwrap()).collect();
        let request = w.coordinator.request(&order, &salts).unwrap();
        let mut sent: Vec<_> = w.parties.iter_mut().map(|x| x.join(&request).unwrap()).collect();
        let (mut rounds, mut replies) = (Vec::new(), Vec::new());
        while w.parties[0].held()[2] == 0 {
            let (next, last) = w.coordinator.batch(&sent).unwrap();
            let answer =
                |(x, r): (&mut Party, &Vec<u8>)| if last { x.verdict(&[7; 48], r) } else { x.step(r) };
            let answers = w.parties.iter_mut().zip(&next).map(answer).map(Result::unwrap).collect();
            rounds.push(std::mem::replace(&mut sent, answers));
            replies.push(next[0].clone());
        }
        let name = w.coordinator.committed(&sent).unwrap()[..8].to_vec();
        let again = |x: &mut Party| {
            assert_eq!((x.salt(&[7; 64], &[]), x.join(&request)), (Err(Used), Err(Order)));
            assert!(x.salt(&[8; 64], &[]).is_ok() && x.salt(&[8; 64], &[]) == Err(Used));
            assert!(x.salt(&[7; 64], &[]).unwrap() == salts[0] && x.join(&request).is_ok());
            let (last, before) = replies.split_last().unwrap();
            before.iter().for_each(|r| drop(x.step(r).unwrap()));
            x.verdict(&[7; 48], last)
        };
        let held = w.parties[0].held();
        assert_eq!((again(&mut w.parties[0]), w.parties[0].held()), (Err(Used), held));
        assert_eq!(w.parties[0].verdict(&[7; 48], replies.last().unwrap()), Err(Order));
        // The second of three other batches shares the first seven or eight bytes, at the holder and at the coordinator.
        let keys: Vec<_> = w.parties.iter().map(|x| common::keys::again(x.secrets().1)).collect();
        let shares = lab::deal(&p, &keys, &w.seeds.get("key", 0, 0)).0;
        for same in [7, 8] {
            let mut digests = [[!name[0]; 64], [!name[7]; 64], [name[0] ^ 1; 64]];
            digests[1][..same].copy_from_slice(&name[..same]);
            w.discard();
            let others = digests.map(|digest| {
                let made = frazil::ideal::batch(&shares, &w.secret, order, &digest, &digest).0;
                w.parties.iter_mut().zip(made).map(|(x, y)| x.hold(y, &[1; 48])).collect::<Vec<_>>()
            });
            let want = if same == 8 { Err(Used) } else { Ok(sent[0].clone()) };
            assert_eq!(again(&mut w.parties[0]), want);
            for fails in [true, false] {
                w.coordinator.discard();
                assert!((0..3).all(|b| w.coordinator.hold(&digests[b], &order, &others[b]).is_ok()));
                w.coordinator.request(&order, &salts).unwrap();
                assert!(rounds.iter().all(|x| w.coordinator.batch(x).is_ok()));
                if fails {
                    w.coordinator.fail();
                } else {
                    assert_eq!(w.coordinator.committed(&sent).err(), (same == 8).then_some(Used));
                }
                assert_eq!(w.coordinator.ask()[0].is_empty(), same == 8 || !fails);
            }
        }
        // A batch that was dropped is not known.
        w.parties[0].discard();
        assert_eq!(again(&mut w.parties[0]), Ok(sent[0].clone()));
    }
}

#[test]
fn a_share_keeps_its_keys_its_group_and_its_ranges() {
    let w = World::ideal(&Profile::row(Form::Three, 3, 3, 1).unwrap(), Seeds::Run(1), 0);
    let (share, keys) = (w.parties[1].secrets().0.encode(), w.parties[1].secrets().1.encode());
    let party = |at: usize, of: usize| {
        let (mut a, mut b) = (share.to_vec(), keys.to_vec());
        [&mut a, &mut b][of][at] ^= 1;
        Party::new(Share::decode(&a).unwrap(), Keys::forged(&b)).is_ok()
    };
    assert!(Party::new(Share::decode(&share).unwrap(), Keys::decode(&keys).unwrap()).is_ok());
    assert!(!party(GROUP_BYTES + 1, 0) && !party(0, 0) && !party(140, 0) && !party(GROUP_BYTES + 40, 0));
    assert!(!party(GROUP_BYTES + 97, 0) && !party(share.len() / 2, 0) && !party(share.len() - 49, 0));
    assert!(!party(keys.len() - 194, 1) && !party(140, 1));
    let read = |at: usize, value: u64, bits: usize| {
        let (mut b, mut v) = (share.to_vec(), Vec::new());
        wire::put_wide(&mut v, &[value; 8], bits);
        b[at..at + bits].copy_from_slice(&v);
        Share::decode(&b).err()
    };
    let (q, lane, gamma) = (mldsa::Q as u64, GROUP_BYTES + 97, share.len() - 49);
    for (at, bound, bits) in [(lane, q, 23), (gamma, large::P, 49), (GROUP_BYTES - 23, q, 23)] {
        assert_eq!((read(at, bound - 1, bits), read(at, bound, bits)), (None, Some(Malformed)));
    }
    let with = |at: usize, byte: u8| Share::decode(&[&share[..at], &[byte], &share[at + 1..]].concat()).err();
    assert_eq!(
        (with(GROUP_BYTES, 2), with(GROUP_BYTES, 3), with(4, 2)),
        (None, Some(Malformed), Some(Order))
    );
    assert_eq!(Share::decode(&share[..share.len() - 1]).err(), Some(Malformed));
}

#[test]
fn a_split_commitment_leaves_the_coin_shut() {
    let coin = |split: bool, message: &[u8]| {
        let mut w = world(Form::Three);
        let (shares, order) =
            (w.ideal.take().unwrap(), Body { attempts: 1, kits: 1, coins: 1, short: false, turn: 0 });
        let made = frazil::ideal::batch(&shares, &w.secret, order, &[1; 64], &[2; 64]).0;
        let sent: Vec<_> = w.parties.iter_mut().zip(made).map(|(p, x)| p.hold(x, &[3; 48])).collect();
        let (mut shown, name) =
            (w.coordinator.hold(&[2; 64], &order, &sent).unwrap(), Name { batch: [2; 64], index: 0 });
        (1..4).for_each(|j| w.parties[j].take(&shown).unwrap());
        shown[2000] ^= split as u8;
        w.parties[0].take(&shown).unwrap();
        let mut x = Play::new(&w, S, message, name, &[(name, name)]);
        x.round(&mut w).unwrap();
        x.reply
    };
    assert!(coin(false, b"a") == coin(false, b"b") && coin(true, b"a") != coin(false, b"a"));
}

/// Attempts 0 and 2 have the same garblers, and holder 2 sends rows for both.
#[test]
fn keys_and_pads_of_rows_differ_between_attempts() {
    let p = Profile::row(Form::Two, 3, 4, 1).unwrap();
    let mut w = World::ideal(&p, Seeds::Run(2), rule::COMMIT_ONCE);
    let (shares, order) =
        (w.ideal.take().unwrap(), Body { attempts: 3, kits: 0, coins: 1, short: false, turn: 0 });
    let made = frazil::ideal::batch(&shares, &w.secret, order, &[1; 64], &[2; 64]).0;
    let sent = w.parties[2].hold(made.into_iter().nth(2).unwrap(), &[3; 48]);
    let pad = |a: usize| {
        let (rid, _, _, kit, keys) = w.parties[2].attempt(&Name { batch: [2; 64], index: a }).unwrap();
        let (kit, e) = (kit.unwrap(), p.small());
        let want = |half: usize| Want { block: sources::seed(a, 0) + 2 * half, slot: kit.slot, owner: 1 };
        let seeds = sources::expand(w.parties[2].secrets().1, &rid, &[want(0), want(1)], &[]);
        let weight = K::embed(e, e.lagrange_at(p.row_panel(0, a), 2, p.slot(kit.slot)));
        let term = seeds.k[0].plus(&K::embed(e, kit.bits[0]).times(&seeds.k[1])).times(&weight);
        let after: usize = (a..3).map(|y| garble::sent_bytes(&p, 0, y, 2)).sum();
        (K::decode(&sent[sent.len() - after..]).plus(&term), keys)
    };
    let ((first, [a, b]), (second, [c, d])) = (pad(0), pad(2));
    assert!(p.garblers(0, 0) == p.garblers(0, 2) && first != second && first != K::ZERO && a != c && b != d);
}

/// An ideal batch under the digest [2; 64], with what each holder had and sent.
fn committed(form: Form, attempts: usize) -> (World, Vec<Made>, Vec<Vec<u8>>) {
    committed_on(Profile::row(form, 3, 4, 1).unwrap(), attempts)
}

fn committed_on(p: Profile, attempts: usize) -> (World, Vec<Made>, Vec<Vec<u8>>) {
    let mut w = World::ideal(&p, Seeds::Run(3), 0);
    let (shares, kits) = (w.ideal.take().unwrap(), attempts * (p.form == Form::Three) as usize);
    let order = Body { attempts, kits, coins: 1, short: false, turn: 0 };
    let made = || frazil::ideal::batch(&shares, &w.secret, order, &[1; 64], &[2; 64]).0;
    let (kept, given) = (made(), made());
    let sent: Vec<_> = w.parties.iter_mut().zip(given).map(|(p, x)| p.hold(x, &[3; 48])).collect();
    let shown = w.coordinator.hold(&[2; 64], &order, &sent).unwrap();
    (0..p.n).filter(|&j| p.signs(j)).for_each(|j| w.parties[j].take(&shown).unwrap());
    (w, kept, sent)
}

/// The private seed of section 11, and kid.
#[cfg(feature = "sealed")]
fn sealed_seed(w: &World, j: usize, a: usize) -> ([u8; 64], &[u8]) {
    let ((share, keys, _), mut seed) = (w.parties[j].secrets(), [0; 64]);
    let (b, kid) = (share.encode(), &share.group().kid);
    assert!(b[GROUP_BYTES + 1..GROUP_BYTES + 33] == [0; 32]);
    let own =
        keys.own(&hash::digest("frazil/share", &[&b[..GROUP_BYTES + 1], &b[GROUP_BYTES + 97..]])).unwrap();
    hash::prf(&own, "frazil/seed", &[kid, &[j as u8], &[1; 64], &[a as u8, 0]]).squeeze(&mut seed);
    (seed, kid)
}

/// Section 5 once more, from its text. Among nine the noise reads two cheaters, and with five fixed signers holder 1 helps.
#[test]
fn commit_follows_its_definition() {
    let row = |form, t, n, d, signers| Profile { signers, ..Profile::row(form, t, n, d).unwrap() };
    for (p, f, j) in [
        #[cfg(feature = "sealed")]
        (row(Form::Two, 3, 4, 1, 0).with_guards(frazil::sealed::Guards::All), 1, 2),
        #[cfg(feature = "levers")]
        (row(Form::Two, 3, 4, 1, 0).with_all_levers(), 1, 3),
        (row(Form::Three, 3, 4, 1, 0), 1, 1),
        (row(Form::Two, 3, 4, 1, 0), 1, 1),
        (row(Form::Two, 7, 9, 3, 0), 2, 1),
        (row(Form::Three, 5, 9, 3, 0b101010101), 2, 1),
        (row(Form::Three, 5, 9, 3, 0b101010101), 2, 4),
    ] {
        let ((w, made, sent), hidden) =
            (committed_on(p, 2), if p.form == Form::Three { [260u128, 170] } else { [310, 172] });
        let ((share, _, layer), adds) = (w.parties[j].secrets(), if p.t == 5 { p.signers } else { p.all() });
        let (own, e, mut want) = (share.encode()[GROUP_BYTES + 1..][..32].to_vec(), p.small(), Vec::new());
        let ends = |l: usize| [l.min(j) as u8, l.max(j) as u8];
        let stream =
            |l: usize| hash::prf(&layer[l], "frazil/commit", &[&share.group().kid, &[2; 64], &ends(l)]);
        let mut pads: Vec<_> = (0..p.n).map(stream).collect();
        for (a, nonce) in made[j].nonces.iter().enumerate() {
            let seed = hash::digest("frazil/noise", &[&[3; 48], &own, &[j as u8], &[2; 64], &[a as u8, 0]]);
            let name: &[u8] = b"";
            #[cfg(feature = "sealed")]
            let (seed, name) = if p.sealed() { sealed_seed(&w, j, a) } else { (seed, name) };
            let masks = [nonce.mask.clone(), view::times(share.group(), &nonce.mask)];
            for part in 0..2 {
                let (n, step, smooth) =
                    (p.ring(part), p.scale(part) as u128 * Q as u128, [32 * 1183 * 1183, 1200 * 1200]);
                // The last byte of the profile is 1 but with all levers.
                let (four, cut) = if p.encode()[4] == 1 { (1, [23, p.digits]) } else { (4, [8, p.digits]) };
                let all = four * hidden[part] * step * step + ((100 * smooth[part]) << (2 * n));
                let least = all.div_ceil(17424 * (p.panels[part] - f) as u128);
                let squares = |m: usize| WEIGHTS[..m].iter().map(|x| (*x as u128).pow(2)).sum::<u128>();
                let m = (0..).find(|&m| squares(m + 1) >= least).unwrap();
                let chain = Gaussian::plus(m, (least - squares(m) - 1).isqrt() as u64 + 1);
                let mine: Vec<_> = (0..p.n).filter(|&k| p.panel(part, a, k) >> j & 1 == 1).collect();
                let count = mine.iter().map(|&k| p.piece(part, k).1 - p.piece(part, k).0).sum();
                let streams = [0, 1, 2, 3].map(|i| seeded(&seed, name, 4 * part as u64 + i));
                let (noise, mut terms) = (gauss::sample(streams, chain, count), Vec::new());
                for k in mine {
                    let (panel, (from, to), at) = (p.panel(part, a, k), p.piece(part, k), terms.len());
                    let (ring, weight) = (
                        gr::lagrange(e, panel, j, p.slot(nonce.slot)),
                        (adds >> j & 1) * fq::lagrange(panel & adds, j),
                    );
                    for i in from..to {
                        let point = core::array::from_fn(|c| {
                            if c < e.m { nonce.x[part][c * PLACES[part] + i] } else { 0 }
                        });
                        let centre = gr::mul(e, &ring, &point)[0].wrapping_mul(p.scale(part)) & gr::mask(n);
                        let y = (Q as i64 * centre as i64 + noise[terms.len()] + (1 << (n - 1)))
                            .div_euclid(1 << n);
                        let mask = weight as i64 * masks[part][i] as i64 * [-1, 1][part];
                        terms.push((y + mask).rem_euclid(Q as i64) as u32);
                    }
                    for l in members(panel & !(1 << j)) {
                        let mut pad = vec![0; to - from];
                        hash::residues(&mut pads[l], &mut pad);
                        let join = if j < l { ring::add } else { ring::sub };
                        (0..pad.len()).for_each(|i| terms[at + i] = join(terms[at + i], pad[i]));
                    }
                }
                let digits: Vec<_> =
                    terms.iter().map(|d| (((*d as u64) << cut[part]) / Q as u64) as u32).collect();
                wire::put_values(&mut want, if cut[part] == 23 { &terms } else { &digits }, cut[part]);
            }
        }
        assert!(sent[j][..want.len()] == want);
    }
}

/// Attempts 0 and 2 have the same garblers. Under the own seeds the bundles open to parts that all differ.
#[test]
fn the_parts_of_keys_name_attempt_holder_and_verdict() {
    let (w, made, _) = committed(Form::Two, 3);
    let ((share, keys, layer), mut seen) = (w.parties[0].secrets(), Vec::new());
    for (a, b) in [0, 2].into_iter().flat_map(|a| [(a, 0), (a, 1)]) {
        let want = |half: usize| Want {
            block: sources::seed(a, 0) + 2 * half,
            slot: made[0].kits[a].slot,
            owner: 1,
        };
        let (own, mut seed) = (sources::expand(keys, &[1; 64], &[want(0), want(1)], &[]), Vec::new());
        (if b == 0 { own.own_k[0] } else { own.own_k[0].plus(&own.own_k[1]) }).encode(&mut seed);
        let left = w.coordinator.kept(&Name { batch: [2; 64], index: a }).unwrap().left.as_ref().unwrap();
        let (mut parts, kid) = (vec![0; 96], &share.group().kid);
        hash::oracle("frazil/bundle", &[kid, &[2; 64], &[a as u8, 0, b as u8, 0], &seed]).squeeze(&mut parts);
        let sent = &left.garbled[0][left.garbled[0].len() - 192 + 96 * b..];
        for l in 1..4 {
            let part: Vec<u8> = (32 * l - 32..32 * l).map(|i| parts[i] ^ sent[i]).collect();
            let tail = [a as u8, 0, l as u8, b as u8];
            assert!(
                part == hash::short(&layer[l], "frazil/part", &[kid, &[2; 64], &tail])
                    && !seen.contains(&part)
            );
            seen.push(part);
        }
    }
}

/// With the pads of their use taken off, the terms for the coin, its keys and a mask are weighted points.
#[test]
fn pads_name_their_use() {
    let (mut w, _, _) = committed(Form::Three, 1);
    let (name, e) = (Name { batch: [2; 64], index: 0 }, w.p.small());
    let mut x = Play::new(&w, S, b"m", name, &[(name, name)]);
    let pads = |w: &World, d: &[u8; 64], j: usize, kind: u8| {
        let (share, _, layer) = w.parties[j].secrets();
        let tail = |l: usize| [kind, 0, l.min(j) as u8, l.max(j) as u8];
        let stream = |l: usize| (l, hash::prf(&layer[l], "frazil/pad", &[&share.group().kid, d, &tail(l)]));
        members(S & !(1 << j)).into_iter().map(stream).collect::<Vec<_>>()
    };
    let bare = |w: &World, x: &Play, kind: u8| {
        let term = K::decode(x.answers[1].as_ref().unwrap());
        pads(w, &x.d, 1, kind).iter_mut().fold(term, |sum, s| sum.plus(&K::draw(&mut s.1)))
    };
    let want = |block, owner| Want { block, slot: 0, owner };
    let (coin, key) = (sources::coin(0), sources::coin_key(0, 0));
    let wants = [want(coin, 0), want(coin + 2, 0), want(key, 1), want(key + 2, 0), want(key + 4, 0)];
    let v = sources::expand(w.parties[1].secrets().1, &[1; 64], &wants, &[]);
    let weight = K::embed(e, e.lagrange_at(S, 1, 0));
    x.round(&mut w).unwrap();
    assert!(bare(&w, &x, 0) == v.k[0].times(&weight));
    x.go(&mut w, 1).unwrap();
    let point = |j: usize| {
        let term = large::take(x.answers[j].as_ref().unwrap(), 1).unwrap()[0];
        let off = |sum, s: &mut (usize, _)| {
            (if j < s.0 { large::sub } else { large::add })(sum, large::draw(&mut s.1))
        };
        large::mul(pads(&w, &x.d, j, 4).iter_mut().fold(term, off), large::inverse(large::lagrange(S, j)))
    };
    assert_eq!(large::add(point(0), point(2)), large::mul(2, point(1)));
    x.go(&mut w, 0).unwrap();
    let gap = [0, 1].map(|i| v.k[i].plus(&K::decode(&x.shown[32 * i..])));
    assert!(bare(&w, &x, 1) == v.k[2].plus(&K::dot(&v.k[3..5], &gap)).times(&weight));
}

/// One signer hears another number. The mask that rides on its Release then keeps its pads.
#[test]
fn a_step_binds_its_reply_count_and_challenges() {
    let masked = |split: u8| {
        let (mut w, _, _) = committed(Form::Three, 2);
        let name = |index| Name { batch: [2; 64], index };
        let mut x = Play::new(&w, S, b"m", name(0), &[(name(0), name(0)), (name(1), name(1))]);
        x.round(&mut w).unwrap();
        x.go(&mut w, 1).unwrap();
        x.step(&w, 1, &x.reply.clone());
        (1..3).for_each(|rank| x.hand(&mut w, rank).unwrap());
        x.out[12] ^= split;
        x.hand(&mut w, 0).unwrap();
        assert!(x.read(&w));
        let picked = view::picked(
            (w.parties[0].group(), &view::offsets(w.parties[0].group())),
            (&x.mu, &x.shown, &x.first),
            0,
            &w.coordinator.kept(&name(0)).unwrap().w,
        );
        let (pick, told) =
            (picked.unwrap().pick, w.coordinator.challenge((&x.mu, &x.shown, &x.first), 0, &name(0)));
        assert!(told == [&pick.ctilde[..], &(pick.offset as u32).to_le_bytes()].concat());
        x.reply
    };
    assert!(masked(0) == masked(0) && masked(0) != masked(1));
    let want = hash::digest("frazil/step", &[&[1; 64], &[2], &[3; 104], &[4; 13]]);
    assert!(view::step(&[1; 64], 2, &[3; 104], &[4; 13]) == want);
}

/// A holder that gets no message for long is paid in messages that it takes. Its debt starts with a Show or a Close.
#[test]
fn a_long_debt_goes_out_in_parts() {
    for (form, shows) in [(Form::Three, true), (Form::Three, false), (Form::Two, true), (Form::Two, false)] {
        let mut w = World::ideal(&Profile::row(form, 3, 4, 1).unwrap(), Seeds::Run(5), 0).small(9);
        if shows {
            w.sign(&mut Meter::new(4), 0b1110, b"", b"m").unwrap();
        } else {
            w.fill(&mut Meter::new(4)).unwrap();
            w.coordinator.begin(0b1110, b"", b"m").unwrap();
            w.coordinator.abandon();
        }
        let first = if shows { 12 + view::key_bytes(&w.p) } else { 11 };
        w.coordinator.reschedule(Schedule { width: 1, ahead: 0, length: 16, least: 1 }).unwrap();
        while let Ok(Turn::List(_)) = w.coordinator.begin(S, b"", b"m") {
            w.coordinator.abandon();
        }
        let order =
            Body { attempts: 1, kits: (form == Form::Three) as usize, coins: 1, short: false, turn: 0 };
        let made = frazil::ideal::batch(w.ideal.as_ref().unwrap(), &w.secret, order, &[1; 64], &[2; 64]).0;
        let sent: Vec<_> = w.parties.iter_mut().zip(made).map(|(p, x)| p.hold(x, &[3; 48])).collect();
        for i in 0..2 * MOST_ENTRIES as u64 {
            w.coordinator.hold(&hash::digest("batch", &[&i.to_le_bytes()]), &order, &sent).unwrap();
            w.coordinator.begin(S, b"", b"m").unwrap();
            w.coordinator.abandon();
        }
        let parts: Vec<_> = (0..4).map(|_| w.coordinator.ask().remove(3)).collect();
        assert!(
            parts[0][0] == if shows { SHOW } else { CLOSE }
                && parts[0].len() == first + 12 * (MOST_ENTRIES - 1)
        );
        assert!(parts[1].len() > 12 * (MOST_ENTRIES - 64) && parts[3].is_empty());
        (0..4).for_each(|run| drop(w.parties[3].salt(&[run as u8 + 1; 64], &parts[run]).unwrap()));
        let all = parts.concat();
        let names: std::collections::HashSet<_> = all[first..].chunks(12).collect();
        assert!(names.len() == (all.len() - first) / 12 && names.iter().all(|x| x[0] == SPEND && x[11] == 3));
        let paid = |i: &u64| names.iter().any(|x| x[1..9] == hash::digest("batch", &[&i.to_le_bytes()])[..8]);
        assert!((0..).take_while(paid).count() > 2 * MOST_ENTRIES - 64);
    }
}

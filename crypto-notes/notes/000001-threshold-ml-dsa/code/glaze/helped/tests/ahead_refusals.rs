//! With helpers ahead, the steps of a pool refuse a changed request or a step out of order, each beside a twin that
//! passes. The names (D1) to (D12) are those of specs/glaze-helped-ahead.md.
#[allow(dead_code)]
mod common;
#[allow(dead_code)]
#[path = "common/ahead_rig.rs"]
mod rig;
use common::{ahead, keys};
use glaze_helped::Abort::{self, Malformed, Refused, Test};
use glaze_helped::ahead::{Coordinator, Pool, Shape};
use glaze_helped::key::{Key, Outside};
use glaze_helped::rows::{self, Kind, LATER, Plan, ROWS, find};
use glaze_helped::{Layout, coordinator, keygen, session};
use harness::seed::Seeds;
use pingo::field::Fe;
use pingo::wire::Reader;
use rig::Step::{self, *};
use rig::{Rig, SET, SIGNERS, shape, small};
use std::sync::Arc;

type End = Result<bool, (Step, usize, Abort)>;

/// The end of a run in which the request of a step to one place is changed.
fn with(coin: bool, step: Step, place: usize, change: impl Fn(&mut Vec<u8>)) -> End {
    let mut rig = Rig::at(coin, step);
    change(&mut rig.asks[place]);
    rig.signs()
}

/// x + P, the second string of 32 bytes for a field value.
fn second(x: &mut [u8]) {
    let mut carry = 0;
    for i in 0..32 {
        let sum = x[i] as u16 + [0xed, 0xff, 0x7f][(i > 0) as usize + (i == 31) as usize] + carry;
        (x[i], carry) = (sum as u8, sum >> 8);
    }
}

/// The request of Name.
fn request(set: &[usize], signers: &[usize], form: u8, counts: [usize; 3]) -> Vec<u8> {
    let numbers = |v: &[usize]| v.iter().flat_map(|&x| (x as u16).to_le_bytes()).collect::<Vec<_>>();
    [numbers(set), numbers(signers), vec![form], numbers(&counts)].concat()
}

fn name(key: &Arc<Key>, request: &[u8], most: [usize; 3]) -> Option<Abort> {
    Pool::name(key.clone(), request, most, &[1; 64]).err()
}

#[test]
fn the_twin_signs_in_each_series_and_at_each_place_of_a_tree() {
    for coin in [false, true] {
        let mut rig = Rig::at(coin, Commit);
        for b in [1, 2] {
            rig.block(b);
            assert_eq!(rig.signs(), Ok(true));
        }
    }
}

#[test]
fn a_description_has_one_form_for_each_field() {
    let read = |bytes: &[u8]| Plan::read(&mut Reader::new(bytes));
    for row in rows::ahead() {
        for forms in 1..4 {
            let plan = Plan::ahead(&row, forms, &keys::lists(&row)).unwrap();
            assert_eq!(plan.bytes()[..6], [5, forms, row.kind as u8, row.stock as u8, 0, 0]);
            assert_eq!(read(&plan.bytes()), Ok(plan.clone()));
            assert_eq!((plan.forms(), plan.turns(), plan.level()), (forms, 1, row.base.n - row.base.f));
        }
        for forms in [0, 4, 255] {
            assert_eq!(Plan::ahead(&row, forms, &keys::lists(&row)), Err(Refused));
        }
    }
    assert_eq!(rows::ahead().len(), 17);
    let plan = ahead::plan(&find(Kind::Triangle, true, 5, 3).unwrap());
    let bytes = plan.bytes();
    // Only the form may take another value, and the lists another partition.
    for at in 0..bytes.len() {
        for bit in 0..8 {
            let mut other = bytes.clone();
            other[at] ^= 1 << bit;
            assert_eq!(read(&other).is_ok(), at == 1 && bit < 2, "byte {at}, bit {bit}");
        }
    }
    assert_eq!(read(&bytes[..bytes.len() - 1]), Err(Malformed));
    let row = plan.row();
    assert!(Plan::ahead(row, 1, &[0b10001, 0b01110]).is_ok());
    for lists in [&[0b01110, 0b10001][..], &[0b00011, 0b01110], &[0b10001], &[0b00001, 0b11110], &[]] {
        assert_eq!(Plan::ahead(row, 1, lists), Err(Refused));
    }
}

#[test]
fn a_row_serves_the_protocols_that_list_it() {
    for row in ROWS {
        let fits = row.base.active == row.base.f + 1;
        assert_eq!(Plan::ahead(&row, 3, &keys::lists(&row)).is_ok(), fits);
        let mut bytes = keys::plan(&row).bytes();
        assert_eq!(Plan::read(&mut Reader::new(&bytes)).map(|p| p.forms()), Ok(0));
        // The head of the other protocol, but for T_0, and then whole.
        bytes[0] = 5;
        assert_eq!(Plan::read(&mut Reader::new(&bytes)), Err(Refused));
        bytes[4] = 0;
        assert_eq!(Plan::read(&mut Reader::new(&bytes)).is_ok(), fits);
    }
    for row in LATER {
        assert_eq!(Plan::new(&row, row.base.f + 1, &keys::lists(&row)), Err(Refused));
        let mut bytes = ahead::plan(&row).bytes();
        (bytes[0], bytes[1], bytes[4]) = (4, 1, row.base.f as u8 + 1);
        assert_eq!(Plan::read(&mut Reader::new(&bytes)), Err(Refused));
    }
    let mut other = LATER[0];
    other.base.b += 1;
    assert_eq!(Plan::ahead(&other, 3, &[]), Err(Refused));
    assert_eq!(LATER.map(|r| r.lcm()), [60, 60, 420, 2, 2]);
    assert_eq!(ahead::plan(&LATER[1]).close(), Err(Refused));
    let plan = ahead::plan(&ROWS[0]);
    let own: Vec<_> = (0..5).map(|i| keygen::enrol(&[i; 64])).collect();
    let mut description = keygen::describe(&plan, &own).unwrap();
    assert!(
        keygen::KeyGen::start(&[2; 64], &keygen::digest(&description), 2, &description, &[0; 64]).is_ok()
    );
    description[1] = 0;
    assert_eq!(
        keygen::KeyGen::start(&[2; 64], &keygen::digest(&description), 2, &description, &[0; 64]).err(),
        Some(Refused)
    );
}

/// (D1)
#[test]
fn signers_are_holders_that_can_be_active() {
    let g = small()[0].group();
    assert_eq!(g.places(&SET, &SIGNERS), Ok(vec![1, 3, 4, 0, 2]));
    for signers in [&[][..], &[1, 3], &[0, 1, 3, 4], &[3, 1, 4], &[1, 1, 4], &[1, 3, 5], &[1, 3, 67]] {
        assert_eq!(g.places(&SET, signers), Err(Refused));
        let shape = shape(false);
        assert_eq!(Coordinator::new(g.clone(), &SET, signers, shape).err(), Some(Refused));
    }
    for set in [&[0, 1, 3, 4][..], &[1, 0, 2, 3, 4], &[0, 1, 3, 4, 5], &[0, 1, 1, 3, 4]] {
        assert_eq!(g.places(set, &SIGNERS), Err(Refused));
    }
    // On a pair {0, 1} and a triangle {2, 3, 4}.
    let stores = rig::dealt(&ahead::plan(&find(Kind::Triangle, false, 5, 3).unwrap()), &SIGNERS);
    for signers in [[0, 1, 2], [2, 3, 4]] {
        assert_eq!(stores[2].key(&SET, &signers).err(), Some(Refused));
    }
    let mut rig = Rig::on(&keys::keys(&stores, &SET, &SIGNERS), shape(true), Seeds::Fixed("triangle"));
    assert_eq!(rig.signs(), Ok(true));
}

/// With spare holders the signers lie among the holders of the pool, and nobody approves from outside.
#[test]
fn spare_holders_have_no_part() {
    let stores = keys::deal(&ahead::plan(&LATER[1]), &[3; 64]).unwrap().0;
    let (g, set) = (stores[0].group(), [0, 1, 2, 3, 4, 5, 6, 7, 12]);
    assert_eq!(g.places(&set, &[1, 2, 3, 4, 12]), Ok(vec![1, 2, 3, 4, 12, 0, 5, 6, 7]));
    assert_eq!(g.places(&set, &[1, 2, 3, 4, 11]), Err(Refused));
    assert_eq!(stores[11].key(&set, &[1, 2, 3, 4, 12]).err(), Some(Refused));
    let approve = |s: &glaze_helped::key::Store| {
        let outside = Outside {
            did: s.group().did,
            kid: s.group().kid,
            party: s.party(),
            ctx: vec![],
            message: vec![],
        };
        s.approve(&1u64.to_le_bytes(), &outside).err()
    };
    assert_eq!(approve(&stores[11]), Some(Refused));
    let online = keys::plan(&find(Kind::Teams, false, 25, 6).unwrap());
    assert_eq!(approve(&keys::deal(&online, &[3; 64]).unwrap().0[11]), None);
}

#[test]
fn no_step_of_another_protocol_runs() {
    let row = find(Kind::Triangle, false, 5, 3).unwrap();
    let layout = Layout { blocks: 2, attempts: 2 };
    let asked = glaze_helped::names::request(&SET, layout, &SIGNERS);
    for online in [true, false] {
        let plan = if online { keys::plan(&row) } else { ahead::plan(&row) };
        let key = Arc::new(rig::dealt(&plan, &SIGNERS)[1].key(&SET, &SIGNERS).unwrap());
        let (g, refused) = (key.group().clone(), |x: bool| if x { Some(Refused) } else { None });
        assert_eq!(session::Pool::name(key.clone(), &asked, layout, &[1; 64]).err(), refused(!online));
        assert_eq!(coordinator::Coordinator::new(g.clone(), &SET, &SIGNERS, layout).err(), refused(!online));
        for form in 1..3 {
            assert_eq!(name(&key, &request(&SET, &SIGNERS, form, [1; 3]), [1; 3]), refused(online));
            let shape = shape(form == 2);
            assert_eq!(Coordinator::new(g.clone(), &SET, &SIGNERS, shape).err(), refused(online));
        }
    }
}

/// (D4)
#[test]
fn name_takes_the_sets_of_the_key_and_a_form_of_the_description() {
    for place in [0, 4] {
        let name = |m: &[u8]| name(&small()[place], m, [2; 3]);
        let good = request(&SET, &SIGNERS, 2, [2; 3]);
        assert_eq!((name(&good), name(&request(&SET, &SIGNERS, 1, [2; 3]))), (None, None));
        for form in [0, 3, 4, 5, 6, 255] {
            assert_eq!(name(&request(&SET, &SIGNERS, form, [2; 3])), Some(Refused));
        }
        for signers in [[0, 3, 4], [1, 2, 4], [1, 3, 2], [3, 1, 4]] {
            assert_eq!(name(&request(&SET, &signers, 1, [2; 3])), Some(Refused));
        }
        for set in [[1, 3, 4, 0, 2], [0, 1, 2, 3, 5]] {
            assert_eq!(name(&request(&set, &SIGNERS, 1, [2; 3])), Some(Refused));
        }
        assert_eq!(name(&[&good[..], &[0]].concat()), Some(Malformed));
        assert_eq!(name(&good[..good.len() - 1]), Some(Malformed));
    }
    for forms in 1..3 {
        let key = Arc::new(rig::stores(forms)[0].key(&SET, &SIGNERS).unwrap());
        for form in 1..3 {
            let want = if form == forms { None } else { Some(Refused) };
            assert_eq!(name(&key, &request(&SET, &SIGNERS, form, [1; 3]), [1; 3]), want);
            let made = Coordinator::new(key.group().clone(), &SET, &SIGNERS, shape(form == 2));
            assert_eq!(made.err(), want);
        }
    }
}

/// (D5)
#[test]
fn name_bounds_the_counts() {
    let name = |counts, most| name(&small()[1], &request(&SET, &SIGNERS, 1, counts), most);
    for i in 0..3 {
        let at = |x: usize, rest: usize| core::array::from_fn(|j| if i == j { x } else { rest });
        assert_eq!(name(at(0, 2), [2; 3]), Some(Refused));
        assert_eq!(name(at(3, 2), [2; 3]), Some(Refused));
        assert_eq!(name(at(3, 2), at(3, 2)), None);
        assert_eq!(name(at(65535, 1), [1 << 16; 3]), None);
    }
    assert_eq!(name([16, 16, 256], [1 << 16; 3]), None);
    assert_eq!(name([16, 16, 257], [1 << 16; 3]), Some(Refused));
    assert_eq!(name([256, 256, 1], [1 << 16; 3]), Some(Refused));
    assert_eq!(name([65535; 3], [1 << 16; 3]), Some(Refused));
    let made = |series, blocks, attempts| {
        let shape = Shape { coin: true, series, blocks, attempts };
        Coordinator::new(small()[0].group().clone(), &SET, &SIGNERS, shape).err()
    };
    assert_eq!(made(1, 1, 65535), None);
    for [n, m, k] in [[1, 1, 65536], [usize::MAX, 2, 1], [2, usize::MAX, 1], [1, 2, usize::MAX], [1, 0, 1]] {
        assert_eq!(made(n, m, k), Some(Refused));
    }
    let sent =
        Pool::name(small()[1].clone(), &request(&SET, &SIGNERS, 1, [1; 3]), [1; 3], &[1; 64]).unwrap().1;
    assert!(sent.len() == 32 && sent != [1; 32]);
}

/// The name of a pool reads each field of the request.
#[test]
fn a_split_request_makes_no_pool() {
    let pid = |key: &Arc<Key>, form, counts| {
        let m = request(&SET, key.active(), form, counts);
        let (mut p, own) = Pool::name(key.clone(), &m, [4; 3], &[1; 64]).unwrap();
        p.start(&own.repeat(5)).unwrap();
        p.pid().unwrap()
    };
    let other = Arc::new(rig::stores(3)[1].key(&SET, &[1, 2, 4]).unwrap());
    let key = &small()[0];
    let all =
        [pid(key, 1, [1, 2, 2]), pid(key, 2, [1, 2, 2]), pid(key, 1, [2, 1, 2]), pid(key, 1, [1, 4, 1])];
    for (i, x) in all.iter().enumerate() {
        assert!(all[..i].iter().all(|y| x != y) && *x != pid(&other, 1, [1, 2, 2]));
    }
}

/// (C2)
#[test]
fn the_list_holds_the_own_bytes() {
    for place in [1, 3] {
        let at = Err((Start, place, Refused));
        assert_eq!(with(true, Start, place, |m| m[32 * place] ^= 1), at);
        assert_eq!(with(true, Start, place, |m| m[32 * place + 31] ^= 1), at);
        assert_eq!(with(true, Start, place, |m| m.rotate_left(32)), at);
        assert_eq!(with(true, Start, place, |m| m.truncate(128)), Err((Start, place, Malformed)));
        assert_eq!(with(true, Start, place, |m| m.push(0)), Err((Start, place, Malformed)));
    }
}

/// (D2) and (D3). Eight attempts take 31 rounds of the engine for coins, and the powers take 32.
#[test]
fn joint_replies_have_both_parts_and_both_engines_test_them() {
    for (coin, last) in [(false, 30), (true, 31)] {
        let mut rig = Rig::at(coin, Engines(last));
        assert!(!rig.pools[0].roots_due());
        rig.next().unwrap();
        assert!(rig.step == Roots && rig.pools.iter().all(Pool::roots_due));
        for step in [Engines(1), Engines(30), Roots] {
            assert_eq!(with(coin, step, 3, |m| m.push(0)), Err((step, 3, Malformed)));
            assert_eq!(with(coin, step, 0, |m| m.truncate(m.len() - 1)), Err((step, 0, Malformed)));
        }
        let verdict = if coin { Engines(31) } else { Roots };
        for place in [0, 4] {
            assert_eq!(with(coin, verdict, place, |m| m[0] ^= 1), Err((verdict, place, Test)));
        }
        let mut rig = Rig::at(coin, Engines(2));
        rig.asks.iter_mut().for_each(|m| m[0] ^= 1);
        assert_eq!(rig.signs(), Err((verdict, 0, Test)));
    }
    for round in [1, 2, 30, 31] {
        let step = Engines(round);
        let tail = |m: &mut Vec<u8>| m.len() - 32;
        let twice = |m: &mut Vec<u8>| {
            let at = tail(m);
            second(&mut m[at..])
        };
        assert_eq!(with(true, step, 4, twice), Err((step, 4, Malformed)));
        let mut rig = Rig::at(true, step);
        for m in &mut rig.asks {
            let at = tail(m);
            m[at] ^= 1;
        }
        assert_eq!(rig.signs(), Err((Roots, 0, Test)));
    }
    for place in [0, 4] {
        for at in [0, 8, 16, 24] {
            assert_eq!(with(true, Roots, place, |m| m[at] ^= 1), Err((Roots, place, Test)));
        }
        assert_eq!(with(true, Roots, place, |m| second(m)), Err((Roots, place, Malformed)));
    }
}

/// With more attempts both engines end in one round, and then the powers end first.
#[test]
fn either_engine_may_end_first() {
    for (attempts, last) in [(17, 31), (140, 32)] {
        let shape = Shape { coin: true, series: 1, blocks: 1, attempts };
        let rig = || Rig::on(small(), shape, Seeds::Fixed("longer"));
        let mut honest = rig();
        honest.until(Engines(last)).unwrap();
        honest.next().unwrap();
        assert_eq!((honest.step, honest.asks[0].len()), (Roots, if last == 31 { 64 } else { 32 }));
        assert_eq!(honest.signs(), Ok(true));
        let step = if last == 31 { Roots } else { Engines(32) };
        let mut changed = rig();
        changed.until(step).unwrap();
        let at = changed.asks[3].len() - 32;
        changed.asks[3][at] ^= 1;
        assert_eq!(changed.signs(), Err((step, 3, Test)));
    }
}

/// A step of the pool out of turn ends the pool, and a step of a block changes nothing before it is ready.
#[test]
fn steps_of_a_pool_come_once_and_in_order() {
    let steps = [Start, Engines(1), Engines(31), Roots, Toss, Echo, Ready];
    for now in steps {
        for (other, place) in steps.iter().flat_map(|&s| [(s, 0), (s, 3)]) {
            let same = other == now || matches!((other, now), (Engines(_), Engines(_)));
            if same || (now == Ready && place == 3) {
                continue;
            }
            let mut rig = Rig::at(true, now);
            let m = rig.asks[place].clone();
            assert_eq!(rig.call(other, place, &m), Err(Refused), "{other:?} at {now:?}");
            assert_eq!(rig.ask(place), Err(Refused));
        }
        let mut rig = Rig::at(true, now);
        for step in [Commit, Reveal, Score, Prove, Coin, Second, Open, Answer] {
            assert_eq!(rig.call(step, 0, &[0, 0]), Err(Refused));
        }
        assert_eq!(rig.pools[0].ahead(0), Err(Refused));
        rig.pools[0].close(0);
        if !matches!(now, Engines(_)) {
            let mut twice = Rig::at(true, now);
            twice.ask(1).unwrap();
            assert_eq!(twice.ask(1), Err(Refused));
        }
        assert_eq!(rig.signs(), Ok(true));
    }
    let mut rig = Rig::at(false, Commit);
    assert_eq!(rig.call(Ready, 0, &[0; 128]), Err(Refused));
    assert_eq!(rig.ask(0), Err(Refused));
}

/// A refusal ends the pool, so no test can be tried twice.
#[test]
fn a_refusal_ends_the_pool() {
    for step in [Start, Engines(3), Engines(31), Roots, Toss, Echo, Ready] {
        for flip in [false, true] {
            let mut rig = Rig::at(true, step);
            let mut m = rig.asks[0].clone();
            if flip {
                m[0] ^= 1;
            } else {
                m.push(0);
            }
            if rig.call(step, 0, &m).is_err() {
                assert_eq!((rig.pools[0].stored(), rig.ask(0)), (0, Err(Refused)));
            } else {
                assert!(flip && matches!(step, Engines(3) | Toss));
            }
        }
    }
}

/// (C4), and the roles at Roots and Toss.
#[test]
fn the_toss_binds_all_roots_at_signers_and_helpers() {
    let rig = Rig::at(false, Toss);
    assert_eq!(rig.sent.iter().map(Vec::len).collect::<Vec<_>>(), [1152, 1152, 1152, 0, 0]);
    assert_eq!(rig.pools.iter().map(Pool::signs).collect::<Vec<_>>(), [true, true, true, false, false]);
    let (long, digest) = (rig.asks[0].clone(), rig.asks[3].clone());
    for coin in [false, true] {
        // The polynomial passes through the points of the signers, so a false list there shows at the helpers.
        for at in [5, 1023, 1024, 1151, 1152, 2303] {
            assert_eq!(with(coin, Toss, 1, |m| m[at] ^= 1), Err((Echo, 3, Test)));
        }
        assert_eq!(with(coin, Toss, 1, |m| m.rotate_left(1152)), Err((Echo, 3, Test)));
        for at in [0, 63] {
            assert_eq!(with(coin, Toss, 4, |m| m[at] ^= 1), Err((Echo, 4, Test)));
        }
    }
    for place in [0, 2, 3] {
        assert_eq!(with(false, Toss, place, |m| m.push(0)), Err((Toss, place, Malformed)));
        assert_eq!(with(false, Toss, place, |m| m.truncate(m.len() - 1)), Err((Toss, place, Malformed)));
    }
    assert_eq!(with(false, Toss, 0, |m| m.clone_from(&digest)), Err((Toss, 0, Malformed)));
    assert_eq!(with(false, Toss, 3, |m| m.clone_from(&long)), Err((Toss, 3, Malformed)));
}

/// (C5)
#[test]
fn the_polynomial_is_tested_and_has_one_form() {
    for place in [2, 3] {
        for c in 0..3 {
            assert_eq!(with(false, Echo, place, |m| m[32 * c] ^= 1), Err((Echo, place, Test)));
            let twice = |m: &mut Vec<u8>| second(&mut m[32 * c..32 * c + 32]);
            assert_eq!(with(false, Echo, place, twice), Err((Echo, place, Malformed)));
        }
        assert_eq!(with(false, Echo, place, |m| m.extend([0; 32])), Err((Echo, place, Malformed)));
        assert_eq!(with(false, Echo, place, |m| m.truncate(64)), Err((Echo, place, Malformed)));
    }
}

/// (D6): a false polynomial through the point of one holder passes there, and no signer is then ready.
#[test]
fn a_false_toss_at_one_holder_readies_no_signer() {
    for place in [0, 2, 4] {
        let mut rig = Rig::at(false, Echo);
        let m = &mut rig.asks[place];
        let read = |c: usize| Reader::new(&m[32 * c..]).field().unwrap();
        let (low, high) = (read(0) - Fe::small(place as u64 + 1), read(1) + Fe::ONE);
        m[..64].copy_from_slice(&[low.encode(), high.encode()].concat());
        rig.next().unwrap();
        (0..3).for_each(|a| assert_eq!(rig.ask(a), Err(Test)));
    }
}

/// (D6)
#[test]
fn each_tag_is_tested() {
    for at in (0..128).step_by(31) {
        assert_eq!(with(false, Ready, 1, |m| m[at] ^= 1), Err((Ready, 1, Test)));
    }
    assert_eq!(with(false, Ready, 1, |m| m[64..].rotate_left(32)), Err((Ready, 1, Test)));
    assert_eq!(with(false, Ready, 1, |m| m.truncate(96)), Err((Ready, 1, Malformed)));
    assert_eq!(with(false, Ready, 1, |m| m.extend([0; 32])), Err((Ready, 1, Malformed)));
    // Changes that cancel in a sum, a signer's own tag sent back, and the tags of another pool.
    assert_eq!(with(false, Ready, 1, |m| (m[0], m[32]) = (m[0] ^ 1, m[32] ^ 1)), Err((Ready, 1, Test)));
    let mut rig = Rig::at(false, Ready);
    let own = rig.sent[1][..32].to_vec();
    rig.asks[1][..32].copy_from_slice(&own);
    assert_eq!(rig.ask(1), Err(Test));
    let mut other = Rig::on(small(), shape(false), Seeds::Fixed("other"));
    other.until(Ready).unwrap();
    assert_eq!(with(false, Ready, 1, |m| m.clone_from(&other.asks[1])), Err((Ready, 1, Test)));
}

#[test]
fn a_helper_deposits_once_and_holds_no_pool() {
    for (coin, places) in [(false, 345), (true, 98)] {
        let mut rig = Rig::at(coin, Echo);
        let m = rig.asks[3].clone();
        rig.next().unwrap();
        let deposits = 32 * (128 * 3 + 2) + 2 * 32 * (places * 3 + 1) + 8 * 32;
        assert_eq!(
            rig.sent.iter().map(Vec::len).collect::<Vec<_>>()[2..],
            [64, 96 + deposits, 96 + deposits]
        );
        assert_eq!(rig.call(Echo, 3, &m), Err(Refused));
        assert_eq!(rig.call(Ready, 4, &[0; 128]), Err(Refused));
        assert_eq!(rig.call(Commit, 3, &[0, 0]), Err(Refused));
        assert_eq!((rig.pools[3].stored(), rig.signs()), (0, Ok(true)));
    }
}

/// (C3)
#[cfg(feature = "lab")]
#[test]
fn a_kappa_that_does_not_fit_is_not_sent() {
    let mut rig = Rig::at(false, Roots);
    rig.pools[1].cheat(glaze_helped::ahead::lab::Cheat { long: 1, ..Default::default() });
    assert_eq!(rig.signs(), Err((Roots, 1, Abort::Own)));
}

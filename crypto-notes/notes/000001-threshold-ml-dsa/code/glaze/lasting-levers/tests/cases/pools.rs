//! Request, start and the rounds of the session.
use crate::common::host::{Ask, Host};
use crate::common::play::{self, Play, why};
use crate::common::{self, LEVERS, SMALL};
use glaze_joined::form::{BOUND, Form as Kind};
use glaze_lasting_levers::class::Class;
use glaze_lasting_levers::coordinator::{self, commit_request};
use glaze_lasting_levers::error::Abort;
use glaze_lasting_levers::member::Member;
use glaze_lasting_levers::params::Form;
use glaze_lasting_levers::pool::{Levers, Request};
use glaze_lasting_levers::sign::{Signer, Step};
use glaze_lasting_levers::zq::Zq;
use moulin_mpc::error::Abort as Engine;
use std::sync::Arc;

#[test]
fn a_member_needs_a_plain_key_of_its_group_and_keys_that_differ() {
    let (group, mut keys) = play::keys(5, 2, true);
    let member = Member::of(&group, &keys[2]).expect("a member");
    assert_eq!(
        (member.key(), member.party(), member.threshold(), member.parties()),
        (&group.digest, 2, 5, 5)
    );
    keys[0].group[0] ^= 1;
    keys[1].pairs[4] = [0; 32];
    keys[2].pairs[2] = keys[2].pairs[0];
    assert!(keys[..3].iter().all(|k| Member::of(&group, k).err() == Some(Abort::Task)));
    let mut group = Arc::into_inner(group).expect("one owner");
    for kind in [Kind::TOSSED, Kind { kind: BOUND, level: 192 }, Kind { level: 228, ..Kind::PLAIN }] {
        (group.row.form, keys[3].form) = (kind, kind);
        assert!(keys[3].serves(&group));
        assert_eq!(Member::of(&group, &keys[3]).err(), Some(Abort::Task));
    }
    let fits =
        |party, t, n: u8| Member::made([0; 64], party, t, &Vec::from_iter((1..=n).map(|x| [x; 32]))).is_ok();
    assert!(fits(3, 2, 4) && fits(0, 4, 4) && fits(31, 17, 32));
    assert!(!fits(4, 2, 4) && !fits(0, 1, 4) && !fits(0, 5, 4) && !fits(0, 2, 3) && !fits(0, 2, 33));
}

#[test]
fn a_request_outside_the_row_or_the_caps_is_refused() {
    let mut group = Arc::into_inner(play::keys(3, 2, true).0).expect("one owner");
    let made = |g: &_, set: &[usize], blocks, groups| {
        Request::new(g, &[1; 64], SMALL, set, blocks, groups, LEVERS).err()
    };
    assert_eq!(made(&group, &[0, 1, 2, 3, 4], 1, 1), None);
    for set in
        [&[0, 1, 2, 3][..], &[0, 1, 2, 4, 3], &[0, 1, 1, 3, 4], &[0, 1, 2, 3, 5], &[0, 1, 2, 3, 4, 5], &[]]
    {
        assert_eq!(made(&group, set, 1, 1), Some(Abort::Task));
    }
    for (blocks, groups) in [(0, 1), (1, 0), (1, 65), (200, 1), (usize::MAX, 1)] {
        assert_eq!(made(&group, &[0, 1, 2, 3, 4], blocks, groups), Some(Abort::Task));
    }
    for kind in [Kind { kind: BOUND, level: 192 }, Kind { level: 228, ..Kind::PLAIN }, Kind::TOSSED] {
        group.row.form = kind;
        assert_eq!(made(&group, &[0, 1, 2, 3, 4], 1, 1), Some(Abort::Task));
    }
    group.row.form = Kind::PLAIN;
    // One block ahead needs four rounds or fewer, which a chain of ten has with no tree.
    for (chain, ahead, fits) in [(10, true, true), (11, true, false), (11, false, true)] {
        let (old, levers) = (group.row.core.chain, Levers { tree: false, ahead, ..LEVERS });
        group.row.core.chain = chain;
        assert_eq!(Request::new(&group, &[1; 64], SMALL, &[0, 1, 2, 3, 4], 1, 1, levers).is_ok(), fits);
        group.row.core.chain = old;
    }
    group.follows.numbers.b += 10_000;
    assert_eq!(made(&group, &[0, 1, 2, 3, 4], 1, 1), Some(Abort::Task));
    group.follows.numbers.b -= 10_000;
    for (t, signers, n, fits) in
        [(2, 2, 5, true), (1, 2, 5, false), (3, 2, 5, false), (3, 32, 40, true), (3, 33, 40, false)]
    {
        (group.row.core.t, group.row.core.signers, group.row.core.n) = (t, signers, n);
        assert_eq!(made(&group, &Vec::from_iter(0..signers), 1, 1).is_none(), fits);
    }
}

#[test]
fn the_task_names_each_field() {
    let (group, hosts) = play::hosts(5, 2, true);
    let (name, set) = (*hosts[0].loaded.name(), [0, 1, 2, 3, 4]);
    let plain = Levers { ahead: false, ..LEVERS };
    let task = |g: &_, store, form, b, groups, levers| {
        coordinator::Pool::new(&Request::new(g, store, form, &set, b, groups, levers).expect("a request")).1
    };
    let mut all = vec![task(&group, &name, SMALL, 2, 2, plain), task(&group, &[0; 64], SMALL, 2, 2, plain)];
    all.extend([task(&group, &name, Form::SAMPLES, 2, 2, plain), task(&group, &name, SMALL, 3, 2, plain)]);
    all.extend([task(&group, &name, SMALL, 2, 3, plain), task(&group, &name, SMALL, 2, 2, LEVERS)]);
    all.push(task(&group, &name, SMALL, 2, 2, Levers { tree: false, ..plain }));
    for class in [Class::B, Class::C, Class::HashedA, Class::HashedB, Class::HashedC] {
        all.push(task(&group, &name, SMALL, 2, 2, Levers { class, ..plain }));
    }
    let mut other = Arc::into_inner(play::keys(5, 2, true).0).expect("one owner");
    let changes: [fn(&mut glaze_joined::keys::Group); 6] = [
        |g| g.row.core.per_block += 1,
        |g| g.row.core.chain += 1,
        |g| g.row.comb = 64,
        |g| g.follows.far += 1,
        |g| g.name[9] ^= 1,
        |g| g.digest[9] ^= 1,
    ];
    for change in changes {
        change(&mut other);
        all.push(task(&other, &name, SMALL, 2, 2, plain));
    }
    let count = all.len();
    all.sort();
    all.dedup();
    assert_eq!(all.len(), count);
}

#[test]
fn a_start_that_does_not_fit_is_refused_and_leaves_the_old_pool() {
    let mut p = Play::new(5, 2, 1, 1);
    p.upto(1);
    let (g, name, set) = (p.group.clone(), *p.hosts[0].loaded.name(), [0, 1, 2, 3, 4]);
    let made =
        |store, form, blocks| Request::new(&g, store, form, &set, blocks, 1, LEVERS).expect("a request");
    let task = |r: &Request| coordinator::Pool::new(r).1;
    let start =
        |h: &mut Host, r: &Request, task: &[u8], fresh| h.start(r, task, &[fresh; 64]).map_err(why).err();
    let (own, h) = (made(&name, SMALL, 1), &mut p.hosts[1]);
    assert_eq!(start(h, &own, &task(&made(&name, SMALL, 2)), 9), Some(Abort::Task));
    assert_eq!(start(h, &own, &task(&own)[1..], 9), Some(Abort::Task));
    assert_eq!(start(h, &own, &task(&own), 0), Some(Abort::Bytes));
    for other in [made(&[1; 64], SMALL, 1), made(&name, Form::small(2, 1, [2, 2]), 1)] {
        assert_eq!(start(h, &other, &task(&other), 9), Some(Abort::Task));
    }
    p.ready();
    // The store of another party, of another threshold and of another key, and keys that do not fit the request.
    let signer = |change: &dyn Fn(&mut glaze_joined::keys::Key)| {
        let mut key = play::keys(5, 2, true).1.remove(1);
        change(&mut key);
        Signer::new(g.clone(), key)
    };
    let tried = |mut s: Signer, loaded| s.start(loaded, &own, &task(&own), 0, &[9; 64]).err();
    assert_eq!(tried(signer(&|_| ()), &p.hosts[1].loaded), None);
    assert_eq!(tried(signer(&|_| ()), &p.hosts[2].loaded), Some(Abort::Task));
    assert_eq!(tried(signer(&|k| k.set = vec![0, 1, 2, 4, 3]), &p.hosts[1].loaded), Some(Abort::Task));
    assert_eq!(tried(signer(&|k| k.pairs[3] = k.pairs[2]), &p.hosts[1].loaded), Some(Abort::Task));
    for j in [1, 4] {
        assert_eq!(tried(signer(&|k| k.pairs[j][0] ^= 1), &p.hosts[1].loaded), Some(Abort::Task));
    }
    assert_eq!(tried(signer(&|k| k.form = Kind::TOSSED), &p.hosts[1].loaded), Some(Abort::Task));
    let store = |key: [u8; 64], t, n: usize| {
        let all = play::keys(5, 2, true).1;
        let pair = |i: usize, j: usize| if i.max(j) < 5 { all[i].pairs[j] } else { [(i + j) as u8; 32] };
        let member = |i| Member::made(key, i, t, &Vec::from_iter((0..n).map(|j| pair(i, j))));
        let members = Vec::from_iter((0..n).map(|i| member(i).expect("a member")));
        let (store, marks) =
            glaze_lasting_levers::deal::stores(SMALL, &members, &[3; 32]).0.remove(1).write();
        glaze_lasting_levers::store::Loaded::settled(&members[1], &store, &marks).expect("a store")
    };
    let (own_key, other_key) = (g.digest, [4; 64]);
    for (key, t, n, fits) in
        [(own_key, 5, 5, true), (other_key, 5, 5, false), (own_key, 4, 5, false), (own_key, 5, 6, false)]
    {
        let loaded = store(key, t, n);
        let r = Request::new(&g, loaded.name(), SMALL, &set, 1, 1, LEVERS).expect("a request");
        assert_eq!(signer(&|_| ()).start(&loaded, &r, &task(&r), 0, &[9; 64]).is_ok(), fits);
    }
    // A key of another kind with its group, and the request of another key.
    let mut tossed = Arc::into_inner(play::keys(5, 2, true).0).expect("one owner");
    let mut key = play::keys(5, 2, true).1.remove(1);
    (tossed.row.form, key.form) = (Kind::TOSSED, Kind::TOSSED);
    assert_eq!(tried(Signer::new(Arc::new(tossed), key), &p.hosts[1].loaded), Some(Abort::Task));
    let mut other = Arc::into_inner(play::keys(5, 2, true).0).expect("one owner");
    other.digest[9] ^= 1;
    let r = Request::new(&other, &name, SMALL, &set, 1, 1, LEVERS).expect("a request");
    assert_eq!(
        signer(&|_| ()).start(&p.hosts[1].loaded, &r, &task(&r), 0, &[9; 64]).err(),
        Some(Abort::Task)
    );
    // The request of another group of the same key.
    let mut other = Arc::into_inner(play::keys(5, 2, true).0).expect("one owner");
    other.name[9] ^= 1;
    let r = Request::new(&other, &name, SMALL, &set, 1, 1, LEVERS).expect("a request");
    assert_eq!(
        signer(&|_| ()).start(&p.hosts[1].loaded, &r, &task(&r), 0, &[9; 64]).err(),
        Some(Abort::Task)
    );
    // A request with other numbers under the same name.
    other.name[9] ^= 1;
    other.follows.numbers.constant += 1;
    let r = Request::new(&other, &name, SMALL, &set, 1, 1, LEVERS).expect("a request");
    let started = signer(&|_| ()).start(&p.hosts[1].loaded, &r, &task(&r), 0, &[9; 64]);
    assert_eq!(started.err(), Some(Abort::Task));
}

#[test]
fn a_name_serves_one_pool_and_the_count_gives_a_new_one() {
    let mut p = Play::new(5, 2, 1, 1);
    let (request, task) = (p.request.clone(), coordinator::Pool::new(&p.request).1);
    let mut names = Vec::new();
    let again = (7, 1, Some(Abort::State));
    for (count, fresh, due) in [(7, 1, None), again, again, (8, 1, None), (8, 2, None)] {
        p.messages =
            play::sent(p.each(|_, h| Ok(h.signer.start(&h.loaded, &request, &task, count, &[fresh; 64])?)));
        (p.hub, p.round) = (coordinator::Pool::new(&request).0, 0);
        let replies = p.close();
        assert_eq!(p.deliver(&replies), vec![due; 5]);
        names.push(p.hub.public().sid);
    }
    assert!(names[0] == names[1] && names[2] != names[3] && names[3] != names[4]);
}

#[test]
fn a_refused_reply_ends_the_pool_in_each_round() {
    let mut p = Play::new(5, 1, 1, 1);
    for round in 0..7 + p.layout().rounds() {
        p.again();
        p.upto(round);
        let replies = p.close();
        let (short, long) = (&replies[1][..replies[1].len() - 1], [&replies[3][..], &[0]].concat());
        assert_eq!(p.hosts[1].round(short).map_err(why).err(), Some(Abort::Form));
        assert_eq!(p.hosts[3].round(&long).map_err(why).err(), Some(Abort::Form));
        assert_eq!(
            p.hosts[4].round(&replies[4][..replies[4].len() / 3]).map_err(why).err(),
            Some(Abort::Form)
        );
        assert_eq!(p.hosts[1].round(&replies[1]).map_err(why).err(), Some(Abort::State));
        assert!(p.hosts[2].round(&replies[2]).is_ok());
    }
    p.again();
    p.ready();
    assert_eq!((p.hosts[1].round(&[]).map_err(why).err(), p.pooled()), (Some(Abort::State), vec![true; 5]));
}

#[test]
fn lists_hold_the_own_entry_and_all_hold_one_list() {
    let mut p = Play::new(5, 1, 2, 1);
    // Round, place of the list in the reply, and length of an entry.
    for (round, at, entry) in [(0, 0, 64), (1, 0, 128), (1, 640, 160)] {
        for byte in [0, entry - 1] {
            p.again();
            p.upto(round);
            let mut replies = p.close();
            (0..2).for_each(|x| replies[x][at + entry + byte] ^= 1);
            // Party 1 misses its own entry. Party 0 goes on, but no echo reaches it on this view.
            let own = p.hosts[1].round(&replies[1]).map_err(why).err();
            assert_eq!(own, Some(Abort::Engine(Engine::OwnEntry)));
            replies[1][at + entry + byte] ^= 1;
            p.again();
            p.upto(round);
            let mut replies = p.close();
            replies[0][at + entry + byte] ^= 1;
            let mut refused = p.deliver(&replies);
            while refused == [None; 5] {
                let replies = p.close();
                refused = p.deliver(&replies);
            }
            let due = if round == 0 { Abort::Tag } else { Abort::Engine(Engine::Echo) };
            assert_eq!((refused, p.round), (vec![Some(due); 5], round + 1));
        }
    }
}

#[test]
fn a_secret_or_a_piece_that_misses_its_commitment_is_refused() {
    let mut p = Play::new(5, 1, 1, 1);
    let bends: [fn(&mut Signer); 2] = [Signer::bend_secret, Signer::bend_pieces];
    for (bend, class) in bends.into_iter().flat_map(|b| [(b, Class::A), (b, Class::HashedA)]) {
        for place in [0, 3, 4] {
            p.under(Levers { class, ..LEVERS });
            p.upto(1);
            bend(&mut p.hosts[place].signer);
            p.upto(2);
            let replies = p.close();
            assert_eq!(p.deliver(&replies), vec![Some(Abort::Opening); 5]);
        }
    }
}

#[test]
fn a_failed_test_of_the_noise_ends_the_pool() {
    let mut p = Play::new(5, 1, 1, 1);
    // The sums of z take 77 bits each. A low bit fails K4, and a high bit fails K3.
    for (class, from, at) in [(Class::A, 3, 0), (Class::HashedA, 2, 5 * 96)] {
        for (byte, bit, round, due) in [(0, 1, from + 1, Abort::Early), (9, 8, from, Abort::Projection)] {
            p.under(Levers { class, ..LEVERS });
            p.upto(from);
            let mut replies = p.close();
            replies.iter_mut().for_each(|r| r[at + byte] ^= bit);
            let mut refused = p.deliver(&replies);
            if p.round > from {
                let replies = p.close();
                refused = p.deliver(&replies);
            }
            assert_eq!((refused, p.round, p.pooled()), (vec![Some(due); 5], round, vec![false; 5]));
            let commit = commit_request(&p.hub.public(), 0);
            assert_eq!(p.one(0, Ask::Commit, &commit).err(), Some(Abort::State));
        }
    }
}

#[test]
fn no_step_takes_the_store_of_another_party() {
    let mut p = Play::new(5, 1, 1, 1);
    for round in [1, 4] {
        p.upto(round);
        let (replies, (low, high)) = (p.close(), p.hosts.split_at_mut(2));
        assert_eq!(low[1].signer.round(&mut high[2].loaded, &replies[1]).err(), Some(Abort::Task));
        if round == 4 {
            let h = &mut low[1];
            let Ok(Step::Write(write)) = h.signer.round(&mut h.loaded, &replies[1]) else {
                panic!("a write is due")
            };
            assert_eq!(h.signer.resume(&high[0].loaded).err(), Some(Abort::Task));
            // A second load of the own store does not open the verdict either.
            let member = Member::of(&p.group, h.signer.key()).expect("a member");
            let file = |name| h.disk.read(name).expect("a read").expect("a file");
            let again = glaze_lasting_levers::store::Loaded::settled(&member, &file("store"), &file("marks"));
            assert_eq!(h.signer.resume(&again.expect("a store")).err(), Some(Abort::Task));
            h.loaded.written(write).expect("the list that is owed");
            assert!(h.signer.resume(&h.loaded).is_ok());
        } else {
            assert_eq!(p.deliver(&replies), [None; 5]);
        }
    }
    assert!(p.marks().iter().all(Vec::is_empty));
}

#[test]
fn a_new_load_in_the_old_place_ends_the_pool() {
    let mut p = Play::new(5, 1, 1, 1);
    p.upto(4);
    let (replies, h) = (p.close(), &mut p.hosts[1]);
    assert!(matches!(h.signer.round(&mut h.loaded, &replies[1]), Ok(Step::Write(_))));
    let member = Member::of(&p.group, h.signer.key()).expect("a member");
    let file = |name| h.disk.read(name).expect("a read").expect("a file");
    h.loaded = glaze_lasting_levers::store::Loaded::settled(&member, &file("store"), &file("marks"))
        .expect("a store");
    assert_eq!(h.signer.resume(&h.loaded).err(), Some(Abort::Task));
}

#[test]
fn a_mark_found_while_a_verdict_waits_is_told_as_column() {
    for waits in [true, false] {
        let mut p = Play::new(5, 1, 1, 1);
        p.upto(4);
        let (replies, h) = (p.close(), &mut p.hosts[1]);
        if waits {
            let Ok(Step::Write(write)) = h.signer.round(&mut h.loaded, &replies[1]) else {
                panic!("a write")
            };
            h.loaded.written(write).expect("the list that is owed");
        }
        let write = h.loaded.tested(&[3], &[1]);
        h.loaded.written(write).expect("the list that is owed");
        let due = if waits { Abort::Column } else { Abort::Marked };
        assert_eq!((h.signer.resume(&h.loaded).err(), h.signer.pooled()), (Some(due), false));
    }
}

#[test]
fn no_step_runs_while_a_write_is_owed() {
    let mut p = Play::new(5, 1, 2, 1);
    p.upto(4);
    let (replies, commit) = (p.close(), commit_request(&p.hub.public(), 0));
    let (request, task) = (p.request.clone(), coordinator::Pool::new(&p.request).1);
    let h = &mut p.hosts[0];
    assert_eq!(h.signer.resume(&h.loaded).err(), Some(Abort::State));
    let Ok(Step::Write(write)) = h.signer.round(&mut h.loaded, &replies[0]) else { panic!("a write is due") };
    assert_eq!(h.signer.resume(&h.loaded).err(), Some(Abort::Unwritten));
    assert_eq!(h.round(&replies[0]).map_err(why).err(), Some(Abort::Unwritten));
    assert_eq!(h.start(&request, &task, &[9; 64]).map_err(why).err(), Some(Abort::Unwritten));
    h.approve(&[0; 64], &[], b"");
    for ask in [Ask::Commit, Ask::Reveal, Ask::Score, Ask::Prove, Ask::Weigh, Ask::Answer] {
        assert_eq!(h.block(ask, &commit, &[7; 32]).map_err(why).err(), Some(Abort::Unwritten));
    }
    h.loaded.written(write).expect("the list that is owed");
    assert_eq!(h.round(&replies[0]).map_err(why).err(), Some(Abort::State));
    assert_eq!(h.block(Ask::Commit, &commit, &[7; 32]).map_err(why).err(), Some(Abort::State));
    assert_eq!(h.signer.retire(1), Err(Abort::State));
    let first = h.signer.resume(&h.loaded).expect("the products");
    assert_eq!(h.signer.resume(&h.loaded).err(), Some(Abort::State));
    p.messages = vec![first];
    for x in 1..5 {
        let message = p.hosts[x].round(&replies[x]).expect("the products");
        p.messages.push(message);
    }
    p.round = 5;
    p.ready();
}

#[test]
fn a_false_opening_marks_its_prover_and_ends_each_pool_with_it() {
    let mut p = Play::new(5, 1, 1, 1);
    // A second signer of party 1 on the same store, whose pool is under way.
    let mut beside = Signer::new(p.group.clone(), play::keys(5, 1, true).1.remove(1));
    let task = coordinator::Pool::new(&p.request).1;
    beside.start(&p.hosts[1].loaded, &p.request, &task, 99, &[5; 64]).expect("a start");
    // All messages of a reply are tested, also after a failure.
    for x in [0, 3] {
        p.hosts[x].loaded.store().parts(1).0.joined[0] += Zq::ONE;
    }
    p.upto(4);
    let replies = p.close();
    assert_eq!(p.deliver(&replies), [None, Some(Abort::Column), None, None, None]);
    assert_eq!(p.marks(), [vec![], vec![0, 3], vec![], vec![], vec![]]);
    assert_eq!(beside.commit(&p.hosts[1].loaded, &[], &[1; 32]).err(), Some(Abort::Marked));
    assert!(!beside.pooled() && !p.hosts[1].signer.pooled());
    let request = p.request.clone();
    assert_eq!(p.hosts[1].start(&request, &task, &[9; 64]).map_err(why).err(), Some(Abort::Marked));
}

#[test]
fn two_sets_sign_from_one_store_and_a_mark_bars_only_sets_with_the_marked_party() {
    use common::keys::{Signing, Source};
    use common::run::{Counts, Desk};
    use harness::meter::{Meter, Phase};
    let seeds = harness::seed::Seeds::Fixed("two sets");
    let mut key = Signing::new(148, Kind::PLAIN, Source::Quick, seeds);
    let group = Arc::get_mut(&mut key.group).expect("one owner");
    (group.row.core.per_block, group.follows.score.level) = (2, 0);
    group.follows.score.window = glaze::params::P as i64;
    let mut disks: Vec<_> = common::dealt(SMALL, &key.members(), &[1; 32]).into_iter().map(Some).collect();
    let mut keys = [key.keys(0), key.keys(1)];
    let mut run = |s: usize, bend: bool, from| {
        let taken = key.sets[s].iter().map(|&i| disks[i].take().expect("a disk")).collect();
        let (mut hosts, mut meter) =
            (common::hosts(&key.group, taken, std::mem::take(&mut keys[s])), Meter::new(10));
        if bend {
            hosts[1].loaded.store().parts(0).0.joined[0] += Zq::ONE;
        }
        let request = common::request(&key.group, &hosts, 1, 1);
        meter.begin(Phase::Online);
        let mut desk = Desk { meter: &mut meter, group: &key.group, hosts: &mut hosts, seeds };
        let end = desk.first(&request, b"m", from, 0, &mut Counts::default());
        for (&i, h) in key.sets[s].iter().zip(hosts) {
            disks[i] = Some(h.disk);
            keys[s].push(h.signer.into_key());
        }
        end.map_err(|why| format!("{why:?}"))
    };
    assert!(run(0, false, 0).is_ok() && run(1, false, 100).is_ok());
    assert!(run(0, true, 200).is_err_and(|why| why.contains("Column")));
    assert!(run(0, false, 300).is_err_and(|why| why.contains("Marked")));
    assert!(!key.sets[1].contains(&1) && run(1, false, 400).is_ok());
}

#[test]
fn seven_of_ten_sign_for_ml_dsa_65() {
    use common::keys::{Signing, Source};
    use common::run::{Counts, Desk};
    use harness::meter::{Meter, Phase};
    let seeds = harness::seed::Seeds::Fixed("65");
    let key = Signing::new(211, Kind::PLAIN, Source::Quick, seeds);
    let mut group = key.group.clone();
    let mut disks = common::dealt(SMALL, &key.members(), &[6; 32]);
    disks.truncate(7);
    let keys = key.keys(0);
    drop(key);
    let wide = Arc::get_mut(&mut group).expect("one owner");
    (wide.row.core.per_block, wide.follows.score.level, wide.follows.score.window) =
        (2, 0, glaze::params::P as i64);
    let (mut hosts, mut meter) = (common::hosts(&group, disks, keys), Meter::new(10));
    let request = common::request(&group, &hosts, 2, 2);
    meter.begin(Phase::Online);
    let mut desk = Desk { meter: &mut meter, group: &group, hosts: &mut hosts, seeds };
    let signature = desk.first(&request, b"m", 0, 0, &mut Counts::default()).expect("a signature");
    assert_eq!(signature.len(), 3309);
}

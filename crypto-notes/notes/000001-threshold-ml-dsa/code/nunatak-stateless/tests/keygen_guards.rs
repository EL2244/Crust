//! Checks of a party in key generation, each shown alone beside a twin that passes: a party that lacks a pair key
//! counts and gives nothing under a key of zeros, stored key tags stay, each write on disk binds and serves by
//! itself, a pairing keeps the newest part, and pads and replies read what the design prints.
mod common;

use common::Ends;
use common::{certificate, first_coordinator, keygen_parties, last_step};
use harness::seed::Seeds;
use nunatak_stateless::bytes::Code;
use nunatak_stateless::engine::{self, Proof, Window};
use nunatak_stateless::keygen::coordinator::Status;
use nunatak_stateless::keygen::key::{self, STEP_CUBES, VALUES};
use nunatak_stateless::keygen::seeds::{self, Dealing, Header, Hello, Item, Listed, Purpose};
use nunatak_stateless::keygen::wire::{self, DEALS_CAP, Delivery, Given, Reply, Request};
use nunatak_stateless::keygen::{Disk, Party};
use nunatak_stateless::keys::Keys;
use nunatak_stateless::oracle::{Key, View, mac, prf, view};
use nunatak_stateless::{Abort, ext};

const SEEDS: Seeds = Seeds::Fixed("keygen guards");
const ZERO: Key = [0; 32];

fn secret(i: usize) -> Vec<u8> {
    ext::identity(&SEEDS.get("identity", i, 0)).1.to_vec()
}

fn ids() -> [Vec<u8>; 4] {
    [0, 1, 2, 3].map(|i| ext::identity(&SEEDS.get("identity", i, 0)).0)
}

/// A run up to its first delivery, with each request and reply, in which party 2 may be shown no item of party 3.
struct Run {
    purpose: Purpose,
    parties: Vec<Party>,
    log: Vec<(usize, Request, Reply)>,
    deliveries: Vec<(usize, Delivery)>,
}

impl Run {
    /// The run, stopped before the first request for which stop holds, or at the first delivery.
    fn until(withheld: bool, stop: fn(&Request) -> bool) -> (Run, Vec<(usize, Request)>) {
        let (purpose, mut parties) = keygen_parties(SEEDS);
        let pi = purpose.digest();
        let mut c = first_coordinator(&purpose);
        let (mut log, mut open) = (Vec::new(), Vec::new());
        for _ in 0..60 {
            if c.status() != Status::Going {
                break;
            }
            let requests = c.requests();
            if requests.iter().any(|(_, m)| stop(&bare(m))) {
                open = requests.iter().map(|(p, m)| (*p, bare(m))).collect();
                break;
            }
            for (p, m) in requests {
                let mut r = Request::decode(&m).unwrap();
                if withheld && p == 2 {
                    withhold(&mut r);
                }
                let r = r.encode();
                let out = parties[p].answer(&r).and_then(|b| Reply::decode_named(&b)).map(|x| x.1);
                if let Ok(reply) = &out {
                    log.push((p, bare(&r), reply.clone()));
                }
                c.take(p, out.map(|x| x.named(&wire::answers(&pi, p, &m))));
            }
        }
        let mut deliveries = Vec::new();
        if c.status() == Status::Deliver {
            deliveries = c.deliveries().iter().map(|(p, m)| (*p, Delivery::decode(m).unwrap())).collect();
        }
        (Run { purpose, parties, log, deliveries }, open)
    }

    fn whole(withheld: bool) -> Run {
        let (run, _) = Run::until(withheld, |_| false);
        assert!(!run.deliveries.is_empty(), "the run reached its delivery");
        run
    }

    fn ask(&mut self, p: usize, r: &Request) -> Result<Reply, Abort> {
        self.parties[p].answer(&r.encode()).and_then(|b| Reply::decode_named(&b)).map(|x| x.1)
    }

    fn last(&self, p: usize, kind: fn(&Request) -> bool) -> (Request, Reply) {
        let x = self.log.iter().rev().find(|x| x.0 == p && kind(&x.1)).expect("a request of that kind");
        (x.1.clone(), x.2.clone())
    }

    fn list(&self) -> Listed {
        match self.last(0, |r| matches!(r, Request::List { .. })).0 {
            Request::List { list, .. } => list,
            _ => unreachable!(),
        }
    }

    fn kd0(&self) -> View {
        let pi = self.purpose.digest();
        seeds::first_digest(&pi, &seeds::list_digest(&pi, &self.list()))
    }

    /// The view after both rounds of products, and the windows of the check.
    fn view(&self) -> (View, Vec<Window>) {
        let o1 = match self.last(2, |r| matches!(r, Request::Commit { .. })).0 {
            Request::Commit { opened, .. } => opened,
            _ => unreachable!(),
        };
        match self.last(2, |r| matches!(r, Request::Prove { .. })).0 {
            Request::Prove { opened, windows } => {
                (key::next_view(&key::next_view(&key::first_view(&self.kd0(), 0), &o1), &opened), windows)
            }
            _ => unreachable!(),
        }
    }

    fn hello(&self, p: usize) -> Hello {
        match self.last(p, |r| matches!(r, Request::Start)).1 {
            Reply::Hello(h) => h,
            _ => unreachable!(),
        }
    }

    /// Each dealer's header, and its item for party j.
    fn items(&self, j: usize) -> Vec<(Header, Item)> {
        let mut out = Vec::new();
        for (_, _, reply) in &self.log {
            if let Reply::Deal(d) = reply
                && let Some(k) = d.item_for(j)
            {
                out.push((d.header.clone(), d.items[k].clone()));
            }
        }
        out
    }

    /// The request of a list of the two dealers that the run did not list, for party j.
    fn another_list(&self, j: usize) -> Request {
        let listed = self.list();
        let mut list: Listed = Vec::new();
        for (_, _, reply) in &self.log {
            if let Reply::Deal(d) = reply
                && seeds::listed_at(&listed, d.header.from).is_none()
            {
                list.push(d.header.clone());
            }
        }
        list.sort_by_key(|h| h.from);
        assert_eq!(list.len(), 2);
        Request::List { list, deals: self.items(j), forwards: Vec::new(), windows: Vec::new() }
    }

    fn delivery(&self, p: usize) -> Delivery {
        self.deliveries.iter().find(|d| d.0 == p).expect("a delivery").1.clone()
    }

    /// Party p's stored keys after a delivery marked last.
    fn finish(&mut self, p: usize, mut d: Delivery) -> Keys {
        d.last = true;
        Keys::decode(&self.parties[p].end(&d.encode()).unwrap()).unwrap()
    }

    fn restore(&self, p: usize, disk: &Disk) -> Party {
        Party::restore(p, &self.purpose, &secret(p), &disk.encode()).unwrap()
    }

    /// A request of the commit on the other list, under the accepts of parties 0 to 2 and a named coordinator's
    /// signature.
    fn commit_on_another_list(&self, parties: &mut [Party]) -> Request {
        let pi = self.purpose.digest();
        let (mut accepts, mut lambda) = (Vec::new(), [0; 64]);
        for j in 0..3 {
            let other = self.another_list(j);
            if let Request::List { list, .. } = &other {
                lambda = seeds::list_digest(&pi, list);
            }
            match answer(&mut parties[j], &other).unwrap() {
                Reply::Accept { sig, .. } => accepts.push((j, sig)),
                other => panic!("an accept, not {other:?}"),
            }
        }
        let certificate = Some(certificate(&pi, &lambda, accepts, 0));
        Request::Commit { certificate, opened: vec![0; VALUES], windows: Vec::new() }
    }

    /// The request that repairs party 1 from what party 0 stored, with this many commits.
    fn repair_of_one(&self, count: usize) -> Request {
        let disk = self.parties[0].disk();
        let (committed, last) = (disk.committed.as_ref().unwrap(), disk.last.as_ref().unwrap());
        Request::Repair {
            list: committed.list.clone(),
            deals: self.items(1),
            forwards: Vec::new(),
            replies: last.replies.clone(),
            finals: last.finals.clone(),
            commits: committed.commits[..count].to_vec(),
        }
    }
}

/// Takes the items of party 3 out of a list request, alone or at the start of a whole request.
fn withhold(r: &mut Request) {
    match r {
        Request::List { deals, .. } => deals.retain(|d| d.0.from != 3),
        Request::Whole(steps) => withhold(&mut steps[0]),
        _ => {}
    }
}

fn answer(p: &mut Party, r: &Request) -> Result<Reply, Abort> {
    p.answer(&r.encode()).and_then(|b| Reply::decode_named(&b)).map(|x| x.1)
}

fn proof_bytes(p: &Proof) -> Vec<u8> {
    let mut out = Vec::new();
    p.put(&mut out);
    out
}

// A party that lacks a pair key counts nothing under zeros.

/// Party 2 lacks the part of party 3, and is shown 3's proof under a MAC of zeros, or under 3's signature.
fn ends_with_proof_of_three(signed: bool) -> Result<Reply, Abort> {
    let (mut run, _) = Run::until(true, |r| matches!(r, Request::Cubes { .. }));
    let (v2, windows) = run.view();
    let ctx = engine::gamma(&v2, &windows).0;
    let mut r = run.last(2, |r| matches!(r, Request::Ends { .. })).0;
    if let Request::Ends { proofs } = &mut r {
        let k = proofs.iter().position(|x| x.0 == 3).expect("party 3 proves");
        assert!(proofs[k].3.is_some());
        if !signed {
            let code = Code::new().fixed(&ctx).number(3).number(2).string(&proof_bytes(&proofs[k].1));
            proofs[k].2 = mac(&ZERO, b"proof", &code.bytes);
            proofs[k].3 = None;
        }
    }
    run.ask(2, &r)
}

#[test]
fn a_proof_under_a_mac_of_zeros_draws_a_complaint() {
    assert_eq!(ends_with_proof_of_three(false), Ok(Reply::Complain(vec![3])));
}

#[test]
fn twin_the_same_proof_under_a_signature_is_taken() {
    assert!(matches!(ends_with_proof_of_three(true), Ok(Reply::Ends { .. })));
}

/// Party 2 lacks the part of party 3, and is shown the ends of party 0 and of one more: party 1 under its true MAC,
/// or party 3 under a MAC of zeros.
fn cubes_with_ends_of(other: usize) -> Result<Reply, Abort> {
    let (mut run, open) = Run::until(true, |r| matches!(r, Request::Cubes { .. }));
    let (v2, windows) = run.view();
    let ctx = engine::gamma(&v2, &windows).0;
    let mut code = Code::new().fixed(&ctx);
    if let Request::Ends { proofs } = run.last(2, |r| matches!(r, Request::Ends { .. })).0 {
        for x in &proofs {
            code = code.number(x.0 as u32).string(&proof_bytes(&x.1));
        }
    }
    let d = view(b"proofs", &code.bytes);
    let mut r = open.into_iter().find(|x| x.0 == 2).unwrap().1;
    if let Request::Cubes { ends, .. } = &mut r {
        ends.retain(|e| e.0 == 0 || e.0 == other);
        assert_eq!(ends.len(), 2);
        for e in ends.iter_mut().filter(|e| e.0 == 3) {
            let code = Code::new().fixed(&ctx).fixed(&d).number(3).number(2);
            e.2 = mac(&ZERO, b"ends", &code.fixed(&key::values_digest(&e.1)).bytes);
        }
    }
    run.ask(2, &r)
}

#[test]
fn ends_under_a_mac_of_zeros_do_not_count() {
    assert_eq!(cubes_with_ends_of(3), Err(Abort::Proof));
}

#[test]
fn twin_ends_under_two_true_macs_count() {
    assert!(matches!(cubes_with_ends_of(1), Ok(Reply::Vector { .. })));
}

/// Party 2 lacks the part of party 3, and is shown the opening of the cubes under the MAC of party 0 and one more.
fn opening_with_mac_of(other: usize) -> Result<Reply, Abort> {
    let (mut run, open) = Run::until(true, |r| matches!(r, Request::Key { .. }));
    let (kd0, v2) = (run.kd0(), run.view().0);
    let three = match run.last(3, |r| matches!(r, Request::Cubes { .. })).1 {
        Reply::Vector { values, .. } => values,
        _ => unreachable!(),
    };
    let mut r = open.into_iter().find(|x| x.0 == 2).unwrap().1;
    if let Request::Key { tags, .. } = &mut r {
        tags[3] = key::open_tag(&ZERO, &kd0, STEP_CUBES, &v2, 3, 2, &three);
        tags[4 - other] = [1; 32];
    }
    run.ask(2, &r)
}

#[test]
fn an_opening_under_a_mac_of_zeros_does_not_count() {
    assert_eq!(opening_with_mac_of(3), Err(Abort::Tag));
}

#[test]
fn twin_an_opening_under_two_true_macs_counts() {
    assert!(matches!(opening_with_mac_of(1), Ok(Reply::Vector { .. })));
}

/// Party 2 lacks the part of party 3 and holds party 1's set about party 0. A set or hash from party 3 under zeros.
fn tags_of_three_under_zeros(full: bool) -> Keys {
    let mut run = Run::whole(true);
    let mut d = run.delivery(2);
    match run.ask(1, &Request::Tags { to: 2, about: 0 }).unwrap() {
        Reply::Given(g) => d.given = vec![g],
        other => panic!("a set in full, not {other:?}"),
    }
    let keys = run.finish(2, d.clone());
    d.given = vec![key::give_one(&ZERO, &keys.kd, 3, 2, 0, full, &keys.key_tags[0][1])];
    run.finish(2, d)
}

#[test]
fn a_set_under_a_key_of_zeros_is_not_kept() {
    let keys = tags_of_three_under_zeros(true);
    assert!(!keys.key_tags[0][1].is_empty(), "the twin: the set under a true pair key is kept");
    assert!(keys.key_tags[0][3].is_empty());
}

#[test]
fn a_hash_under_a_key_of_zeros_confirms_nothing() {
    let keys = tags_of_three_under_zeros(false);
    assert!(!keys.key_tags[0][1].is_empty(), "the twin: the set under a true pair key is kept");
    assert!(keys.key_tags[0][3].is_empty());
}

#[test]
fn a_party_gives_no_key_tags_to_a_peer_whose_pair_key_it_lacks() {
    let mut run = Run::whole(true);
    assert_eq!(run.ask(2, &Request::Tags { to: 3, about: 0 }), Err(Abort::Key));
    assert!(matches!(run.ask(2, &Request::Tags { to: 1, about: 0 }), Ok(Reply::Given(_))));
    match run.last(2, |r| matches!(r, Request::Final { .. })).1 {
        Reply::Final { given, .. } => {
            assert!(given.iter().all(|g| g.to != 3) && given.iter().any(|g| g.to == 1));
        }
        _ => unreachable!(),
    }
    let d = run.delivery(2);
    assert_eq!(run.finish(2, d).lacks, [false, false, false, true]);
}

// Stored key tags stay.

/// A whole run, and party 2's keys after its delivery.
fn after_delivery() -> (Run, Keys) {
    let mut run = Run::whole(false);
    let d = run.delivery(2);
    let keys = run.finish(2, d);
    (run, keys)
}

#[test]
fn a_stored_set_is_not_replaced() {
    // Party 3 gives another set about party 0 under its true pair key, after party 2 stored the first.
    let (mut run, keys) = after_delivery();
    let mut other = keys.key_tags[0][3].clone();
    other[0][0] = (other[0][0] + 1) % 8_380_417;
    let given: Given = key::give_one(&keys.pair[3], &keys.kd, 3, 2, 0, true, &other);
    let mut d = run.delivery(2);
    d.given = vec![given.clone()];
    assert!(run.finish(2, d.clone()).key_tags[0][3] == keys.key_tags[0][3]);
    // The twin: a party that holds no set from party 3 takes this one.
    let mut fresh = Run::whole(false);
    assert!(fresh.finish(2, d).key_tags[0][3] == other);
}

#[test]
fn a_matching_hash_does_not_replace_a_stored_set() {
    // Party 3 gives a false set, and later the hash of party 1's true set: its stored set stays.
    let (mut whole, keys) = after_delivery();
    let truth = keys.key_tags[0][1].clone();
    let mut other = truth.clone();
    other[0][0] = (other[0][0] + 1) % 8_380_417;
    let of_one = match whole.ask(1, &Request::Tags { to: 2, about: 0 }).unwrap() {
        Reply::Given(g) => g,
        other => panic!("a set in full, not {other:?}"),
    };
    let hash = key::give_one(&keys.pair[3], &keys.kd, 3, 2, 0, false, &truth);
    for stored in [true, false] {
        let mut run = Run::whole(false);
        let mut d = run.delivery(2);
        d.given = vec![of_one.clone()];
        if stored {
            d.given.push(key::give_one(&keys.pair[3], &keys.kd, 3, 2, 0, true, &other));
        }
        run.finish(2, d.clone());
        d.given = vec![hash.clone()];
        let held = run.finish(2, d).key_tags[0][3].clone();
        assert!(held == if stored { other.clone() } else { truth.clone() });
    }
}

#[test]
fn a_hash_that_differs_confirms_nothing() {
    let (mut whole, keys) = after_delivery();
    let mut other = keys.key_tags[0][1].clone();
    let of_one = match whole.ask(1, &Request::Tags { to: 2, about: 0 }).unwrap() {
        Reply::Given(g) => g,
        other => panic!("a set in full, not {other:?}"),
    };
    for differs in [false, true] {
        other[0][0] = (other[0][0] + differs as u32) % 8_380_417;
        let mut run = Run::whole(false);
        let mut d = run.delivery(2);
        d.given = vec![of_one.clone(), key::give_one(&keys.pair[3], &keys.kd, 3, 2, 0, false, &other)];
        assert_eq!(run.finish(2, d).key_tags[0][3].is_empty(), differs);
    }
}

// Each write on disk binds and serves by itself.

/// Party 1's disk after a run, with the mark, the commits and the final state each kept or not.
fn disk_with(run: &Run, mark: bool, commits: bool, last: bool) -> Disk {
    let mut disk = common::copied(&run.parties[1]);
    if !mark {
        disk.marked = None;
    }
    if !commits {
        disk.committed = None;
    }
    if !last {
        disk.last = None;
    }
    disk
}

#[test]
fn a_party_with_commits_answers_another_list_with_them() {
    let run = Run::whole(false);
    let other = run.another_list(1);
    for last in [false, true] {
        let mut back = run.restore(1, &disk_with(&run, true, true, last));
        let before = back.disk().encode();
        match answer(&mut back, &other) {
            Ok(Reply::Marks { commits: Some((list, _)), .. }) => assert!(list == run.list()),
            other => panic!("its commits, not {other:?}"),
        }
        assert!(back.disk().encode() == before, "final state {last}");
    }
    let mut marked = run.restore(1, &disk_with(&run, true, false, false));
    assert!(matches!(answer(&mut marked, &other), Ok(Reply::Accept { .. })));
}

#[test]
fn a_final_state_with_no_commits_is_refused() {
    let run = Run::whole(false);
    for commits in [false, true] {
        let disk = disk_with(&run, true, commits, true).encode();
        assert_eq!(Party::restore(1, &run.purpose, &secret(1), &disk).is_ok(), commits);
    }
}

#[test]
fn each_write_gives_the_bytes_of_its_list() {
    let run = Run::whole(false);
    let bare =
        Request::List { list: run.list(), deals: Vec::new(), forwards: Vec::new(), windows: Vec::new() };
    for k in 0..2 {
        let mut back = run.restore(1, &disk_with(&run, k == 0, k == 1, false));
        assert!(matches!(answer(&mut back, &bare), Ok(Reply::Accept { .. })), "write {k}");
    }
    let mut empty = run.restore(1, &disk_with(&run, false, false, false));
    assert!(matches!(answer(&mut empty, &bare), Ok(Reply::Missing(_))));
}

#[test]
fn a_mark_is_written_once() {
    let (mut run, open) = Run::until(false, |r| matches!(r, Request::Prove { .. }));
    assert!(!open.is_empty());
    let first = run.parties[1].disk().mark();
    let mut parties = std::mem::take(&mut run.parties);
    let commit = run.commit_on_another_list(&mut parties);
    assert!(matches!(answer(&mut parties[1], &commit), Ok(Reply::Commit { sig: None, .. })));
    assert!(first.is_some() && parties[1].disk().mark() == first);
}

#[test]
fn the_draw_number_outlasts_a_restart() {
    let (purpose, parties) = keygen_parties(SEEDS);
    for draw in [0, 2] {
        let lost = if draw == 0 {
            Party::after_loss(1, &purpose, &secret(1), &parties[1].disk().encode()).unwrap()
        } else {
            Party::redraw(1, &purpose, &secret(1), draw, &[5; 32]).unwrap()
        };
        let mut back = Party::restore(1, &purpose, &secret(1), &lost.disk().encode()).unwrap();
        match answer(&mut back, &Request::Start).unwrap() {
            Reply::Hello(h) => assert_eq!(h.draw, draw),
            other => panic!("a hello, not {other:?}"),
        }
    }
}

#[test]
fn a_finished_party_forwards_its_own_list_alone() {
    let mut run = Run::whole(false);
    let hello = run.hello(2);
    let other = match run.another_list(1) {
        Request::List { list, .. } => list,
        _ => unreachable!(),
    };
    let shown = run.ask(1, &Request::Forward { list: other, hello: hello.clone() });
    assert!(matches!(shown, Ok(Reply::Marks { commits: Some(_), .. })));
    let own = run.list();
    assert!(matches!(run.ask(1, &Request::Forward { list: own, hello }), Ok(Reply::Forward(_))));
}

#[test]
fn parts_outlast_a_list_shown_again_without_items() {
    // Party 2 is shown its list again with no item, after its mark: its MACs on the proof still go to all peers.
    let (mut run, open) = Run::until(false, |r| matches!(r, Request::Prove { .. }));
    let bare =
        Request::List { list: run.list(), deals: Vec::new(), forwards: Vec::new(), windows: Vec::new() };
    assert!(matches!(run.ask(2, &bare), Ok(Reply::Accept { .. })));
    let prove = open.into_iter().find(|x| x.0 == 2).unwrap().1;
    match run.ask(2, &prove).unwrap() {
        Reply::Proof { tags, .. } => assert!(tags[0] != ZERO && tags[1] != ZERO && tags[3] != ZERO),
        other => panic!("a proof, not {other:?}"),
    }
}

// A pairing keeps the newest part, writes it and names the new key.

/// The request to pair with party 3 under a new purpose seed at draw 1, for party j.
fn new_part(run: &Run, j: usize) -> Request {
    let pi = run.purpose.digest();
    let other = seeds::purpose_seed(&secret(3), &pi, 1, &[5; 32]);
    let d = Dealing::make(3, 1, &other, &secret(3), &ids(), &pi, &[run.hello(j)]).unwrap();
    Request::PairWith { header: Box::new(d.header.clone()), item: Box::new(d.items[0].clone()) }
}

/// The request to pair with party 3 under its first item, for party j.
fn old_part(run: &Run, j: usize) -> Request {
    let (header, item) = run.items(j).into_iter().find(|x| x.0.from == 3).unwrap();
    Request::PairWith { header: Box::new(header), item: Box::new(item) }
}

#[test]
fn a_pairing_writes_and_names_the_new_part_and_a_replay_undoes_nothing() {
    let (mut run, before) = after_delivery();
    let stored = |run: &Run| Keys::decode(&run.parties[2].stored().unwrap()).unwrap();
    let (new, old) = (new_part(&run, 2), old_part(&run, 2));
    run.ask(2, &old).unwrap();
    assert!(stored(&run).pair[3] == before.pair[3] && stored(&run).names[3] == before.names[3]);
    run.ask(2, &new).unwrap();
    let after = stored(&run);
    assert!(after.pair[3] != before.pair[3] && after.names[3] != before.names[3]);
    assert_eq!(run.parties[2].disk().parts[3].map(|p| p.draw), Some(1));
    run.ask(2, &old).unwrap();
    assert!(stored(&run).pair[3] == after.pair[3]);
}

#[test]
fn a_pairing_after_a_restart_keeps_the_other_parts_on_disk() {
    let run = Run::whole(false);
    let mut back = run.restore(1, run.parties[1].disk());
    answer(&mut back, &new_part(&run, 1)).unwrap();
    let parts = back.disk().parts;
    assert!(parts[0].is_some() && parts[2].is_some() && parts[3].is_some());
}

// One view at a time.

/// After the run, party 0 is shown the commit again, on another o1 or the same, and then a request that it answered.
fn again_after_commit(moved: bool, kind: fn(&Request) -> bool) -> Result<Reply, Abort> {
    let mut run = Run::whole(false);
    let mut commit = run.last(0, |r| matches!(r, Request::Commit { .. })).0;
    if let (true, Request::Commit { opened, .. }) = (moved, &mut commit) {
        opened[0] = (opened[0] + 1) % 8_380_417;
    }
    run.ask(0, &commit).unwrap();
    let r = run.last(0, kind).0;
    run.ask(0, &r)
}

#[test]
fn another_o1_drops_the_ends_the_cubes_and_t() {
    let kinds: [fn(&Request) -> bool; 4] = [
        |r| matches!(r, Request::Ends { .. }),
        |r| matches!(r, Request::Cubes { .. }),
        |r| matches!(r, Request::Key { .. }),
        |r| matches!(r, Request::Final { .. }),
    ];
    for (k, kind) in kinds.into_iter().enumerate() {
        assert_eq!(again_after_commit(true, kind), Err(Abort::Order), "request {k}");
        assert!(again_after_commit(false, kind).is_ok(), "the twin of request {k}");
    }
}

// Pads, replies and requests read what the design prints.

#[test]
fn the_pad_of_an_item_reads_sender_receiver_key_and_table() {
    let (run, _) = Run::until(false, |r| matches!(r, Request::List { .. }));
    let pi = run.purpose.digest();
    let (header, item) = run.items(2).into_iter().find(|x| x.0.from == 0).unwrap();
    let shared = ext::decapsulate(&seeds::kem_seed(&run.parties[2].disk().sigma, 0, 0), &item.ct).unwrap();
    let table = seeds::table_digest(&pi, 0, &header.table);
    let part = seeds::part(&run.parties[0].disk().sigma, 2);
    for to in [2, 3] {
        let input = Code::new().fixed(&pi).number(0).number(to).fixed(&item.key_hash).fixed(&table);
        let mut pad = vec![0u8; item.masked.len()];
        prf(&shared, b"deal", &input.bytes).squeeze(&mut pad);
        let opened: Vec<u8> = (64..96).map(|i| item.masked[i] ^ pad[i]).collect();
        assert_eq!(opened == part, to == 2);
    }
}

#[test]
fn a_reply_to_another_request_is_dropped() {
    // Party 0's hello, named for another request, is not taken, and party 0 is asked again.
    for other in [true, false] {
        let (purpose, mut parties) = keygen_parties(SEEDS);
        let pi = purpose.digest();
        let mut c = first_coordinator(&purpose);
        for (p, m) in c.requests() {
            let (_, reply) = Reply::decode_named(&parties[p].answer(&m).unwrap()).unwrap();
            let named = if other && p < 2 { common::restamped(&m, &Request::Marks) } else { m };
            c.take(p, Ok(reply.named(&wire::answers(&pi, p, &named))));
        }
        let again = c.requests().iter().any(|(p, m)| *p == 0 && Request::decode(m) == Ok(Request::Start));
        assert_eq!(again, other);
    }
}

#[test]
fn a_list_request_holds_two_items_of_each_peer_and_no_more() {
    let (run, open) = Run::until(false, |r| matches!(r, Request::List { .. }));
    let list = match &open[0].1 {
        Request::List { list, .. } => list.clone(),
        other => panic!("a list, not {other:?}"),
    };
    let item = run.items(2)[0].clone();
    for n in [6, 7] {
        let deals = vec![item.clone(); n];
        let r = Request::List { list: list.clone(), deals, forwards: Vec::new(), windows: Vec::new() };
        assert_eq!(Request::decode(&r.encode()).is_ok(), n <= DEALS_CAP);
    }
}

#[test]
fn an_unlisted_item_of_another_length_gives_no_part() {
    let (run, open) = Run::until(false, |r| matches!(r, Request::List { .. }));
    let pi = run.purpose.digest();
    let list = match &open[0].1 {
        Request::List { list, .. } => list.clone(),
        other => panic!("a list, not {other:?}"),
    };
    let dealer = (0..4).find(|&i| i != 2 && seeds::listed_at(&list, i).is_none()).unwrap();
    let sigma = run.parties[2].disk().sigma;
    let own = seeds::Own { me: 2, draw: 0, sigma: &sigma, purpose: &pi, ids: &run.purpose.identities };
    for short in [false, true] {
        let from = run.parties[dealer].disk().sigma;
        let mut d = Dealing::make(dealer, 0, &from, &secret(dealer), &ids(), &pi, &[run.hello(2)]).unwrap();
        if short {
            d.items[0].masked.truncate(40);
            d.resign(&secret(dealer), &ids(), &pi).unwrap();
        }
        let g = seeds::gather(&own, &list, &[(d.header.clone(), d.items[0].clone())], &[], &[]);
        assert!(g.complaint.is_none());
        assert_eq!(g.held.parts[dealer].is_none(), short);
    }
}

// A request that is refused leaves the party as it was.

/// A window of three parties on the first values of a segment.
fn window(segment: usize) -> Window {
    let mut w = engine::windows_for(&[0, 1, 2], &[VALUES])[0];
    w.segment = segment;
    w
}

#[test]
fn a_list_with_windows_that_do_not_fit_leaves_the_run() {
    for segment in [1, 0] {
        let (mut run, open) = Run::until(false, |r| matches!(r, Request::Prove { .. }));
        let mut other = run.another_list(1);
        if let Request::List { windows, .. } = &mut other {
            *windows = vec![window(segment)];
        }
        assert_eq!(run.ask(1, &other).is_ok(), segment == 0);
        let prove = open.into_iter().find(|x| x.0 == 1).unwrap().1;
        assert_eq!(run.ask(1, &prove).is_ok(), segment == 1);
    }
}

#[test]
fn a_commit_with_windows_that_do_not_fit_writes_no_mark() {
    for segment in [0, 1] {
        let (mut run, open) = Run::until(false, |r| matches!(r, Request::Commit { .. }));
        let mut commit = open.into_iter().find(|x| x.0 == 1).unwrap().1;
        if let Request::Commit { windows, .. } = &mut commit {
            *windows = vec![window(segment)];
        }
        assert_eq!(run.ask(1, &commit).is_ok(), segment == 1);
        assert_eq!(run.parties[1].disk().marked.is_some(), segment == 1);
    }
}

/// Party 1 runs another list up to its proof, and is then repaired onto the list of the key, or not. Its answers to
/// the requests of a proof and of its signature on the other list.
fn steps_on_another_list(repaired: bool) -> (bool, bool) {
    let mut run = Run::whole(false);
    let d = run.delivery(0);
    run.finish(0, d);
    let (_, mut fresh) = keygen_parties(SEEDS);
    let commit = run.commit_on_another_list(&mut fresh);
    let prove = Request::Prove { opened: vec![0; VALUES], windows: run.view().1 };
    answer(&mut fresh[1], &commit).unwrap();
    answer(&mut fresh[1], &prove).unwrap();
    if repaired {
        assert!(matches!(answer(&mut fresh[1], &run.repair_of_one(3)), Ok(Reply::Final { .. })));
    }
    (answer(&mut fresh[1], &prove).is_ok(), answer(&mut fresh[1], &Request::SignProof).is_ok())
}

#[test]
fn a_repaired_party_takes_no_step_on_another_list() {
    assert_eq!(steps_on_another_list(true), (false, false));
}

#[test]
fn twin_a_party_that_is_not_bound_takes_them() {
    assert_eq!(steps_on_another_list(false), (true, true));
}

#[test]
fn final_signatures_are_stored_once_each_and_only_if_they_verify() {
    for spoiled in [true, false] {
        let mut run = Run::whole(false);
        let mut d = run.delivery(2);
        let count = d.finals.len();
        d.finals[0].1[40] ^= spoiled as u8;
        run.finish(2, d.clone());
        run.finish(2, d);
        assert_eq!(run.parties[2].disk().last.as_ref().unwrap().finals.len(), count - spoiled as usize);
    }
}

#[test]
fn a_repair_needs_the_commits_of_its_list() {
    let mut run = Run::whole(false);
    let d = run.delivery(0);
    run.finish(0, d);
    for count in [2, 3] {
        let (_, mut fresh) = keygen_parties(SEEDS);
        assert_eq!(answer(&mut fresh[1], &run.repair_of_one(count)).is_ok(), count == 3);
        assert_eq!(fresh[1].disk().committed.is_some(), count == 3);
        // A refused request keeps no part.
        assert_eq!(fresh[1].disk().parts[0].is_some(), count == 3);
    }
}

/// The step that a request of the coordinator asks for.
fn bare(m: &[u8]) -> Request {
    last_step(m).unwrap()
}

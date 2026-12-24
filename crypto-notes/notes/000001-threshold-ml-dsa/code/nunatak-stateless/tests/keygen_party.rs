//! Safety at a party of key generation (proofs/stateless-keygen.md, section 2 and Theorem 1, steps 1 to 5), with
//! party 3 corrupt and a named coordinator that lies. Each test states a rule of the design, beside a twin: the ban
//! after a loss of writes or a new draw outlasts a restart; a party with a final state or with written commits takes
//! no step on another list; parts, final signatures and sets of key tags are on disk before a reply rests on them;
//! each valid hello of an honest peer is served; and a purpose names four distinct identity keys.
mod common;

use common::Ends;
use common::{certificate, named};
use nunatak_stateless::engine::{Window, interpolate, open_window};
use nunatak_stateless::keygen::key::VALUES;
use nunatak_stateless::keygen::seeds::{self, Certificate, Dealing, Header, Hello, Item, Listed, Purpose};
use nunatak_stateless::keygen::wire::{Delivery, Given, Reply, Request, Signatures, Tags};
use nunatak_stateless::keygen::{Disk, Party, ending};
use nunatak_stateless::keys::Keys;
use nunatak_stateless::oracle::RULES;
use nunatak_stateless::{Abort, ext};

/// A purpose among four identity keys, with the secrets, the purpose seeds, the hellos and the dealings of draw 0.
struct Setup {
    purpose: Purpose,
    secrets: Vec<Vec<u8>>,
    sigmas: Vec<[u8; 64]>,
    hellos: Vec<Hello>,
    dealings: Vec<Dealing>,
}

impl Setup {
    /// Four parties; with twice, places 2 and 3 name one identity key.
    fn with(twice: bool) -> Setup {
        let mut identities = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
        let mut secrets = Vec::new();
        for i in 0..4 {
            let n = if twice && i == 2 { 3 } else { i };
            let (pk, sk) = ext::identity(&[n as u8 + 51; 32]);
            identities[i] = pk;
            secrets.push(sk.to_vec());
        }
        let purpose = Purpose { task: b"safety at a party".to_vec(), identities, rules: RULES };
        let pi = purpose.digest();
        let sigmas: Vec<[u8; 64]> =
            (0..4).map(|i| seeds::purpose_seed(&secrets[i], &pi, 0, &[i as u8 + 61; 32])).collect();
        let hellos: Vec<Hello> = (0..4)
            .map(|i| Hello::make(i, 0, &sigmas[i], &secrets[i], &purpose.identities, &pi).unwrap())
            .collect();
        let dealings = (0..4)
            .map(|i| Dealing::make(i, 0, &sigmas[i], &secrets[i], &purpose.identities, &pi, &hellos).unwrap())
            .collect();
        Setup { purpose, secrets, sigmas, hellos, dealings }
    }

    fn new() -> Setup {
        Setup::with(false)
    }

    /// Party i with its purpose seed alone on disk: a party at the start, or a copy of its disk from before its mark.
    fn fresh(&self, i: usize) -> Party {
        named(Party::new(i, &self.purpose, &self.secrets[i], &[i as u8 + 61; 32]).unwrap())
    }

    fn parties(&self) -> Vec<Party> {
        (0..4).map(|i| self.fresh(i)).collect()
    }

    /// Party i after a restart from its own disk.
    fn restart(&self, i: usize, p: &Party) -> Party {
        Party::restore(i, &self.purpose, &self.secrets[i], &p.disk().encode()).unwrap()
    }

    /// Party i after the loss of all its writes but the purpose seed, restarted once more if restart. The callers
    /// name the coordinators again, so that the ban alone holds it back.
    fn lost(&self, i: usize, restart: bool) -> Party {
        let head = self.fresh(i).disk().encode();
        let p = named(Party::after_loss(i, &self.purpose, &self.secrets[i], &head).unwrap());
        if restart { self.restart(i, &p) } else { p }
    }

    /// The list of two dealers.
    fn list(&self, a: usize, b: usize) -> Listed {
        vec![self.dealings[a].header.clone(), self.dealings[b].header.clone()]
    }

    /// Party j's items from all dealings of draw 0.
    fn items(&self, j: usize) -> Vec<(Header, Item)> {
        items_for(&self.dealings, j)
    }

    /// A new purpose seed of party i for a draw number.
    fn drawn(&self, i: usize, draw: u8) -> [u8; 64] {
        seeds::purpose_seed(&self.secrets[i], &self.purpose.digest(), draw, &[100 + draw; 32])
    }

    /// Party i with that seed, for a draw number above the first.
    fn redrawn(&self, i: usize, draw: u8) -> Party {
        named(Party::redraw(i, &self.purpose, &self.secrets[i], draw, &[100 + draw; 32]).unwrap())
    }

    /// The certificate of a list on the accepts of three parties, from the named coordinator that lies.
    fn certify(&self, list: &Listed, who: [usize; 3], accepted: &[Accepted]) -> Option<Box<Certificate>> {
        let pi = self.purpose.digest();
        let accepts = (0..3).map(|k| (who[k], accepted[k].0.clone())).collect();
        Some(certificate(&pi, &seeds::list_digest(&pi, list), accepts, 0))
    }
}

fn items_for(dealings: &[Dealing], j: usize) -> Vec<(Header, Item)> {
    let mut out = Vec::new();
    for d in dealings {
        if let Some(k) = d.item_for(j) {
            out.push((d.header.clone(), d.items[k].clone()));
        }
    }
    out
}

fn ask(p: &mut Party, r: &Request) -> Result<Reply, Abort> {
    p.answer(&r.encode()).map(|b| Reply::decode_named(&b).expect("a reply").1)
}

/// One window of all products of a round, taken by three parties.
fn window(segment: usize, who: [usize; 3]) -> Window {
    Window { segment, lo: 0, hi: VALUES, parties: who }
}

/// The step at which a party refused, and the party.
type Refused = (&'static str, usize);
/// An accept with the points of the squares.
type Accepted = (Vec<u8>, Vec<u32>);

/// A party's accept of a list, with its points for the window of three parties.
fn accept(
    p: &mut Party,
    j: usize,
    list: &Listed,
    deals: Vec<(Header, Item)>,
    who: [usize; 3],
) -> Result<Accepted, Refused> {
    let r = Request::List { list: list.clone(), deals, forwards: Vec::new(), windows: vec![window(0, who)] };
    match ask(p, &r) {
        Ok(Reply::Accept { sig, mut points }) => Ok((sig, points.remove(0))),
        _ => Err(("list", j)),
    }
}

/// The accepts of three parties.
fn accepts(
    s: &Setup,
    parties: &mut [Party],
    list: &Listed,
    who: [usize; 3],
) -> Result<Vec<Accepted>, Refused> {
    let mut out = Vec::new();
    for j in who {
        out.push(accept(&mut parties[j], j, list, s.items(j), who)?);
    }
    Ok(out)
}

/// The MACs for party j, at each sender's place.
fn tags_for(sent: &[(Vec<u32>, Tags)], who: [usize; 3], j: usize) -> Tags {
    let mut t = [[0u8; 32]; 4];
    for k in 0..3 {
        t[who[k]] = sent[k].1[j];
    }
    t
}

/// The replies o1 and o2, and each party's vector of the cubes with its MACs.
struct Cubes {
    replies: Vec<Vec<u32>>,
    vectors: Vec<(Vec<u32>, Tags)>,
    commits: Signatures,
}

/// Steps 8 and 9 among three parties that accepted, with true replies: the commits, the check and the cubes.
fn to_cubes(
    s: &Setup,
    parties: &mut [Party],
    list: &Listed,
    who: [usize; 3],
    accepted: &[Accepted],
) -> Result<Cubes, Refused> {
    let certificate = s.certify(list, who, accepted);
    let o1 = open_window(&window(0, who), &[&accepted[0].1, &accepted[1].1, &accepted[2].1]);
    let (mut commits, mut points): (Signatures, Vec<Vec<u32>>) = (Vec::new(), Vec::new());
    for j in who {
        let r = Request::Commit {
            certificate: certificate.clone(),
            opened: o1.clone(),
            windows: vec![window(1, who)],
        };
        match ask(&mut parties[j], &r) {
            Ok(Reply::Commit { sig, points: mut p }) => {
                commits.extend(sig.map(|s| (j, s)));
                points.push(p.remove(0));
            }
            _ => return Err(("commit", j)),
        }
    }
    let o2 = open_window(&window(1, who), &[&points[0], &points[1], &points[2]]);
    let mut proofs = Vec::new();
    for j in who {
        let r = Request::Prove { opened: o2.clone(), windows: vec![window(0, who), window(1, who)] };
        match ask(&mut parties[j], &r) {
            Ok(Reply::Proof { proof, tags }) => proofs.push((proof, tags)),
            _ => return Err(("prove", j)),
        }
    }
    let mut ends = Vec::new();
    for j in who {
        let shown = (0..3).map(|k| (who[k], proofs[k].0.clone(), proofs[k].1[j], None)).collect();
        match ask(&mut parties[j], &Request::Ends { proofs: shown }) {
            Ok(Reply::Ends { ends: e, tags }) => ends.push((e, tags)),
            _ => return Err(("ends", j)),
        }
    }
    let mut vectors = Vec::new();
    for j in who {
        let shown = (0..3).map(|k| (who[k], ends[k].0.clone(), ends[k].1[j])).collect();
        match ask(&mut parties[j], &Request::Cubes { commits: commits.clone(), ends: shown }) {
            Ok(Reply::Vector { values, tags }) => vectors.push((values, tags)),
            _ => return Err(("cubes", j)),
        }
    }
    Ok(Cubes { replies: vec![o1, o2], vectors, commits })
}

/// The four public replies, the final signatures that came and the key tags given.
struct Ended {
    replies: Vec<Vec<u32>>,
    finals: Signatures,
    given: Vec<Given>,
    commits: Signatures,
}

/// Step 10 among the three parties: t opens, and each party is asked for its final signature.
fn to_finals(parties: &mut [Party], who: [usize; 3], c: Cubes) -> Result<Ended, Refused> {
    let commits = c.commits.clone();
    let mut replies = c.replies;
    replies.push(interpolate(&who[..2], &[&c.vectors[0].0, &c.vectors[1].0], 0));
    let mut t = Vec::new();
    for k in 0..3 {
        let (j, b) = (who[k], (k + 1) % 3);
        let r = Request::Key { vector: (who[b], c.vectors[b].0.clone()), tags: tags_for(&c.vectors, who, j) };
        match ask(&mut parties[j], &r) {
            Ok(Reply::Vector { values, tags }) => t.push((values, tags)),
            _ => return Err(("key", j)),
        }
    }
    replies.push(interpolate(&who[..2], &[&t[0].0, &t[1].0], 0));
    let (mut finals, mut given) = (Vec::new(), Vec::new());
    for k in 0..3 {
        let (j, b) = (who[k], (k + 1) % 3);
        let r = Request::Final { vector: (who[b], t[b].0.clone()), tags: tags_for(&t, who, j) };
        if let Ok(Reply::Final { sig, given: g }) = ask(&mut parties[j], &r) {
            finals.push((j, sig));
            given.extend(g);
        }
    }
    Ok(Ended { replies, finals, given, commits })
}

/// A whole run on a list among three parties.
fn run(s: &Setup, parties: &mut [Party], list: &Listed, who: [usize; 3]) -> Result<Ended, Refused> {
    let accepted = accepts(s, parties, list, who)?;
    let cubes = to_cubes(s, parties, list, who, &accepted)?;
    to_finals(parties, who, cubes)
}

/// The request that repairs a party onto a finished run.
fn repair(list: &Listed, deals: Vec<(Header, Item)>, e: &Ended) -> Request {
    Request::Repair {
        list: list.clone(),
        deals,
        forwards: Vec::new(),
        replies: e.replies.clone(),
        finals: e.finals.clone(),
        commits: e.commits.clone(),
    }
}

/// The stored keys that a last delivery of these final signatures and key tags gives party j.
fn deliver(p: &mut Party, j: usize, finals: &Signatures, given: &[Given]) -> Result<Keys, Abort> {
    let given = given.iter().filter(|g| g.to == j).cloned().collect();
    let d = Delivery { finals: finals.clone(), given, last: true };
    Keys::decode(&p.end(&d.encode())?)
}

/// The request that hands a finished party the part in one item.
fn pairing(shown: (Header, Item)) -> Request {
    Request::PairWith { header: Box::new(shown.0), item: Box::new(shown.1) }
}

// The ban after a loss of writes (section 2, Repair).

/// Whether party 0, after the loss of its writes under a draw number, accepts a list for which it is shown all its
/// items. At draw 0 it holds its first purpose seed, and above it a new one, to whose hello the dealers deal again.
fn accepts_after_a_loss(draw: u8, restart: bool) -> bool {
    let s = Setup::new();
    let pi = s.purpose.digest();
    let sigma = if draw == 0 { s.sigmas[0] } else { s.drawn(0, draw) };
    let mut p = if draw == 0 { s.lost(0, false) } else { s.redrawn(0, draw) };
    if restart {
        p = s.restart(0, &p);
    }
    let hello = [Hello::make(0, draw, &sigma, &s.secrets[0], &s.purpose.identities, &pi).unwrap()];
    let again: Vec<Dealing> = (1..4)
        .map(|i| {
            Dealing::make(i, 0, &s.sigmas[i], &s.secrets[i], &s.purpose.identities, &pi, &hello).unwrap()
        })
        .collect();
    accept(&mut p, 0, &s.list(2, 3), items_for(&again, 0), [0, 2, 3]).is_ok()
}

#[test]
fn a_party_that_lost_its_writes_signs_no_accept_after_a_restart() {
    assert!(!accepts_after_a_loss(0, true), "the note of the loss is not on disk");
}

#[test]
fn a_party_of_a_later_draw_signs_no_accept_after_a_restart() {
    assert!(!accepts_after_a_loss(1, true), "the draw number on disk bans nothing");
}

#[test]
fn with_no_restart_the_ban_holds() {
    assert!(!accepts_after_a_loss(0, false) && !accepts_after_a_loss(1, false));
}

#[test]
fn twin_a_party_that_lost_nothing_accepts_the_same_list() {
    let s = Setup::new();
    for mut p in [s.fresh(0), s.restart(0, &s.fresh(0))] {
        assert!(accept(&mut p, 0, &s.list(2, 3), s.items(0), [0, 2, 3]).is_ok());
    }
}

/// A banned party that holds all its bytes refuses the list and keeps no part of it; one that lacks bytes says so, and
/// keeps the parts that came.
#[test]
fn a_refused_list_leaves_the_disk_as_it_was() {
    let s = Setup::new();
    let mut p = s.lost(0, false);
    let before = p.disk().encode();
    let list = |deals| Request::List { list: s.list(2, 3), deals, forwards: Vec::new(), windows: Vec::new() };
    assert_eq!(ask(&mut p, &list(s.items(0))), Err(Abort::Order));
    assert!(p.disk().encode() == before);
    assert!(matches!(ask(&mut p, &list(items_for(&s.dealings[..3], 0))), Ok(Reply::Missing(_))));
    assert!(p.disk().parts[1].is_some() && p.disk().parts[2].is_some() && p.disk().parts[3].is_none());
}

/// Parties 0 and 1 finish a key with the cheater, party 2 is late. Party 0 loses its writes, notes the loss if note,
/// and restarts if restart. The cheater then runs another list with parties 0 and 2: the signers of final signatures
/// on a second key.
fn second_key_after_a_loss(note: bool, restart: bool) -> Result<Vec<usize>, Refused> {
    let s = Setup::new();
    let mut parties = s.parties();
    let first = run(&s, &mut parties, &s.list(0, 1), [0, 1, 3]).expect("the first run ends");
    assert_eq!(first.finals.len(), 3);
    parties[0] = if note { s.lost(0, restart) } else { s.fresh(0) };
    parties[3] = s.fresh(3);
    let second = run(&s, &mut parties, &s.list(2, 3), [0, 2, 3])?;
    assert_ne!(second.replies[3], first.replies[3]);
    Ok(second.finals.iter().map(|f| f.0).collect())
}

#[test]
fn a_lost_disk_and_a_restart_open_no_second_key() {
    assert_eq!(second_key_after_a_loss(true, true), Err(("list", 0)), "two keys for one purpose");
}

#[test]
fn a_lost_disk_alone_opens_no_second_key() {
    assert_eq!(second_key_after_a_loss(true, false), Err(("list", 0)));
}

/// A wiped disk with no note can commit twice, which the design lists among its limits (section 7).
#[test]
fn twin_a_loss_with_no_note_opens_a_second_key() {
    assert_eq!(second_key_after_a_loss(false, false), Ok(vec![0, 2, 3]));
}

// A final state and written commits bind a party to one list (steps 9 and 10).

/// Parties 0, 2 and 3 accept a second list first. Parties 0, 1 and 3 then finish the first list, and party 2 is
/// repaired onto it, so that each honest party holds its final state. Gives the accepts of the second list too.
fn all_finished(s: &Setup) -> (Vec<Party>, Vec<Accepted>, Ended) {
    let mut parties = s.parties();
    let early = accepts(s, &mut parties, &s.list(2, 3), [0, 2, 3]).expect("accepts of the second list");
    let mut first = run(s, &mut parties, &s.list(0, 1), [0, 1, 3]).expect("the first run ends");
    match ask(&mut parties[2], &repair(&s.list(0, 1), s.items(2), &first)) {
        Ok(Reply::Final { sig, given }) => {
            first.finals.push((2, sig));
            first.given.extend(given);
        }
        other => panic!("a repair, not {other:?}"),
    }
    for j in 0..3 {
        assert!(parties[j].disk().last.is_some());
        deliver(&mut parties[j], j, &first.finals, &first.given).expect("stored keys");
    }
    (parties, early, first)
}

/// What finished party j answers to a commit request on the second list, which leaves its disk as it was.
fn commit_on_the_second_list(j: usize) -> Result<Reply, Abort> {
    let s = Setup::new();
    let (mut parties, early, _) = all_finished(&s);
    let who = [0, 2, 3];
    let r = Request::Commit {
        certificate: s.certify(&s.list(2, 3), who, &early),
        opened: open_window(&window(0, who), &[&early[0].1, &early[1].1, &early[2].1]),
        windows: vec![window(1, who)],
    };
    let before = parties[j].disk().encode();
    let reply = ask(&mut parties[j], &r);
    assert!(parties[j].disk().encode() == before, "a mark on another list than that of its commits");
    reply
}

#[test]
fn a_repaired_party_commits_to_no_other_list() {
    assert_eq!(commit_on_the_second_list(2), Err(Abort::Order));
}

#[test]
fn twin_a_party_that_finished_the_run_commits_to_no_other_list() {
    assert_eq!(commit_on_the_second_list(0), Err(Abort::Order));
}

/// After all honest parties have finished, party 0 is replaced by a copy of its disk from before its mark, and party 2
/// restarts if restart. Whether party 2 opens its points of the second list's cubes, and whether it still takes
/// step 7 on the list of its key.
fn cubes_of_the_second_list(restart: bool) -> (bool, bool) {
    let s = Setup::new();
    let (mut parties, mut early, _) = all_finished(&s);
    if restart {
        parties[2] = s.restart(2, &parties[2]);
    }
    let who = [0, 2, 3];
    for k in [0, 2] {
        parties[who[k]] = s.fresh(who[k]);
        early[k] = accept(&mut parties[who[k]], who[k], &s.list(2, 3), s.items(who[k]), who).unwrap();
    }
    let opened = to_cubes(&s, &mut parties, &s.list(2, 3), who, &early).is_ok();
    let serves = accept(&mut parties[2], 2, &s.list(0, 1), s.items(2), [1, 2, 3]).is_ok();
    (opened, serves)
}

#[test]
fn a_repaired_party_opens_no_cubes_of_another_list() {
    assert_eq!(cubes_of_the_second_list(false), (false, true));
}

#[test]
fn twin_after_a_restart_a_repaired_party_opens_no_cubes_of_another_list() {
    assert_eq!(cubes_of_the_second_list(true), (false, true));
}

/// No disk is copied, and two honest parties hold their final state at each time. After all honest parties have
/// finished, party 0 loses its writes, then restarts if zero; party 2 restarts if two. The cheater runs the second
/// list and delivers. Whether party 0 ends on a second key, and whether its true repair then holds.
fn after_all_finished(zero: bool, two: bool) -> (bool, bool) {
    let s = Setup::new();
    let (mut parties, mut early, first) = all_finished(&s);
    let pk = Keys::decode(&parties[1].stored().unwrap()).unwrap().pk.clone();
    parties[0] = s.lost(0, zero);
    if two {
        parties[2] = s.restart(2, &parties[2]);
    }
    parties[3] = s.fresh(3);
    let who = [0, 2, 3];
    early[2] = accept(&mut parties[3], 3, &s.list(2, 3), s.items(3), who).unwrap();
    let mut moved = false;
    if let Ok(a) = accept(&mut parties[0], 0, &s.list(2, 3), s.items(0), who) {
        early[0] = a;
        let cubes = to_cubes(&s, &mut parties, &s.list(2, 3), who, &early);
        if let Ok(second) = cubes.and_then(|c| to_finals(&mut parties, who, c))
            && let Ok(keys) = deliver(&mut parties[0], 0, &second.finals, &second.given)
        {
            moved = keys.pk != pk;
        }
    }
    let mut finals =
        Ended { replies: first.replies, finals: first.finals, given: Vec::new(), commits: first.commits };
    finals.finals.retain(|f| f.0 == 1 || f.0 == 2);
    let repaired =
        matches!(ask(&mut parties[0], &repair(&s.list(0, 1), s.items(0), &finals)), Ok(Reply::Final { .. }));
    (moved, repaired)
}

#[test]
fn after_all_finished_a_lost_disk_comes_back_to_the_one_key() {
    assert_eq!(
        after_all_finished(true, false),
        (false, true),
        "party 0 holds a second key and refuses its repair"
    );
}

#[test]
fn twins_with_either_rule_in_force_the_lost_disk_comes_back_to_the_one_key() {
    assert_eq!(after_all_finished(false, false), (false, true));
    assert_eq!(after_all_finished(true, true), (false, true));
}

/// Party 1 commits to the first list, and opens its cubes if opened. A copy of party 0's disk from before its mark
/// finishes the second list with parties 2 and 3. What party 1 answers to a repair onto the second list.
fn repaired_onto_the_second_list(opened: bool) -> Result<Reply, Abort> {
    let s = Setup::new();
    let mut parties = s.parties();
    let who = [0, 1, 3];
    let accepted = accepts(&s, &mut parties, &s.list(0, 1), who).unwrap();
    if opened {
        assert!(to_cubes(&s, &mut parties, &s.list(0, 1), who, &accepted).is_ok());
    } else {
        let r = Request::Commit {
            certificate: s.certify(&s.list(0, 1), who, &accepted),
            opened: vec![0; VALUES],
            windows: Vec::new(),
        };
        assert!(ask(&mut parties[1], &r).is_ok());
    }
    assert!(parties[1].disk().mark().is_some() && parties[1].disk().bound().is_some() == opened);
    parties[0] = s.fresh(0);
    parties[3] = s.fresh(3);
    let second = run(&s, &mut parties, &s.list(2, 3), [0, 2, 3]).expect("the copy's run ends");
    ask(&mut parties[1], &repair(&s.list(2, 3), s.items(1), &second))
}

#[test]
fn a_party_bound_by_its_commits_takes_no_repair_onto_another_list() {
    match repaired_onto_the_second_list(true) {
        Ok(Reply::Marks { commits: Some((list, _)), last: None, .. }) => assert_eq!(list[0].from, 0),
        other => panic!("its commits, not {other:?}"),
    }
}

#[test]
fn twin_a_party_with_a_mark_alone_takes_a_repair_onto_another_list() {
    assert!(matches!(repaired_onto_the_second_list(false), Ok(Reply::Final { .. })));
}

/// Whether a party's disk shows the commits of its key's list to a coordinator that takes over.
fn shows_commits(j: usize) -> bool {
    let s = Setup::new();
    let (mut parties, _, _) = all_finished(&s);
    matches!(ask(&mut parties[j], &Request::Marks), Ok(Reply::Marks { commits: Some(_), .. }))
}

#[test]
fn a_repaired_party_holds_the_commits_of_its_list() {
    assert!(shows_commits(2), "the final state of a repair holds no commits");
}

#[test]
fn twin_a_party_that_finished_the_run_holds_the_commits_of_its_list() {
    assert!(shows_commits(1));
}

// Each write is on disk before the reply that rests on it leaves (section 2, Writes and restarts).

/// Party 0 draws anew after the run, and finished party 1 is shown its new item, in a request of pairing or else of
/// repair. The key tags that party 1 gives to party 0, before and after a restart.
fn tags_around_a_restart(in_a_pairing: bool) -> (Reply, Reply) {
    let s = Setup::new();
    let mut parties = s.parties();
    let first = run(&s, &mut parties, &s.list(0, 1), [0, 1, 2]).expect("the run ends");
    let tags = Request::Tags { to: 0, about: 2 };
    let old = ask(&mut parties[1], &tags).unwrap();
    let pi = s.purpose.digest();
    let again =
        Dealing::make(0, 1, &s.drawn(0, 1), &s.secrets[0], &s.purpose.identities, &pi, &s.hellos).unwrap();
    let mut shown = items_for(&[again], 1);
    let r = if in_a_pairing { pairing(shown.remove(0)) } else { repair(&s.list(0, 1), shown, &first) };
    assert!(matches!(ask(&mut parties[1], &r), Ok(Reply::Final { .. })));
    let before = ask(&mut parties[1], &tags).unwrap();
    assert!(before != old, "the new part is in use");
    let after = ask(&mut s.restart(1, &parties[1]), &tags).unwrap();
    (before, after)
}

#[test]
fn a_part_taken_in_a_repeated_repair_outlasts_a_restart() {
    let (before, after) = tags_around_a_restart(false);
    assert!(before == after, "the reply rested on a part that was not written");
}

#[test]
fn twin_a_part_taken_in_a_pairing_outlasts_a_restart() {
    let (before, after) = tags_around_a_restart(true);
    assert!(before == after);
}

/// Party 1 stores the cheater's true set of key tags about party 2, restarts if restart, and is then delivered a
/// false set of the cheater. Whether its stored set stays.
#[cfg(feature = "cheat")]
fn stored_set_stays(restart: bool) -> bool {
    let s = Setup::new();
    let mut parties = s.parties();
    let first = run(&s, &mut parties, &s.list(0, 1), [0, 1, 3]).expect("the run ends");
    let mut sets = Vec::new();
    for lie in [false, true] {
        if lie {
            parties[3].cheat(nunatak_stateless::keygen::Lie::FalseKeyTags);
        }
        match ask(&mut parties[3], &Request::Tags { to: 1, about: 2 }) {
            Ok(Reply::Given(g)) => sets.push(g),
            other => panic!("a set, not {other:?}"),
        }
    }
    let kept = deliver(&mut parties[1], 1, &first.finals, &sets[..1]).unwrap();
    assert!(!kept.key_tags[2][3].is_empty());
    if restart {
        parties[1] = s.restart(1, &parties[1]);
    }
    let later = deliver(&mut parties[1], 1, &first.finals, &sets[1..]).unwrap();
    later.key_tags[2][3] == kept.key_tags[2][3]
}

#[cfg(feature = "cheat")]
#[test]
fn a_stored_set_of_key_tags_is_not_replaced_after_a_restart() {
    assert!(stored_set_stays(true), "a restart dropped the stored set, and a false one took its place");
}

#[cfg(feature = "cheat")]
#[test]
fn twin_with_no_restart_a_stored_set_is_not_replaced() {
    assert!(stored_set_stays(false));
}

/// Finished party 1 restarts if restart, and then takes the new part of party 0, who drew anew. Whether it gives its
/// caller stored keys that name the new pair key.
fn stored_keys_follow_a_pairing(restart: bool) -> bool {
    let s = Setup::new();
    let mut parties = s.parties();
    let first = run(&s, &mut parties, &s.list(0, 1), [0, 1, 2]).expect("the run ends");
    let old = deliver(&mut parties[1], 1, &first.finals, &first.given).unwrap();
    if restart {
        parties[1] = s.restart(1, &parties[1]);
    }
    let again = Dealing::make(
        0,
        1,
        &s.drawn(0, 1),
        &s.secrets[0],
        &s.purpose.identities,
        &s.purpose.digest(),
        &s.hellos,
    )
    .unwrap();
    let r = pairing(items_for(&[again], 1).remove(0));
    assert!(matches!(ask(&mut parties[1], &r), Ok(Reply::Final { .. })));
    match parties[1].stored() {
        Some(bytes) => {
            let new = Keys::decode(&bytes).unwrap();
            new.names[0] != old.names[0] && new.key_tags == old.key_tags
        }
        None => false,
    }
}

#[test]
fn a_restarted_party_stores_the_pair_key_of_a_pairing() {
    assert!(stored_keys_follow_a_pairing(true), "no stored keys after a restart");
}

#[test]
fn twin_with_no_restart_a_party_stores_the_pair_key_of_a_pairing() {
    assert!(stored_keys_follow_a_pairing(false));
}

/// Party 2 is repaired, after a loss of its writes if lost. Whether it then sends its points of step 7 on the list of
/// its key, as a finished party does on request.
fn takes_step_seven_after_repair(lost: bool) -> bool {
    let s = Setup::new();
    let mut parties = s.parties();
    let first = run(&s, &mut parties, &s.list(0, 1), [0, 1, 3]).expect("the run ends");
    if lost {
        parties[2] = s.lost(2, false);
    }
    let r = repair(&s.list(0, 1), s.items(2), &first);
    assert!(matches!(ask(&mut parties[2], &r), Ok(Reply::Final { .. })));
    accept(&mut parties[2], 2, &s.list(0, 1), s.items(2), [0, 1, 2]).is_ok()
}

#[test]
fn a_party_repaired_after_a_loss_takes_step_seven_on_its_list() {
    assert!(takes_step_seven_after_repair(true), "the ban on signatures also withholds its points");
}

#[test]
fn twin_a_late_party_takes_step_seven_on_its_list_after_repair() {
    assert!(takes_step_seven_after_repair(false));
}

// Draw numbers and purposes (section 2, first paragraph and step 1).

/// Whether party 1 deals to each valid hello of party 0, shown in order of draw number up to last.
fn serves_up_to(last: u8) -> bool {
    let s = Setup::new();
    let pi = s.purpose.digest();
    let mut p = s.fresh(1);
    let mut all = true;
    for draw in 0..=last {
        let h = Hello::make(0, draw, &s.drawn(0, draw), &s.secrets[0], &s.purpose.identities, &pi).unwrap();
        if h.valid(&s.purpose.identities, &pi) {
            match ask(&mut p, &Request::Hellos(vec![h])) {
                Ok(Reply::Deal(d)) => all = all && d.item_for(0).is_some(),
                other => panic!("a dealing, not {other:?}"),
            }
        }
    }
    all
}

#[test]
fn each_valid_hello_of_an_honest_peer_is_served() {
    assert!(serves_up_to(seeds::DRAWS), "five draw numbers are valid, and four hellos are served");
}

#[test]
fn twin_the_hellos_below_the_last_draw_are_served() {
    assert!(serves_up_to(seeds::DRAWS - 1));
}

/// Whether party 0 accepts the list of dealers 2 and 3.
fn accepts_dealers_two_and_three(twice: bool) -> bool {
    let s = Setup::with(twice);
    match Party::new(0, &s.purpose, &s.secrets[0], &[61; 32]) {
        Ok(mut p) => accept(&mut p, 0, &s.list(2, 3), s.items(0), [0, 2, 3]).is_ok(),
        Err(_) => false,
    }
}

#[test]
fn a_purpose_with_one_identity_key_at_two_places_is_refused() {
    assert!(!accepts_dealers_two_and_three(true), "both listed dealers sign under one identity key");
}

#[test]
fn twin_a_purpose_with_four_identity_keys_is_taken() {
    assert!(accepts_dealers_two_and_three(false));
}

// A party whose draw number is above the first signs no accept or commit (section 2, Repair; section 7).

/// Parties 0 and 1 finish a key with the cheater, and party 2 is late. Party 0 loses its purpose seed, writes a new
/// one with the next draw number, with a note of the loss if note, and starts from that disk. The cheater then runs
/// another list with parties 0 and 2: the signers of final signatures on a second key.
fn second_key_after_a_new_draw(note: bool) -> Result<Vec<usize>, Refused> {
    let s = Setup::new();
    let pi = s.purpose.digest();
    let mut parties = s.parties();
    let first = run(&s, &mut parties, &s.list(0, 1), [0, 1, 3]).expect("the first run ends");
    let sigma = s.drawn(0, 1);
    let disk = Disk::start(RULES, &pi, 0, 1, note, &sigma);
    parties[0] = named(Party::restore(0, &s.purpose, &s.secrets[0], &disk.encode()).unwrap());
    parties[3] = s.fresh(3);
    let hello = [Hello::make(0, 1, &sigma, &s.secrets[0], &s.purpose.identities, &pi).unwrap()];
    let mut again: Vec<Dealing> = (2..4)
        .map(|i| {
            Dealing::make(i, 0, &s.sigmas[i], &s.secrets[i], &s.purpose.identities, &pi, &hello).unwrap()
        })
        .collect();
    again.push(Dealing::make(0, 1, &sigma, &s.secrets[0], &s.purpose.identities, &pi, &s.hellos).unwrap());
    let who = [0, 2, 3];
    let mut accepted = Vec::new();
    for j in who {
        let mut items = items_for(&again, j);
        items.extend(items_for(&s.dealings[2..], j));
        accepted.push(accept(&mut parties[j], j, &s.list(2, 3), items, who)?);
    }
    let cubes = to_cubes(&s, &mut parties, &s.list(2, 3), who, &accepted)?;
    let second = to_finals(&mut parties, who, cubes)?;
    assert_ne!(second.replies[3], first.replies[3]);
    Ok(second.finals.iter().map(|f| f.0).collect())
}

#[test]
fn a_later_draw_on_disk_opens_no_second_key_with_no_note() {
    assert_eq!(second_key_after_a_new_draw(false), Err(("list", 0)), "the draw number alone bans nothing");
}

#[test]
fn a_later_draw_on_disk_opens_no_second_key_beside_the_note() {
    assert_eq!(second_key_after_a_new_draw(true), Err(("list", 0)));
}

// A party stores its own final signature, and one of each other party when it comes (step 10).

/// Party 2 is repaired on the final signatures of party 0 and the cheater, shown beside zeros in party 1's name if
/// junk. A delivery of the three true signatures follows. The signers whose signature on party 2's disk holds.
fn finals_on_disk(junk: bool) -> Vec<usize> {
    let s = Setup::new();
    let mut parties = s.parties();
    let first = run(&s, &mut parties, &s.list(0, 1), [0, 1, 3]).expect("the run ends");
    let mut r = repair(&s.list(0, 1), s.items(2), &first);
    if let Request::Repair { finals, .. } = &mut r {
        finals.retain(|f| f.0 != 1);
        if junk {
            finals.push((1, vec![0; ext::ID_SIG_LEN]));
        }
    }
    assert!(matches!(ask(&mut parties[2], &r), Ok(Reply::Final { .. })));
    deliver(&mut parties[2], 2, &first.finals, &[]).unwrap();
    let (pi, ids) = (s.purpose.digest(), &s.purpose.identities);
    let (_, body) = ending(&pi, &seeds::list_digest(&pi, &s.list(0, 1)), &first.replies).unwrap();
    let held = &parties[2].disk().last.as_ref().unwrap().finals;
    let mut out: Vec<usize> =
        held.iter().filter(|f| seeds::signed(ids, &pi, f.0, b"final", &body, &f.1)).map(|f| f.0).collect();
    out.sort();
    out
}

#[test]
fn a_false_final_signature_in_a_repair_leaves_room_for_the_true_one() {
    assert_eq!(finals_on_disk(true), vec![0, 1, 2, 3], "the repair wrote zeros in party 1's place");
}

#[test]
fn twin_a_final_signature_that_a_repair_lacked_is_stored_when_it_comes() {
    assert_eq!(finals_on_disk(false), vec![0, 1, 2, 3]);
}

// A finished party takes a new part in one step with the write, on any request (section 2, Repair and Pairing).

/// A run among parties 0, 1 and 2 with its delivery to party 1, and the item of party 0's next draw for party 1.
fn finished_and_a_new_item(s: &Setup) -> (Vec<Party>, (Header, Item)) {
    let mut parties = s.parties();
    let first = run(s, &mut parties, &s.list(0, 1), [0, 1, 2]).expect("the run ends");
    deliver(&mut parties[1], 1, &first.finals, &first.given).unwrap();
    let again = Dealing::make(
        0,
        1,
        &s.drawn(0, 1),
        &s.secrets[0],
        &s.purpose.identities,
        &s.purpose.digest(),
        &s.hellos,
    )
    .unwrap();
    (parties, items_for(&[again], 1).remove(0))
}

/// The draw of party 0's part on party 1's disk, once party 1 has answered a request that holds the new item.
fn draw_on_disk(with_the_list: bool) -> Option<u8> {
    let s = Setup::new();
    let (mut parties, shown) = finished_and_a_new_item(&s);
    if with_the_list {
        accept(&mut parties[1], 1, &s.list(0, 1), vec![shown], [0, 1, 2]).unwrap();
    } else {
        assert!(matches!(ask(&mut parties[1], &pairing(shown)), Ok(Reply::Final { .. })));
    }
    s.restart(1, &parties[1]).disk().parts[0].map(|p| p.draw)
}

#[test]
fn a_part_taken_with_the_list_is_written() {
    assert_eq!(draw_on_disk(true), Some(1));
}

#[test]
fn twin_a_part_taken_in_a_pairing_is_written() {
    assert_eq!(draw_on_disk(false), Some(1));
}

/// Party 1 is shown the new item with the list if with_the_list, and then party 2's first item in a pairing. Whether
/// its stored keys are the same before and after a restart.
fn stored_keys_outlast_a_restart(with_the_list: bool) -> bool {
    let s = Setup::new();
    let (mut parties, shown) = finished_and_a_new_item(&s);
    if with_the_list {
        accept(&mut parties[1], 1, &s.list(0, 1), vec![shown], [0, 1, 2]).unwrap();
    }
    let old = items_for(&s.dealings[2..3], 1).remove(0);
    assert!(matches!(ask(&mut parties[1], &pairing(old)), Ok(Reply::Final { .. })));
    parties[1].stored().unwrap() == s.restart(1, &parties[1]).stored().unwrap()
}

#[test]
fn a_part_taken_with_the_list_moves_the_disk_and_the_keys_alike() {
    assert!(
        stored_keys_outlast_a_restart(true),
        "the disk and the keys in use name two pair keys for party 0"
    );
}

#[test]
fn twin_a_pairing_alone_leaves_the_disk_and_the_keys_alike() {
    assert!(stored_keys_outlast_a_restart(false));
}

// An item under a table that the list does not name gives its part, which no hash tests (step 4).

/// The cheater draws anew and signs an item for finished party 1 whose contributions miss its new table. Whether
/// party 1 writes the part, shown in a pairing or else in a repeated repair.
fn takes_the_part_of_a_false_item(in_a_pairing: bool) -> bool {
    let s = Setup::new();
    let pi = s.purpose.digest();
    let mut parties = s.parties();
    let first = run(&s, &mut parties, &s.list(0, 1), [0, 1, 3]).expect("the run ends");
    let mut again =
        Dealing::make(3, 1, &s.drawn(3, 1), &s.secrets[3], &s.purpose.identities, &pi, &s.hellos).unwrap();
    let k = again.item_for(1).unwrap();
    again.items[k].masked[0] ^= 1;
    again.resign(&s.secrets[3], &s.purpose.identities, &pi).unwrap();
    let mut shown = items_for(&[again], 1);
    let r = if in_a_pairing { pairing(shown.remove(0)) } else { repair(&s.list(0, 1), shown, &first) };
    let _ = ask(&mut parties[1], &r);
    parties[1].disk().parts[3].map(|p| p.draw) == Some(1)
}

#[test]
fn a_pairing_takes_the_part_of_an_unlisted_item_untested() {
    assert!(takes_the_part_of_a_false_item(true));
}

#[test]
fn twin_a_repair_takes_the_part_of_an_unlisted_item_untested() {
    assert!(takes_the_part_of_a_false_item(false));
}

// Tests on receipt, and what a refused request leaves.

/// Late party 2 is shown a repair with the true commits changed: whether it signs, and whether its disk moved.
fn repaired_on(change: fn(&mut Signatures)) -> (bool, bool) {
    let s = Setup::new();
    let mut parties = s.parties();
    let mut first = run(&s, &mut parties, &s.list(0, 1), [0, 1, 3]).expect("the run ends");
    change(&mut first.commits);
    let r = repair(&s.list(0, 1), s.items(2), &first);
    let before = parties[2].disk().encode();
    let signed = matches!(ask(&mut parties[2], &r), Ok(Reply::Final { .. }));
    (signed, parties[2].disk().encode() != before)
}

#[test]
fn a_repair_needs_three_true_commits_of_distinct_parties() {
    assert_eq!(repaired_on(|_| {}), (true, true));
    assert_eq!(repaired_on(|c| c.truncate(2)), (false, false));
    assert_eq!(repaired_on(|c| c[2].1[0] ^= 1), (false, false));
    assert_eq!(repaired_on(|c| c[2] = c[0].clone()), (false, false));
}

#[test]
fn a_request_with_bad_windows_keeps_the_run_and_writes_no_mark() {
    let s = Setup::new();
    let mut parties = s.parties();
    let who = [0, 1, 3];
    let accepted = accepts(&s, &mut parties, &s.list(0, 1), who).unwrap();
    let other = Request::List {
        list: s.list(2, 3),
        deals: s.items(0),
        forwards: Vec::new(),
        windows: vec![window(1, who)],
    };
    assert_eq!(ask(&mut parties[0], &other), Err(Abort::Malformed));
    let commit = Request::Commit {
        certificate: s.certify(&s.list(0, 1), who, &accepted),
        opened: vec![0; VALUES],
        windows: vec![window(0, who)],
    };
    assert_eq!(ask(&mut parties[0], &commit), Err(Abort::Malformed), "the run on the first list stands");
    assert!(parties[0].disk().mark().is_none());
    assert!(to_cubes(&s, &mut parties, &s.list(0, 1), who, &accepted).is_ok());
}

#[test]
fn a_party_repaired_after_a_loss_runs_its_own_list_alone_after_a_restart() {
    let s = Setup::new();
    let mut parties = s.parties();
    let first = run(&s, &mut parties, &s.list(0, 1), [0, 1, 3]).expect("the run ends");
    parties[0] = s.lost(0, true);
    let r = repair(&s.list(0, 1), s.items(0), &first);
    assert!(matches!(ask(&mut parties[0], &r), Ok(Reply::Final { .. })));
    parties[0] = s.restart(0, &parties[0]);
    assert!(accept(&mut parties[0], 0, &s.list(2, 3), s.items(0), [0, 2, 3]).is_err());
    let again = run(&s, &mut parties, &s.list(0, 1), [0, 1, 2]).expect("the run ends again");
    assert!(again.replies == first.replies && again.finals.len() == 3);
    assert_eq!(again.finals[0], first.finals[0]);
    // A second loss bans it again.
    parties[0] = s.lost(0, true);
    assert!(accept(&mut parties[0], 0, &s.list(0, 1), s.items(0), [0, 1, 2]).is_err());
}

#[test]
fn a_last_delivery_with_nothing_new_keeps_tags_and_signatures_after_a_restart() {
    let s = Setup::new();
    let mut parties = s.parties();
    let first = run(&s, &mut parties, &s.list(0, 1), [0, 1, 3]).expect("the run ends");
    let kept = deliver(&mut parties[1], 1, &first.finals, &first.given).unwrap();
    let mut back = s.restart(1, &parties[1]);
    let later = deliver(&mut back, 1, &first.finals[..2].to_vec(), &[]).unwrap();
    assert!(later.key_tags == kept.key_tags && !kept.key_tags[2][0].is_empty());
    assert_eq!(back.disk().last.as_ref().unwrap().finals.len(), 3);
}

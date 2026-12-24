//! Safety of key generation on a walk over replayed requests. Copies of all parties record the requests that party 1
//! meets on two lists, on true and false replies and on two cuts of windows. Party 1 then meets them in a random
//! order, alone and in whole requests, with steps and fields swapped among views and with restarts from the bytes of
//! its disk. It must open only the true cubes and the true t of one list, commit to one list, sign one key, mark no
//! list on a certificate of a coordinator that nobody named, and complain of nobody (proofs/stateless-keygen.md,
//! Theorem 1, steps 1, 3 and 5). Three controls break these rules on purpose and are caught.
#![cfg_attr(not(feature = "cheat"), allow(dead_code, unused_imports))]
mod common;

use common::{COORDINATORS, certificate, coordinator_key, named};
use nunatak_stateless::engine::{Window, open_window};
use nunatak_stateless::ext;
#[cfg(feature = "cheat")]
use nunatak_stateless::keygen::Lie;
use nunatak_stateless::keygen::Party;
use nunatak_stateless::keygen::key::{STEP_CUBES, VALUES};
use nunatak_stateless::keygen::seeds::{self, Dealing, Header, Hello, Item, Listed, Purpose};
use nunatak_stateless::keygen::wire::{Reply, Request, Signatures, Tags};
use nunatak_stateless::oracle::{RULES, View};

const ME: usize = 1;
const Q: u32 = 8_380_417;

struct Setup {
    purpose: Purpose,
    secrets: Vec<Vec<u8>>,
    hellos: Vec<Hello>,
    dealings: Vec<Dealing>,
}

impl Setup {
    fn new() -> Setup {
        let mut identities = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
        let mut secrets = Vec::new();
        for i in 0..4 {
            let (pk, sk) = ext::identity(&[i as u8 + 71; 32]);
            identities[i] = pk;
            secrets.push(sk.to_vec());
        }
        let purpose = Purpose { task: b"walk".to_vec(), identities, rules: RULES };
        let pi = purpose.digest();
        let sigmas: Vec<[u8; 64]> =
            (0..4).map(|i| seeds::purpose_seed(&secrets[i], &pi, 0, &[i as u8 + 81; 32])).collect();
        let hellos: Vec<Hello> = (0..4)
            .map(|i| Hello::make(i, 0, &sigmas[i], &secrets[i], &purpose.identities, &pi).unwrap())
            .collect();
        let dealings = (0..4)
            .map(|i| Dealing::make(i, 0, &sigmas[i], &secrets[i], &purpose.identities, &pi, &hellos).unwrap())
            .collect();
        Setup { purpose, secrets, hellos, dealings }
    }

    fn fresh(&self, i: usize) -> Party {
        named(Party::new(i, &self.purpose, &self.secrets[i], &[i as u8 + 81; 32]).unwrap())
    }

    fn restart(&self, p: &Party) -> Party {
        Party::restore(ME, &self.purpose, &self.secrets[ME], &p.disk().encode()).expect("its own disk")
    }

    fn list(&self, a: usize, b: usize) -> Listed {
        vec![self.dealings[a].header.clone(), self.dealings[b].header.clone()]
    }

    fn items(&self, j: usize) -> Vec<(Header, Item)> {
        let mut out = Vec::new();
        for d in &self.dealings {
            if let Some(k) = d.item_for(j) {
                out.push((d.header.clone(), d.items[k].clone()));
            }
        }
        out
    }
}

fn ask(p: &mut Party, r: &Request) -> Option<Reply> {
    p.answer(&r.encode()).ok().map(|b| Reply::decode_named(&b).expect("a reply").1)
}

fn window(segment: usize, who: [usize; 3]) -> Window {
    Window { segment, lo: 0, hi: VALUES, parties: who }
}

/// The requests that party 1 met on one view, and on a true view what it opened and signed.
#[derive(Default)]
struct Recorded {
    requests: Vec<Request>,
    vectors: Vec<Vec<u32>>,
}

/// Asks each of three parties, keeps the request of party 1, and gives the replies, or None if one refused.
fn round(
    parties: &mut [Party],
    who: [usize; 3],
    out: &mut Recorded,
    make: &dyn Fn(usize) -> Request,
) -> Option<Vec<Reply>> {
    out.requests.push(make(ME));
    who.iter().map(|&j| ask(&mut parties[j], &make(j))).collect()
}

fn vectors(replies: Vec<Reply>) -> Vec<(Vec<u32>, Tags)> {
    replies
        .into_iter()
        .map(|r| match r {
            Reply::Vector { values, tags } | Reply::Ends { ends: values, tags } => (values, tags),
            other => panic!("a vector, not {other:?}"),
        })
        .collect()
}

/// The other party's vector and the MACs of an opening, for party j.
fn opening(sent: &[(Vec<u32>, Tags)], who: [usize; 3], j: usize) -> ((usize, Vec<u32>), Tags) {
    let b = (0..3).find(|&k| who[k] != j).unwrap();
    let mut t = [[0u8; 32]; 4];
    for k in 0..3 {
        t[who[k]] = sent[k].1[j];
    }
    ((who[b], sent[b].0.clone()), t)
}

/// A run of fresh copies on a list among three parties, with o1 or o2 changed at one place if false_at names it. A
/// false view ends at the request of the cubes, which the copies refuse.
fn record(s: &Setup, list: &Listed, who: [usize; 3], false_at: usize) -> Recorded {
    let mut out = Recorded::default();
    let mut parties: Vec<Party> = (0..4).map(|i| s.fresh(i)).collect();
    let me = who.iter().position(|&j| j == ME).unwrap();
    let (mut sigs, mut points): (Signatures, Vec<Vec<u32>>) = (Vec::new(), Vec::new());
    let listed = |j| Request::List {
        list: list.clone(),
        deals: s.items(j),
        forwards: Vec::new(),
        windows: vec![window(0, who)],
    };
    for (k, r) in round(&mut parties, who, &mut out, &listed).unwrap().into_iter().enumerate() {
        let Reply::Accept { sig, points: p } = r else { panic!("an accept") };
        sigs.push((who[k], sig));
        points.push(p[0].clone());
    }
    let mut o1 = open_window(&window(0, who), &[&points[0], &points[1], &points[2]]);
    if false_at == 1 {
        o1[17] = (o1[17] + 1) % Q;
    }
    let pi = s.purpose.digest();
    let certified = Some(certificate(&pi, &seeds::list_digest(&pi, list), sigs, 0));
    let commit = |_| Request::Commit {
        certificate: certified.clone(),
        opened: o1.clone(),
        windows: vec![window(1, who)],
    };
    let (mut commits, mut points): (Signatures, Vec<Vec<u32>>) = (Vec::new(), Vec::new());
    for (k, r) in round(&mut parties, who, &mut out, &commit).unwrap().into_iter().enumerate() {
        let Reply::Commit { sig: Some(sig), points: p } = r else { panic!("a commit") };
        commits.push((who[k], sig));
        points.push(p[0].clone());
    }
    let mut o2 = open_window(&window(1, who), &[&points[0], &points[1], &points[2]]);
    if false_at == 2 {
        o2[17] = (o2[17] + 1) % Q;
    }
    let prove = |_| Request::Prove { opened: o2.clone(), windows: vec![window(0, who), window(1, who)] };
    let mut proofs = Vec::new();
    for r in round(&mut parties, who, &mut out, &prove).unwrap() {
        let Reply::Proof { proof, tags } = r else { panic!("a proof") };
        proofs.push((proof, tags));
    }
    let shown = |j: usize| Request::Ends {
        proofs: (0..3).map(|k| (who[k], proofs[k].0.clone(), proofs[k].1[j], None)).collect(),
    };
    let ends = vectors(round(&mut parties, who, &mut out, &shown).unwrap());
    let cubes = |j: usize| Request::Cubes {
        commits: commits.clone(),
        ends: (0..3).map(|k| (who[k], ends[k].0.clone(), ends[k].1[j])).collect(),
    };
    let Some(opened) = round(&mut parties, who, &mut out, &cubes) else {
        assert_ne!(false_at, 0, "a true view passes");
        return out;
    };
    assert_eq!(false_at, 0, "a false view fails");
    let opened = vectors(opened);
    let key = |j| {
        let (vector, tags) = opening(&opened, who, j);
        Request::Key { vector, tags }
    };
    let t = vectors(round(&mut parties, who, &mut out, &key).unwrap());
    let last = |j| {
        let (vector, tags) = opening(&t, who, j);
        Request::Final { vector, tags }
    };
    let mut finals = Vec::new();
    for (k, r) in round(&mut parties, who, &mut out, &last).unwrap().into_iter().enumerate() {
        let Reply::Final { sig, .. } = r else { panic!("a final signature") };
        finals.push((who[k], sig));
    }
    out.vectors = vec![opened[me].0.clone(), t[me].0.clone()];
    out.requests.push(Request::Repair {
        list: list.clone(),
        deals: s.items(ME),
        forwards: Vec::new(),
        replies: parties[ME].disk().last.as_ref().unwrap().replies.clone(),
        finals,
        commits: parties[ME].disk().committed.as_ref().unwrap().commits.clone(),
    });
    out
}

/// A request with one field taken from a request of the same kind on another view.
fn mixed(a: &Request, b: &Request) -> Request {
    match (a.clone(), b.clone()) {
        (Request::Commit { certificate, windows, .. }, Request::Commit { opened, .. }) => {
            Request::Commit { certificate, opened, windows }
        }
        (Request::Prove { opened, .. }, Request::Prove { windows, .. }) => Request::Prove { opened, windows },
        (Request::Cubes { commits, .. }, Request::Cubes { ends, .. }) => Request::Cubes { commits, ends },
        (Request::Key { vector, .. }, Request::Key { tags, .. }) => Request::Key { vector, tags },
        (Request::Final { vector, .. }, Request::Final { tags, .. }) => Request::Final { vector, tags },
        (Request::Repair { list, deals, forwards, replies, commits, .. }, Request::Repair { finals, .. }) => {
            Request::Repair { list, deals, forwards, replies, finals, commits }
        }
        (other, _) => other,
    }
}

/// A request of the commit with no certificate, or with one that the coordinator whom nobody named signed on its list.
fn uncertified(s: &Setup, view: &Recorded, unnamed: bool) -> Request {
    let (Request::List { list, .. }, Request::Commit { certificate: Some(c), opened, windows }) =
        (&view.requests[0], view.requests[1].clone())
    else {
        panic!("a list and a commit")
    };
    let pi = s.purpose.digest();
    let other = certificate(&pi, &seeds::list_digest(&pi, list), c.accepts, COORDINATORS);
    Request::Commit { certificate: if unnamed { Some(other) } else { None }, opened, windows }
}

/// The step that a request asks for.
fn last_of(r: &Request) -> &Request {
    match r {
        Request::Whole(steps) => &steps[steps.len() - 1],
        other => other,
    }
}

/// How a control breaks a rule.
#[derive(Clone, Copy, PartialEq)]
enum Control {
    None,
    /// Party 1 changes a value of its cubes.
    FalseCubes,
    /// Party 1 restarts from a disk with no mark, commits or final state.
    Wiped,
    /// The callers of party 1 name the further coordinator too.
    Named,
}

/// What the walks met: vectors opened, commits, final signatures, and breaks of the rules.
#[derive(Debug, Default)]
struct Seen {
    vectors: usize,
    commits: usize,
    finals: usize,
    refused_cubes: usize,
    /// Whole requests that opened a vector or gave a final signature, and those that were refused.
    whole: usize,
    refused_whole: usize,
    breaks: Vec<&'static str>,
}

fn walk(walks: u64, steps: usize, control: Control) -> Seen {
    let s = Setup::new();
    let (one, two) = (s.list(0, 1), s.list(2, 3));
    let views = [
        record(&s, &one, [0, 1, 3], 0),
        record(&s, &one, [0, 1, 2], 0),
        record(&s, &one, [0, 1, 3], 1),
        record(&s, &one, [0, 1, 3], 2),
        record(&s, &two, [1, 2, 3], 0),
        record(&s, &two, [1, 2, 3], 1),
        record(&s, &two, [0, 1, 2], 2),
    ];
    assert!(views[0].vectors == views[1].vectors && views[0].vectors != views[4].vectors);
    let (header, item) = s.items(ME).remove(0);
    let aside = [
        Request::SignProof,
        Request::Marks,
        Request::Tags { to: 0, about: 2 },
        Request::Forward { list: one.clone(), hello: s.hellos[2].clone() },
        Request::Forward { list: two.clone(), hello: s.hellos[3].clone() },
        Request::PairWith { header: Box::new(header), item: Box::new(item) },
    ];
    let loose: Vec<[Request; 2]> =
        views.iter().map(|v| [uncertified(&s, v, false), uncertified(&s, v, true)]).collect();
    let unnamed = coordinator_key(COORDINATORS).0;
    let mut seen = Seen::default();
    for w in 0..walks {
        let mut x = 0x9e37_79b9_7f4a_7c15u64.wrapping_mul(w + 1);
        let mut draw = |n: usize| {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (x >> 33) as usize % n
        };
        let start = || {
            let mut p = s.fresh(ME);
            #[cfg(feature = "cheat")]
            if control == Control::FalseCubes {
                p.cheat(Lie::FalseOpening(STEP_CUBES));
            }
            if control == Control::Named {
                p.name_coordinator(&unnamed).unwrap();
            }
            p
        };
        let mut p = start();
        let (mut view, mut at) = (draw(views.len()), 0);
        let (mut committed, mut signed): (Vec<Vec<u8>>, Vec<Vec<u8>>) = (Vec::new(), Vec::new());
        let mut marks: Vec<View> = Vec::new();
        let mut lists = [false; 2];
        for _ in 0..steps {
            let r = match draw(25) {
                0 => {
                    p = match control {
                        Control::None | Control::Named => s.restart(&p),
                        _ => start(),
                    };
                    at = 0;
                    continue;
                }
                1 => aside[draw(aside.len())].clone(),
                2 | 3 => {
                    view = draw(views.len());
                    continue;
                }
                4 => {
                    at = draw(8);
                    continue;
                }
                5 | 6 => {
                    let (a, b) = (&views[view].requests, &views[draw(views.len())].requests);
                    mixed(&a[at % a.len()], &b[at % b.len()])
                }
                7 => loose[view][draw(2)].clone(),
                8..=11 => {
                    // Two to seven steps of this view, now and then with a step or a field of another one.
                    let a = &views[view].requests;
                    let mut steps = a[..(2 + draw(6)).min(a.len().min(7))].to_vec();
                    let (k, b) = (draw(steps.len()), &views[draw(views.len())].requests);
                    match draw(6) {
                        0 if k < b.len() => steps[k] = b[k].clone(),
                        1 if k < b.len() => steps[k] = mixed(&steps[k], &b[k]),
                        2 => steps[1] = loose[view][draw(2)].clone(),
                        _ => {}
                    }
                    Request::Whole(steps)
                }
                _ => {
                    let a = &views[view].requests;
                    at = (at % a.len()) + 1;
                    a[at - 1].clone()
                }
            };
            let cubes = matches!(last_of(&r), Request::Cubes { .. });
            let reply = ask(&mut p, &r);
            if matches!(r, Request::Whole(_)) {
                seen.whole += matches!(reply, Some(Reply::Vector { .. } | Reply::Final { .. })) as usize;
                seen.refused_whole += reply.is_none() as usize;
            }
            match reply {
                Some(Reply::Vector { values, .. }) => {
                    seen.vectors += 1;
                    let k = if cubes { 0 } else { 1 };
                    if values != views[0].vectors[k] && values != views[4].vectors[k] {
                        seen.breaks.push("a vector that is not the true one");
                    }
                    lists[0] |= values == views[0].vectors[k];
                    lists[1] |= values == views[4].vectors[k];
                }
                Some(Reply::Commit { sig: Some(sig), .. }) => {
                    seen.commits += 1;
                    if !committed.contains(&sig) {
                        committed.push(sig);
                    }
                }
                Some(Reply::Final { sig, .. }) => {
                    seen.finals += 1;
                    if !signed.contains(&sig) {
                        signed.push(sig);
                    }
                }
                Some(Reply::Complaint(_)) => seen.breaks.push("a complaint"),
                None if cubes => seen.refused_cubes += 1,
                _ => {}
            }
            if let Some(m) = p.disk().mark()
                && !marks.contains(&m)
            {
                marks.push(m);
            }
            if p.disk().marked.as_ref().is_some_and(|m| m.certificate.key == unnamed) {
                seen.breaks.push("a mark on a certificate that no named coordinator signed");
            }
        }
        // A party takes back each disk that it wrote, and ends with the same stored values.
        assert!(s.restart(&p).disk().encode() == p.disk().encode());
        if lists == [true; 2] {
            seen.breaks.push("vectors of two lists");
        }
        // Identity signatures are deterministic, so two signatures of a kind are on two values.
        if committed.len() > 1 || marks.len() > 1 {
            seen.breaks.push("commits on two lists");
        }
        if signed.len() > 1 {
            seen.breaks.push("final signatures on two keys");
        }
    }
    seen
}

#[test]
fn replays_in_any_order_open_only_true_values_of_one_list_and_sign_one_key() {
    let seen = walk(24, 120, Control::None);
    println!("{seen:?}");
    assert!(seen.vectors >= 40 && seen.commits >= 40 && seen.finals >= 40 && seen.refused_cubes >= 40);
    assert!(seen.whole >= 40 && seen.refused_whole >= 40);
    assert!(seen.breaks.is_empty());
}

#[cfg(feature = "cheat")]
#[test]
fn control_a_false_vector_is_caught() {
    assert!(walk(6, 120, Control::FalseCubes).breaks.contains(&"a vector that is not the true one"));
}

#[test]
fn control_a_wiped_disk_is_caught() {
    let seen = walk(24, 120, Control::Wiped);
    println!("{seen:?}");
    for kind in ["commits on two lists", "vectors of two lists", "final signatures on two keys"] {
        assert!(seen.breaks.contains(&kind), "{kind}");
    }
}

#[test]
fn control_a_mark_on_the_further_coordinators_certificate_is_caught() {
    let seen = walk(24, 40, Control::Named);
    assert!(seen.breaks.contains(&"a mark on a certificate that no named coordinator signed"));
}

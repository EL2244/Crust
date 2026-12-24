//! Requests with the whole transcript: their form, and what a party does on them.
mod by_hand;
mod common;

use by_hand::*;

const WHO: [usize; 3] = [0, 1, 2];

/// The steps that party 1 is sent in a run among parties 0, 1 and 2, each with its reply.
fn transcript(s: &Setup) -> (Vec<Request>, Vec<Reply>) {
    let mut parties = s.parties();
    let mut c = common::first_coordinator(&s.purpose);
    let (mut steps, mut replies) = (Vec::new(), Vec::new());
    for _ in 0..12 {
        for (p, m) in c.requests() {
            let step = common::last_step(&m).unwrap();
            let early = matches!(step, Request::Start | Request::Hellos(_));
            let reply = if p == 3 { Err(Abort::Link) } else { parties[p].answer(&m) };
            if p == 1 && !early {
                steps.push(step);
                replies.push(Reply::decode_named(reply.as_ref().unwrap()).unwrap().1);
            }
            c.take(p, reply);
        }
    }
    assert_eq!(steps.len(), 7);
    (steps, replies)
}

#[test]
fn a_party_with_no_memory_gives_the_reply_of_each_step() {
    let s = Setup::new();
    let (steps, replies) = transcript(&s);
    for n in 2..=7 {
        let mut p = s.fresh(1);
        assert!(ask(&mut p, &steps[n - 1]).is_err(), "step {n} alone");
        assert!(ask(&mut p, &Request::Whole(steps[..n].to_vec())).unwrap() == replies[n - 1], "step {n}");
        // What the steps write is on disk with the reply: the mark, the commits and the final state.
        let back = s.restart(1, &p);
        let d = back.disk();
        assert_eq!((d.marked.is_some(), d.committed.is_some(), d.last.is_some()), (true, n >= 5, n == 7));
    }
    let sign = [&steps[..3], &[Request::SignProof]].concat();
    assert!(matches!(ask(&mut s.fresh(1), &Request::Whole(sign)), Ok(Reply::ProofSig(_))));
    let Request::List { list, .. } = &steps[0] else { panic!("a list") };
    let forward = Request::Forward { list: list.clone(), hello: s.hellos[3].clone() };
    assert_eq!(ask(&mut s.fresh(1), &forward).err(), Some(Abort::Order));
    let whole = Request::Whole(vec![steps[0].clone(), forward]);
    assert!(matches!(ask(&mut s.fresh(1), &whole), Ok(Reply::Forward(_))));
}

#[test]
fn steps_out_of_their_order_do_not_decode() {
    let s = Setup::new();
    let (steps, _) = transcript(&s);
    let Request::List { list, .. } = &steps[0] else { panic!("a list") };
    let forward = Request::Forward { list: list.clone(), hello: s.hellos[3].clone() };
    let at = Request::At { at: [0; 64], request: Box::new(steps[1].clone()) };
    let pick = |places: &[usize]| -> Vec<Request> { places.iter().map(|&k| steps[k].clone()).collect() };
    let bad = [
        vec![],
        pick(&[0]),
        pick(&[1, 2]),
        pick(&[0, 2]),
        pick(&[0, 1, 2, 4]),
        pick(&[0, 1, 2, 3, 5]),
        pick(&[0, 1, 2, 3, 4, 6]),
        pick(&[0, 1, 2, 3, 4, 5, 6, 6]),
        pick(&[0, 1, 1]),
        vec![steps[0].clone(), forward.clone(), steps[2].clone()],
        [pick(&[0, 1]), vec![forward]].concat(),
        [pick(&[0, 1, 2]), vec![Request::SignProof], pick(&[4])].concat(),
        [pick(&[0, 1]), vec![Request::SignProof]].concat(),
        vec![steps[0].clone(), at],
        vec![steps[0].clone(), Request::Whole(pick(&[0, 1]))],
    ];
    for (k, steps) in bad.into_iter().enumerate() {
        assert_eq!(
            Request::decode(&Request::Whole(steps).encode()).err(),
            Some(Abort::Malformed),
            "case {k}"
        );
    }
    let good = Request::Whole(steps.clone()).encode();
    assert!(Request::decode(&good).unwrap() == Request::Whole(steps));
    assert!(Request::decode(&good[..good.len() - 1]).is_err());
    assert!(Request::decode(&[&good[..], &[0]].concat()).is_err());
    assert!(Request::decode(&[16, 2, 0, 0, 0, 0, 0, 0, 0, 0]).is_err());
}

#[test]
fn a_whole_request_stops_at_the_first_step_that_does_not_pass() {
    let s = Setup::new();
    let (steps, _) = transcript(&s);
    let with = |k: usize, change: &dyn Fn(&mut Request)| {
        let mut steps = steps.clone();
        change(&mut steps[k]);
        let mut p = s.fresh(1);
        let reply = ask(&mut p, &Request::Whole(steps));
        (reply, p.disk().marked.is_some(), p.disk().committed.is_some(), p.disk().last.is_some())
    };
    let (reply, mark, ..) = with(0, &|r| {
        if let Request::List { deals, .. } = r {
            deals.clear()
        }
    });
    assert!(matches!(reply, Ok(Reply::Missing(_))) && !mark);
    let (reply, mark, ..) = with(1, &|r| {
        if let Request::Commit { certificate, .. } = r {
            certificate.as_mut().unwrap().sig[9] ^= 1
        }
    });
    assert!(reply == Err(Abort::Order) && !mark);
    // Other squares than those on which the proofs were made: no MAC holds, and nothing opens.
    let (reply, mark, commits, _) = with(1, &|r| {
        if let Request::Commit { opened, .. } = r {
            opened[0] = add(opened[0], 1)
        }
    });
    assert!(reply == Err(Abort::Order) && mark && !commits);
    let (reply, _, commits, _) = with(3, &|r| {
        if let Request::Ends { proofs } = r {
            proofs[0].2[0] ^= 1
        }
    });
    assert!(reply == Ok(Reply::Complain(vec![0])) && !commits);
    let (reply, _, commits, _) = with(4, &|r| {
        if let Request::Cubes { ends, .. } = r {
            ends[0].2[0] ^= 1
        }
    });
    assert!(reply == Err(Abort::Proof) && !commits);
    let (reply, _, commits, last) = with(5, &|r| {
        if let Request::Key { tags, .. } = r {
            tags[0][0] ^= 1
        }
    });
    assert!(reply == Err(Abort::Tag) && commits && !last);
    let (reply, .., last) = with(5, &|_| {});
    assert!(matches!(reply, Ok(Reply::Final { .. })) && last);
}

#[test]
fn a_bound_party_answers_another_list_with_its_commits() {
    let s = Setup::new();
    let mut parties = s.parties();
    let (list, other) = (s.list(0, 1), s.list(2, 3));
    let e = run(&s, &mut parties, &list, WHO).unwrap();
    let shown =
        |l: &Listed| Request::List { list: l.clone(), deals: s.items(1), forwards: vec![], windows: vec![] };
    let forward = |l: &Listed| Request::Forward { list: l.clone(), hello: s.hellos[3].clone() };
    let before = parties[1].disk().encode();
    let marks = ask(&mut parties[1], &Request::Marks).unwrap();
    let whole = Request::Whole(vec![shown(&other), forward(&other)]);
    for r in [shown(&other), forward(&other), whole, repair(&other, s.items(1), &e)] {
        assert!(ask(&mut parties[1], &r).unwrap() == marks);
    }
    assert_eq!(parties[1].disk().encode(), before);
    assert!(matches!(ask(&mut parties[1], &shown(&list)), Ok(Reply::Accept { .. })));
    assert!(matches!(ask(&mut parties[1], &forward(&list)), Ok(Reply::Forward(_))));
}

#[test]
fn a_commit_that_names_the_view_of_another_list_is_refused() {
    let s = Setup::new();
    let pi = s.purpose.digest();
    let first = |l: &Listed| key::first_view(&seeds::first_digest(&pi, &seeds::list_digest(&pi, l)), 0);
    let commit =
        Request::Commit { certificate: None, opened: vec![0; VALUES], windows: vec![window(1, WHO)] };
    let mut p = s.fresh(1);
    accept(&mut p, 1, &s.list(2, 3), s.items(1), WHO).unwrap();
    for (list, taken) in [(s.list(0, 1), false), (s.list(2, 3), true)] {
        let at = Request::At { at: first(&list), request: Box::new(commit.clone()) };
        assert_eq!(ask(&mut p, &at).is_ok(), taken);
    }
}

/// A peer signs one hello many times, and spends one of the D hellos that a party serves.
#[test]
fn hellos_that_sign_the_same_values_count_once() {
    let s = Setup::new();
    let pi = s.purpose.digest();
    let mut body = vec![0];
    (0..3).for_each(|i| body.extend_from_slice(&s.hellos[3].keys[i]));
    let statement = seeds::statement(&pi, 3, b"hello", &body);
    let (mut key, mut encoded) = (vec![0; 1952], vec![0; 4032]);
    assert!(mldsa::keygen(mldsa::Set::MlDsa65, s.secrets[3][..].try_into().unwrap(), &mut key, &mut encoded));
    let mut p = s.fresh(0);
    let mut served = |h: Hello| match ask(&mut p, &Request::Hellos(vec![h])) {
        Ok(Reply::Deal(d)) => d.items.len(),
        _ => panic!("a dealing"),
    };
    for k in 1..=2 * seeds::DRAWS {
        let mut again = s.hellos[3].clone();
        let context = b"nunatak-stateless/keygen";
        assert!(mldsa::sign(mldsa::Set::MlDsa65, &encoded, context, &statement, &[k; 32], &mut again.sig));
        assert!(again != s.hellos[3] && served(again) == 1);
    }
    for k in 1..=seeds::DRAWS {
        let other = Hello::make(3, 0, &[k; 64], &s.secrets[3], &s.purpose.identities, &pi).unwrap();
        assert_eq!(served(other), (k < seeds::DRAWS) as usize);
    }
}

#[test]
fn nested_requests_are_refused_on_a_small_stack() {
    let depth = 20_000usize;
    let at = [[&[15u8][..], &[0; 64]].concat().repeat(depth), vec![14]].concat();
    // Each frame opens a whole request whose first step is the rest of the bytes.
    let mut whole = Vec::new();
    for k in 0..depth {
        whole.extend_from_slice(&[16, 2]);
        whole.extend_from_slice(&(6 * (depth - 1 - k) as u32 + 1).to_le_bytes());
    }
    whole.push(14);
    for m in [at, whole] {
        let thread = std::thread::Builder::new().stack_size(1 << 18);
        let verdict = thread.spawn(move || Request::decode(&m).err()).unwrap().join().unwrap();
        assert_eq!(verdict, Some(Abort::Malformed));
    }
    let once = [&[15u8][..], &[0; 64], &[14]].concat();
    assert!(Request::decode(&once).is_ok());
}

#[test]
fn a_complaint_proves_the_accused_false_or_nothing() {
    let s = Setup::new();
    let (pi, ids) = (s.purpose.digest(), &s.purpose.identities);
    let (header, item) = s.items(2)[0].clone();
    let forged =
        seeds::Complaint { by: 2, accused: 0, header: Some(header), forward: None, item, seed: [0; 64] };
    assert!(!seeds::judge(&pi, ids, &s.hellos[2], &s.list(0, 1), &forged));
    let mut d = s.dealings[3].clone();
    d.items.iter_mut().for_each(|i| i.masked[0] ^= 1);
    d.resign(&s.secrets[3], &s.purpose.identities, &pi).unwrap();
    let list = vec![s.dealings[0].header.clone(), d.header.clone()];
    let deals = items_for(&[d], 2);
    let shown = Request::List { list: list.clone(), deals, forwards: vec![], windows: vec![] };
    let Ok(Reply::Complaint(c)) = ask(&mut s.fresh(2), &shown) else { panic!("a complaint") };
    assert!(seeds::judge(&pi, ids, &s.hellos[2], &list, &c));
    let later = Hello::make(2, 1, &s.drawn(2, 1), &s.secrets[2], &s.purpose.identities, &pi).unwrap();
    assert!(!seeds::judge(&pi, ids, &later, &list, &c));
    assert!(!seeds::judge(&pi, ids, &s.hellos[2], &s.list(0, 1), &c), "a list that does not name the table");
    assert!(!seeds::judge(&pi, ids, &s.hellos[2], &list[1..].to_vec(), &c), "a list of one dealer");
}

/// Party 3 and the coordinator collect ends on the true proofs of a view with false squares. They then show parties 0
/// and 1 another proof of party 3, whose sum fits the false replies, beside the ends that were made on the true one.
#[test]
fn ends_count_only_beside_the_proofs_on_which_they_were_made() {
    let s = Setup::new();
    let pi = s.purpose.digest();
    let (list, who) = (s.list(0, 1), [0usize, 1, 3]);
    for lie in [true, false] {
        let mut parties = s.parties();
        let accepted = accepts(&s, &mut parties, &list, who).unwrap();
        let shown =
            Request::List { list: list.clone(), deals: s.items(2), forwards: vec![], windows: vec![] };
        ask(&mut parties[2], &shown).unwrap();
        let certificate = s.certify(&list, (0..3).map(|k| (who[k], accepted[k].0.clone())).collect(), 0);
        let o1 = open_window(&window(0, who), &[&accepted[0].1, &accepted[1].1, &accepted[2].1]);
        let o1: Vec<u32> = o1.iter().map(|&x| add(x, lie as u32)).collect();
        let commit = Request::Commit { certificate, opened: o1.clone(), windows: vec![window(1, who)] };
        let (mut commits, mut points) = (Vec::new(), Vec::new());
        for j in 0..4 {
            let Ok(Reply::Commit { sig, points: p }) = ask(&mut parties[j], &commit) else { panic!() };
            commits.push((j, sig.unwrap()));
            points.extend(p);
        }
        let o2 = open_window(&window(1, who), &[&points[0], &points[1], &points[2]]);
        let windows = vec![window(0, who), window(1, who)];
        let (mut proofs, mut ends) = (Vec::new(), Vec::new());
        for j in 0..4 {
            let prove = Request::Prove { opened: o2.clone(), windows: windows.clone() };
            let Ok(Reply::Proof { proof, tags }) = ask(&mut parties[j], &prove) else { panic!() };
            proofs.push((proof, tags));
        }
        let shown =
            |j: usize| -> Vec<_> { who.map(|h| (h, proofs[h].0.clone(), proofs[h].1[j], None)).into() };
        for j in 0..4 {
            let Ok(Reply::Ends { ends: e, tags }) = ask(&mut parties[j], &Request::Ends { proofs: shown(j) })
            else {
                panic!()
            };
            ends.push((e, tags));
        }
        let kd0 = seeds::first_digest(&pi, &seeds::list_digest(&pi, &list));
        let v2 = key::next_view(&key::next_view(&key::first_view(&kd0, 0), &o1), &o2);
        let (ctx, gamma) = engine::gamma(&v2, &windows);
        let (mut power, mut sum) = (Fq16::ONE, Fq16::ZERO);
        for x in o1.iter().chain(&o2) {
            power = power.mul(&gamma);
            sum = sum.add(&power.scale(*x));
        }
        let mut fitted = proofs[3].0.clone();
        fitted.nu = sum.sub(&proofs[0].0.nu).sub(&proofs[1].0.nu);
        assert_eq!(fitted != proofs[3].0, lie);
        let mut bytes = Vec::new();
        fitted.put(&mut bytes);
        let body = Code::new().fixed(&ctx).string(&bytes).bytes;
        let sig = seeds::sign(&s.secrets[3], &s.purpose.identities, &pi, 3, b"proof", &body).unwrap();
        for j in [0usize, 1] {
            let mut proofs = shown(j);
            proofs[2] = (3, fitted.clone(), [0; 32], Some(sig.clone()));
            assert!(matches!(ask(&mut parties[j], &Request::Ends { proofs }), Ok(Reply::Ends { .. })));
            let others = (0..4).filter(|&i| i != j).map(|i| (i, ends[i].0.clone(), ends[i].1[j])).collect();
            let cubes = Request::Cubes { commits: commits[..3].to_vec(), ends: others };
            assert_eq!(ask(&mut parties[j], &cubes).err(), lie.then_some(Abort::Proof));
        }
    }
}

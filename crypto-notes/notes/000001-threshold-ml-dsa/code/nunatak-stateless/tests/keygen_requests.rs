//! Requests that a party refuses for one field alone, and disks that it refuses behind true digests, each beside a twin.
mod by_hand;
mod common;

use by_hand::*;
use nunatak_stateless::keygen::disk::HEAD;
use nunatak_stateless::params::Q;

const WHO: [usize; 3] = [0, 1, 2];

/// The list with the same tables and one false signature, which has the same digest.
fn unsigned(list: &Listed) -> Listed {
    let mut out = list.clone();
    out[1].sig[3] ^= 1;
    out
}

/// A valid hello of party 3 with keys from another seed.
fn hello_of_three(s: &Setup, k: u8) -> Hello {
    Hello::make(3, 0, &[k; 64], &s.secrets[3], &s.purpose.identities, &s.purpose.digest()).unwrap()
}

/// Parties 0, 1 and 2 after a whole run and its last delivery.
fn finished(s: &Setup, list: &Listed) -> (Vec<Party>, Ended) {
    let mut parties = s.parties();
    let e = run(s, &mut parties, list, WHO).unwrap();
    for j in WHO {
        deliver(&mut parties[j], j, &e.finals, &e.given).unwrap();
    }
    (parties, e)
}

/// The bytes of a disk with both digests made anew.
fn digested(mut disk: Vec<u8>) -> Vec<u8> {
    let head = view(b"disk-head", &disk[..HEAD - 64]);
    disk[HEAD - 64..HEAD].copy_from_slice(&head);
    let end = disk.len() - 64;
    let all = view(b"disk", &disk[..end]);
    disk[end..].copy_from_slice(&all);
    disk
}

#[test]
fn a_dealer_refuses_two_hellos_of_one_sender() {
    let s = Setup::new();
    let two = |a: &Hello, b: &Hello| ask(&mut s.fresh(0), &Request::Hellos(vec![a.clone(), b.clone()]));
    assert!(matches!(two(&s.hellos[2], &s.hellos[3]), Ok(Reply::Deal(_))));
    assert_eq!(two(&hello_of_three(&s, 1), &s.hellos[3]), Err(Abort::Order));
}

#[test]
fn a_dealer_serves_no_forged_hello_and_a_party_accepts_no_false_list() {
    let s = Setup::new();
    let mut forged = s.hellos[2].clone();
    forged.keys[0] = s.hellos[3].keys[0].clone();
    for (hello, served) in [(&s.hellos[2], vec![1, 2]), (&forged, vec![1])] {
        let r = Request::Hellos(vec![s.hellos[1].clone(), hello.clone()]);
        let Ok(Reply::Deal(d)) = ask(&mut s.fresh(0), &r) else { panic!("a dealing") };
        assert_eq!(d.items.iter().map(|x| x.to).collect::<Vec<_>>(), served);
    }
    let list = s.list(1, 3);
    let accepted = |list: &Listed| accept(&mut s.fresh(0), 0, list, s.items(0), WHO).is_ok();
    assert!(accepted(&list) && !accepted(&unsigned(&list)) && !accepted(&list[1..].to_vec()));
}

#[test]
fn a_holder_forwards_on_a_valid_list_to_a_valid_hello_among_the_first_four() {
    let s = Setup::new();
    let list = s.list(0, 1);
    let mut p = s.fresh(0);
    accept(&mut p, 0, &list, s.items(0), WHO).unwrap();
    let mut forward = |list: &Listed, hello: &Hello| {
        ask(&mut p, &Request::Forward { list: list.clone(), hello: hello.clone() }).map(|_| ())
    };
    assert_eq!(forward(&unsigned(&list), &s.hellos[3]), Err(Abort::Order));
    let mut forged = s.hellos[2].clone();
    forged.keys = s.hellos[3].keys.clone();
    forged.keys.swap(2, 3);
    assert_eq!(forward(&list, &forged), Err(Abort::Order));
    for k in 1..5 {
        assert_eq!(forward(&list, &hello_of_three(&s, k)), Ok(()));
    }
    assert_eq!(forward(&list, &hello_of_three(&s, 5)), Err(Abort::Order));
    assert_eq!(forward(&list, &hello_of_three(&s, 2)), Ok(()));
    assert_eq!(forward(&list, &s.hellos[2]), Ok(()));
}

#[test]
fn a_window_past_the_last_value_is_refused_before_a_part_is_kept() {
    let s = Setup::new();
    for (hi, kept) in [(VALUES, true), (VALUES + 1, false)] {
        let mut p = s.fresh(0);
        let windows = vec![Window { hi, ..window(0, WHO) }];
        let r = Request::List { list: s.list(0, 1), deals: s.items(0), forwards: vec![], windows };
        assert_eq!(ask(&mut p, &r).is_ok(), kept);
        assert_eq!(p.disk().parts[1].is_some(), kept);
    }
}

#[test]
fn windows_that_overlap_are_refused() {
    let s = Setup::new();
    for (lo, fits) in [(10, true), (11, true), (9, false), (0, false)] {
        let windows = vec![Window { hi: 10, ..window(0, WHO) }, Window { lo, ..window(0, WHO) }];
        let r = Request::List { list: s.list(0, 1), deals: s.items(0), forwards: vec![], windows };
        assert_eq!(ask(&mut s.fresh(0), &r).err(), if fits { None } else { Some(Abort::Malformed) }, "{lo}");
    }
}

#[test]
fn each_step_of_the_check_tests_its_lengths_windows_and_signatures() {
    let s = Setup::new();
    let mut parties = s.parties();
    accepts(&s, &mut parties, &s.list(0, 1), WHO).unwrap();
    let commit = |n| Request::Commit { certificate: None, opened: vec![0; n], windows: vec![] };
    let both = vec![window(0, WHO), window(1, WHO)];
    let prove = |n, windows: &[Window]| Request::Prove { opened: vec![0; n], windows: windows.to_vec() };
    let mut proofs = Vec::new();
    for j in WHO {
        let p = &mut parties[j];
        for n in [VALUES - 1, VALUES + 1] {
            assert_eq!(ask(p, &commit(n)), Err(Abort::Malformed));
        }
        assert!(ask(p, &commit(VALUES)).is_ok());
        for n in [VALUES - 1, VALUES + 1] {
            assert_eq!(ask(p, &prove(n, &both)), Err(Abort::Order));
        }
        assert_eq!(ask(p, &prove(VALUES, &both[..1])), Err(Abort::Order));
        let (Ok(Reply::Proof { proof, tags }), Ok(Reply::ProofSig(sig))) =
            (ask(p, &prove(VALUES, &both)), ask(p, &Request::SignProof))
        else {
            panic!("a proof");
        };
        proofs.push((j, proof, tags[0], sig));
    }
    let shown = |n: usize, sig: Option<&Vec<u8>>| {
        let mut out: Vec<_> = proofs[..n].iter().map(|x| (x.0, x.1.clone(), x.2, None)).collect();
        if let Some(sig) = sig {
            (out[1].2, out[1].3) = ([0; 32], Some(sig.clone()));
        }
        Request::Ends { proofs: out }
    };
    assert_eq!(ask(&mut parties[0], &shown(2, None)), Err(Abort::Order));
    assert!(matches!(ask(&mut parties[0], &shown(3, None)), Ok(Reply::Ends { .. })));
    let Request::Ends { proofs: mut turned } = shown(3, None) else { panic!("ends") };
    turned.swap(1, 2);
    assert_eq!(ask(&mut parties[0], &Request::Ends { proofs: turned }), Err(Abort::Order));
    // Each place is tested, and not the last alone: the first two proofs change places, or the party's own is altered.
    let Request::Ends { proofs: mut turned } = shown(3, None) else { panic!("ends") };
    turned.swap(0, 1);
    assert_eq!(ask(&mut parties[0], &Request::Ends { proofs: turned }), Err(Abort::Order));
    let Request::Ends { proofs: mut altered } = shown(3, None) else { panic!("ends") };
    altered[0].1.nu.0[0] ^= 1;
    assert_eq!(ask(&mut parties[0], &Request::Ends { proofs: altered }), Err(Abort::Order));
    // With no MAC of prover 1, its signature serves, and that of prover 2 on its own proof does not.
    assert!(matches!(ask(&mut parties[0], &shown(3, Some(&proofs[1].3))), Ok(Reply::Ends { .. })));
    assert_eq!(ask(&mut parties[0], &shown(3, Some(&proofs[2].3))), Ok(Reply::Complain(vec![1])));
    // The proof goes with o1.
    let other = Request::Commit { certificate: None, opened: vec![1; VALUES], windows: vec![] };
    assert!(ask(&mut parties[1], &other).is_ok());
    assert_eq!(ask(&mut parties[1], &Request::SignProof), Err(Abort::Order));
    // A view is named for steps of part B alone.
    let at = Request::At { at: [0; 64], request: Box::new(Request::Marks) };
    assert_eq!(ask(&mut parties[0], &at), Err(Abort::Malformed));
    assert!(ask(&mut parties[0], &Request::Marks).is_ok());
}

#[test]
fn key_tags_are_given_among_three_distinct_parties_and_a_repair_needs_a_valid_list() {
    let s = Setup::new();
    let list = s.list(0, 1);
    let (mut parties, e) = finished(&s, &list);
    assert!(matches!(ask(&mut parties[0], &Request::Tags { to: 1, about: 2 }), Ok(Reply::Given(_))));
    for (to, about) in [(0, 2), (1, 0), (1, 1)] {
        assert_eq!(ask(&mut parties[0], &Request::Tags { to, about }), Err(Abort::Order), "{to} {about}");
    }
    assert_eq!(ask(&mut parties[3], &repair(&unsigned(&list), s.items(3), &e)), Err(Abort::Order));
    assert!(matches!(ask(&mut parties[3], &repair(&list, s.items(3), &e)), Ok(Reply::Final { .. })));
}

#[test]
fn a_disk_keeps_two_sets_that_differ_and_refuses_other_forms() {
    let s = Setup::new();
    let (parties, _) = finished(&s, &s.list(0, 1));
    let kd = parties[0].published().unwrap().kd;
    // The givers 1 and 2 of the key tags about party 3, of which the higher one gave another set.
    let mut disk = common::copied(&parties[0]);
    let last = disk.last.as_mut().unwrap();
    last.tags[3][2] = last.tags[3][1].clone();
    last.tags[3][2][0][0] = add(last.tags[3][2][0][0], 1);
    last.sums[3][2] = Some(key::tags_digest(&kd, 0, 3, &key::tag_bytes(&last.tags[3][2])));
    let back = s.restore(0, &disk.encode()).unwrap();
    assert!(back.disk().last.as_ref().unwrap().tags == disk.last.as_ref().unwrap().tags);
    // With no set, the six forms are the bytes before the flag of the end.
    let last = disk.last.as_mut().unwrap();
    (last.tags, last.sums) = (nunatak_stateless::keys::no_key_tags(), [[None; 4]; 4]);
    let bytes = disk.encode().to_vec();
    assert!(s.restore(0, &digested(bytes.clone())).is_ok());
    for (back, form) in [(2, 2), (2, 3), (3, 2)] {
        let mut b = bytes.clone();
        b[bytes.len() - 64 - back] = form;
        assert!(s.restore(0, &digested(b)).is_err(), "{back} {form}");
    }
    let mut longer = bytes.clone();
    longer.push(0);
    longer[bytes.len() - 64] = 0;
    assert!(s.restore(0, &digested(longer)).is_err());
    // The party's number and the note of a loss in the head.
    for (at, fine, bad) in [(68, 3, 4), (70, 1, 2)] {
        let mut b = bytes.clone();
        b[at] = fine;
        assert!(Disk::head(&digested(b.clone())).is_ok());
        b[at] = bad;
        assert!(Disk::head(&digested(b)).is_err());
    }
}

#[test]
fn a_key_is_shown_only_under_a_purpose_with_distinct_identities() {
    let s = Setup::new();
    let (parties, _) = finished(&s, &s.list(0, 1));
    let mut key = parties[0].published().unwrap();
    let body = key::final_body(&key.kd, &key.rho, &key.t);
    for signer in [1, 0] {
        let mut purpose = s.purpose.clone();
        purpose.identities[1] = s.purpose.identities[signer].clone();
        let sign = |j, k: usize| {
            (
                j,
                seeds::sign(&s.secrets[k], &purpose.identities, &purpose.digest(), j, b"final", &body)
                    .unwrap(),
            )
        };
        key.finals = vec![sign(0, 0), sign(1, signer)];
        assert_eq!(key.proved(&purpose).is_some(), signer == 1);
    }
}

#[test]
fn a_key_is_shown_only_with_1536_values_of_t_below_q() {
    let s = Setup::new();
    let (parties, _) = finished(&s, &s.list(0, 1));
    for (n, x) in [(1535, 0), (1536, Q - 1), (1536, Q), (1537, 0)] {
        let mut key = parties[0].published().unwrap();
        key.t.resize(n, 0);
        key.t[9] = x;
        let body = key::final_body(&key.kd, &key.rho, &key.t);
        let sign = |j: usize| {
            (
                j,
                seeds::sign(&s.secrets[j], &s.purpose.identities, &s.purpose.digest(), j, b"final", &body)
                    .unwrap(),
            )
        };
        key.finals = vec![sign(0), sign(1), sign(2)];
        assert_eq!(key.ready(&s.purpose).is_some(), n == 1536 && x < Q);
        assert_eq!(Published::decode(&key.encode()).is_ok(), n <= 1536 && x < Q);
    }
}

#[test]
fn each_step_under_a_named_view_needs_the_view_of_the_party() {
    let s = Setup::new();
    let list = s.list(0, 1);
    let mut parties = s.parties();
    let accepted = accepts(&s, &mut parties, &list, WHO).unwrap();
    let c = to_cubes(&s, &mut parties, &list, WHO, &accepted).unwrap();
    let t = to_key(&mut parties, WHO, &c).unwrap();
    let pi = s.purpose.digest();
    let v0 = key::first_view(&seeds::first_digest(&pi, &seeds::list_digest(&pi, &list)), 0);
    let v1 = key::next_view(&v0, &c.replies[0]);
    let v2 = key::next_view(&v1, &c.replies[1]);
    let v3 = key::next_view(&v2, &interpolate(&[0, 1], &[&c.vectors[0].0, &c.vectors[1].0], 0));
    let windows = vec![window(0, WHO), window(1, WHO)];
    let steps = [
        (v3, Request::Final { vector: (1, t[1].0.clone()), tags: tags_for(&t, WHO, 0) }),
        (v2, Request::Key { vector: (1, c.vectors[1].0.clone()), tags: tags_for(&c.vectors, WHO, 0) }),
        (engine::gamma(&v2, &windows).0, Request::SignProof),
        (v1, Request::Prove { opened: c.replies[1].clone(), windows }),
        (v0, Request::Commit { certificate: None, opened: c.replies[0].clone(), windows: vec![] }),
    ];
    for (at, step) in steps {
        let mut other = at;
        other[63] ^= 1;
        let named = |at| Request::At { at, request: Box::new(step.clone()) };
        assert_eq!(ask(&mut parties[0], &named(other)), Err(Abort::Order));
        assert!(ask(&mut parties[0], &named(at)).is_ok());
    }
}

/// A proof on other windows drops the proofs and ends of the earlier ones, so the check waits for new ends.
#[test]
fn a_new_proof_drops_the_ends_before_it() {
    let s = Setup::new();
    let list = s.list(0, 1);
    let mut parties = s.parties();
    let accepted = accepts(&s, &mut parties, &list, WHO).unwrap();
    let c = to_cubes(&s, &mut parties, &list, WHO, &accepted).unwrap();
    let cubes = Request::Cubes { commits: c.commits.clone(), ends: vec![] };
    assert_eq!(ask(&mut parties[0], &cubes).err(), Some(Abort::Proof));
    let windows = vec![window(0, WHO), window(1, [0, 1, 3])];
    assert!(ask(&mut parties[0], &Request::Prove { opened: c.replies[1].clone(), windows }).is_ok());
    assert_eq!(ask(&mut parties[0], &cubes).err(), Some(Abort::Order));
}

#[test]
fn a_party_that_ends_again_keeps_its_final_state() {
    let s = Setup::new();
    let list = s.list(0, 1);
    let (mut parties, mut e) = finished(&s, &list);
    e.commits.reverse();
    let (disk, stored) = (parties[0].disk().encode(), parties[0].stored());
    assert!(matches!(ask(&mut parties[0], &repair(&list, vec![], &e)), Ok(Reply::Final { .. })));
    assert!(stored.is_some() && parties[0].stored() == stored && parties[0].disk().encode() == disk);
}

#[test]
fn no_mac_is_made_for_a_peer_whose_part_is_missing() {
    let s = Setup::new();
    let list = s.list(0, 1);
    for held in [true, false] {
        let mut parties = s.parties();
        let items = |j| s.items(j).into_iter().filter(|x| held || x.0.from != 3).collect();
        let accepted: Vec<_> =
            WHO.iter().map(|&j| accept(&mut parties[j], j, &list, items(j), WHO).unwrap()).collect();
        let c = to_cubes(&s, &mut parties, &list, WHO, &accepted).unwrap();
        let windows = vec![window(0, WHO), window(1, WHO)];
        let (mut shown, mut made) = (Vec::new(), vec![c.vectors[0].1[3]]);
        for j in WHO {
            let r = Request::Prove { opened: c.replies[1].clone(), windows: windows.clone() };
            let Ok(Reply::Proof { proof, tags }) = ask(&mut parties[j], &r) else { panic!("a proof") };
            shown.push((j, proof, tags[0], None));
            made.push(tags[3]);
        }
        let Ok(Reply::Ends { tags, .. }) = ask(&mut parties[0], &Request::Ends { proofs: shown }) else {
            panic!("ends")
        };
        made.push(tags[3]);
        assert!(made.iter().all(|t| (*t != [0; 32]) == held));
    }
}

#[test]
fn a_set_or_hash_counts_for_the_giver_that_it_names_and_replaces_nothing() {
    let s = Setup::new();
    let list = s.list(0, 1);
    let mut parties = s.parties();
    let e = run(&s, &mut parties, &list, WHO).unwrap();
    let disk = parties[0].disk().encode();
    let k = deliver(&mut parties[0], 0, &e.finals, &e.given).unwrap();
    // Parties 1 and 2 give the key tags about party 3.
    let (truth, lie) = (k.key_tags[3][1].clone(), vec![[5; 9]; 2816]);
    let give = |key: usize, name, about, full, tags: &[[u32; 9]]| {
        key::give_one(&k.pair[key], &k.kd, name, 0, about, full, tags)
    };
    let held = |given: &[Given]| {
        let back = deliver(&mut s.restore(0, &disk).unwrap(), 0, &e.finals, given).unwrap();
        [1, 2].map(|g| back.key_tags[3][g].first().copied())
    };
    let (t, l) = (Some(truth[0]), Some(lie[0]));
    assert_eq!(held(&[give(1, 1, 3, true, &lie)]), [l, None]);
    assert_eq!(held(&[give(1, 2, 3, true, &lie)]), [None, None]);
    assert_eq!(held(&[give(1, 1, 2, true, &lie)]), [None, None]);
    assert_eq!(held(&[give(2, 2, 3, true, &truth), give(1, 1, 3, false, &truth)]), [t, t]);
    assert_eq!(held(&[give(2, 2, 3, true, &truth), give(1, 2, 3, false, &truth)]), [None, t]);
    let both = [give(2, 2, 3, true, &truth), give(1, 1, 3, true, &lie), give(1, 1, 3, false, &truth)];
    assert_eq!(held(&both), [l, t]);
    assert_eq!(held(&[give(1, 1, 3, true, &lie), give(1, 1, 3, true, &truth)]), [l, None]);
}

#[test]
fn written_commits_stay_and_the_end_comes_with_the_delivery_alone() {
    let s = Setup::new();
    let list = s.list(0, 1);
    let mut parties = s.parties();
    // An unfinished party takes no part for a pairing.
    assert_eq!(ask(&mut parties[0], &pairing(s.items(0).remove(0))), Err(Abort::Order));
    assert!(parties[0].disk().parts[1].is_none());
    let e = run(&s, &mut parties, &list, WHO).unwrap();
    let disk = parties[0].disk().encode();
    let again = run(&s, &mut parties, &list, [0, 1, 3]).unwrap();
    assert!(again.commits != e.commits && parties[0].disk().encode() == disk);
    assert!(s.restart(0, &parties[0]).stored().is_none());
    deliver(&mut parties[0], 0, &e.finals, &e.given).unwrap();
    assert!(s.restart(0, &parties[0]).stored().is_some());
}

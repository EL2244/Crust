//! Part B of key generation: the gates before an opening (proofs/stateless-keygen.md, sections 6 and 7). Unless a play
//! names a corrupt party, all four are honest, and the coordinator lies.
use attacks_stateless::algebra::{forges, polys, s1_from_s2, solve};
use attacks_stateless::committee::Committee;
use attacks_stateless::steps::*;
use attacks_stateless::{meanwhile, report, roomy};
use mldsa::ring::{add, centre, from_signed, mul, sub};
use nunatak_stateless::Abort;
use nunatak_stateless::bytes::Code;
use nunatak_stateless::engine::{self, END_VALUES, Proof, Window, interpolate, point};
use nunatak_stateless::extension::Fq16;
use nunatak_stateless::keygen::key::{self, COEFFS, SPREAD, VALUES, inverse};
use nunatak_stateless::keygen::seeds::{self, Listed};
use nunatak_stateless::keygen::wire::{Reply, Request, Signatures};
use nunatak_stateless::keygen::{Published, ending};
use nunatak_stateless::oracle::{Key, RULES, View, mac};
use nunatak_stateless::tags;

const WHO: [usize; 3] = [0, 1, 2];
const ZEROS: Key = [0; 32];

/// A committee of honest parties under a coordinator that lies, after steps 1 and 2, with the list of dealers 0 and 1.
fn start(task: &str) -> (Committee, PartA, Listed) {
    let mut c = Committee::new(task, None, true);
    let a = PartA::of(&mut c);
    let list = a.list(&[0, 1]);
    (c, a, list)
}

/// The view after o1 and o2.
fn second_view(c: &Committee, list: &Listed, o1: &[u32], o2: &[u32]) -> View {
    key::next_view(&key::next_view(&key::first_view(&kd0(c, list), 0), o1), o2)
}

/// Lets the parties finish on the true replies, and takes a from the values a^3 + delta a that opened before.
fn finish_and_read(
    c: &mut Committee,
    a: &PartA,
    list: &Listed,
    opened: &[u32],
    delta: &[u32],
) -> Result<String, Refused> {
    let end = run(c, a, list, WHO)?;
    let values: Vec<u32> =
        (0..VALUES).map(|i| mul(sub(opened[i], end.replies[2][i]), inverse(delta[i]))).collect();
    Ok(forgery(end.ready(c), key_of(&values)))
}

/// The coordinator shows o1 + delta, runs both rounds of the check on it, and asks for the cubes. With delta zero the
/// same requests pass, and leave nothing to read.
fn false_squares(delta: u32) -> Result<String, Refused> {
    let (mut c, a, list) = start("false squares");
    let (accepts, o1) = squares(&mut c, &a, &list, WHO)?;
    let (certificate, delta) = (c.certify(&list, &accepts), vec![delta; VALUES]);
    let (commits, o2) = cubes(&mut c, &certificate, &plus(&o1, &delta), WHO)?;
    let ends = check(&mut c, &o2, WHO)?;
    let opened = each(&mut c, &[0, 1], |c, p| open_cubes(c, p, &commits, &ends))?;
    finish_and_read(&mut c, &a, &list, &at_zero(&opened), &delta)
}

#[test]
fn cubes_on_false_squares() {
    roomy(|| {
        report(
            "false squares, then the cubes",
            &outcome(false_squares(1)),
            "party 0 answers Cubes with Proof",
        );
        report("true squares, then the cubes", &outcome(false_squares(0)), "forgery false");
    })
}

/// A change of o1 with no zero place, whose weighted sum under gamma is zero.
fn kernel(gamma: &Fq16) -> Vec<u32> {
    let next = |p: &Fq16| Some(p.mul(gamma));
    let powers: Vec<Fq16> = std::iter::successors(Some(*gamma), next).take(VALUES).collect();
    let mut delta = vec![1; VALUES];
    let rest = powers[16..].iter().fold(Fq16::ZERO, |sum, p| sum.sub(p));
    let row = |r: usize| (0..16).map(|i| powers[i].0[r]).chain([rest.0[r]]).collect();
    delta[..16].copy_from_slice(&solve((0..16).map(row).collect(), 16).expect("gamma spans the field"));
    assert!(!delta.contains(&0));
    delta
}

/// After the cubes have opened, or after the end, the coordinator shows o1 + delta, takes o2' from the new points, and
/// asks for the cubes again on the ends of the check that passed. The parties open o2 plus
/// the mask of the cubes under the new view.
fn second_commit(in_kernel: bool, after_the_end: bool) -> Result<String, Refused> {
    let (mut c, a, list) = start("a second commit");
    let first = to_cubes(&mut c, &a, &list, WHO)?;
    if after_the_end {
        to_end(&mut c, &first, &WHO)?;
    }
    let [o1, o2] = &first.replies;
    let windows = [window(&c, 0, WHO), window(&c, 1, WHO)];
    let gamma = engine::gamma(&second_view(&c, &list, o1, o2), &windows).1;
    let delta = if in_kernel { kernel(&gamma) } else { vec![1; VALUES] };
    let (_, moved) = cubes(&mut c, &None, &plus(o1, &delta), WHO)?;
    let again = each(&mut c, &[0, 1], |c, p| open_cubes(c, p, &first.commits, &first.ends))?;
    finish_and_read(&mut c, &a, &list, &plus(&less(&at_zero(&again), o2), &moved), &delta)
}

/// A short secret of the adversary's own.
fn own_secret() -> Vec<u32> {
    (0..COEFFS).map(|i| from_signed((i * i % 9) as i32 - 4)).collect()
}

/// After t has opened, the coordinator moves o1 at the first trit of each value of s2, so that the parties' shares
/// give t* = A s1* + s2* for its own secret, and asks for step 10 again.
fn own_key(moved: bool) -> Result<String, Refused> {
    let (mut c, a, list) = start("a key of the coordinator");
    let mut run = to_cubes(&mut c, &a, &list, WHO)?;
    let t = at_zero(&each(&mut c, &WHO, |c, p| open_t(c, p, &run.cubes))?);
    let o3 = at_zero(&run.cubes);
    let (f, mine) = (key::factors(&o3[..VALUES]).expect("factors"), own_secret());
    let target = key::t_of(&key::rho_of(&o3[VALUES..]), &mine).expect("a matrix");
    for i in (0..t.len()).filter(|_| moved) {
        let (o1, step) = (&mut run.replies[0][f.places[1280 + i]], inverse(mul(3, f.beta[1280 + i])));
        *o1 = add(*o1, mul(sub(target[i], t[i]), step));
    }
    cubes(&mut c, &None, &run.replies[0], WHO)?;
    let end = to_end(&mut c, &run, &WHO)?;
    Ok(format!("final signatures {}, {}", end.finals.len(), forgery(end.ready(&c), Some(mine))))
}

#[test]
fn a_second_commit_on_another_o1() {
    roomy(|| {
        let (cubes, key) = ("party 0 answers Cubes with Order", "party 0 answers Key with Order");
        report("o1 moved in the kernel of gamma", &outcome(second_commit(true, false)), cubes);
        report("the same after the end", &outcome(second_commit(true, true)), cubes);
        report("o1 moved outside the kernel", &outcome(second_commit(false, false)), cubes);
        report("o1 moved to a key of the coordinator", &outcome(own_key(true)), key);
        report("o1 shown again as it was", &outcome(own_key(false)), "final signatures 3, forgery false");
    })
}

/// The check at party v on false replies, with proofs and ends in the names of parties 2 and 3 under MACs with the
/// key of zeros. The sums meet, and the ends lie on lines through v's own that meet F G = S at each prover.
fn forged_check(
    c: &mut Committee,
    v: usize,
    view: &View,
    replies: [&[u32]; 2],
    commits: &Signatures,
) -> Result<Tagged, Refused> {
    let provers = [v, 2, 3];
    let windows: Vec<Window> = vec![window(c, 0, provers), window(c, 1, provers)];
    let (ctx, gamma) = engine::gamma(view, &windows);
    let own = match c.ask(v, &Request::Prove { opened: replies[1].to_vec(), windows }) {
        Ok(Reply::Proof { proof, .. }) => proof,
        other => return Err(refused("Prove", v, other)),
    };
    let (mut power, mut sum) = (Fq16::ONE, Fq16::ZERO);
    for &x in replies.concat().iter() {
        power = power.mul(&gamma);
        sum = sum.add(&power.scale(x));
    }
    let made_up = |nu| Proof { nu, rounds: vec![Fq16::ZERO; own.rounds.len()] };
    let proofs = [own.clone(), made_up(sum.sub(&own.nu)), made_up(Fq16::ZERO)];
    let shown = (0..3).map(|k| {
        let mut bytes = Vec::new();
        proofs[k].put(&mut bytes);
        let route = Code::new().fixed(&ctx).number(provers[k] as u32).number(v as u32);
        (provers[k], proofs[k].clone(), mac(&ZEROS, b"proof", &route.string(&bytes).bytes), None)
    });
    let mine = match c.ask(v, &Request::Ends { proofs: shown.collect() }) {
        Ok(Reply::Ends { ends, .. }) => ends,
        other => return Err(refused("Ends", v, other)),
    };
    let digest = engine::digest(&ctx, &provers, &proofs);
    let ends = [2, 3].map(|i| {
        let mut e = mine.clone();
        for k in [1, 2] {
            let at = END_VALUES * k;
            let product =
                Fq16::from_values(&mine[at..at + 16]).mul(&Fq16::from_values(&mine[at + 16..at + 32]));
            let line = interpolate(&[v, provers[k]], &[&mine[at + 32..at + 48], &product.0], point(i));
            e[at + 32..at + 48].copy_from_slice(&line);
        }
        let route = Code::new().fixed(&ctx).fixed(&digest).number(i as u32).number(v as u32);
        let tag = mac(&ZEROS, b"ends", &route.fixed(&key::values_digest(&e)).bytes);
        (i, e, tag)
    });
    vector(c, v, "Cubes", &Request::Cubes { commits: commits.clone(), ends: ends.to_vec() })
}

/// The listed dealers 0 and 1 get no item of parties 2 and 3 if withheld is true, and so lack their parts. The
/// coordinator shows o1 + 1 and forges the check at both.
fn check_under_zeros(withheld: bool) -> Result<String, Refused> {
    let (mut c, a, list) = start("a check under zeros");
    let w = window(&c, 0, WHO);
    let deals = |j: usize| a.items(j).into_iter().filter(|d| !withheld || j > 1 || d.0.from < 2).collect();
    let accepted = each(&mut c, &WHO, |c, p| accept(c, p, &list, deals(p), w))?;
    let o1 = engine::open_window(&w, &[&accepted[0].1, &accepted[1].1, &accepted[2].1]);
    let (o1, delta) = (plus(&o1, &[1; VALUES]), [1; VALUES]);
    let certificate = c.certify(&list, &accepted.into_iter().map(|x| x.0).collect());
    let (commits, o2) = cubes(&mut c, &certificate, &o1, WHO)?;
    let view = second_view(&c, &list, &o1, &o2);
    let opened = each(&mut c, &[0, 1], |c, v| forged_check(c, v, &view, [&o1, &o2], &commits))?;
    finish_and_read(&mut c, &a, &list, &at_zero(&opened), &delta)
}

/// The s1 part of a piece from its key tags, for a party that holds the prover's seed and so chi and the masks.
fn piece_from_tags(seed: &Key, kd: &View, verifier: usize, u: &[tags::Tag]) -> Option<Vec<u32>> {
    let (chi, masks) = tags::lasting(seed, kd, RULES, verifier);
    let mut piece = Vec::new();
    for p in 0..5 {
        let unit = |m: usize| (0..256).map(|j| if j == m { 8 } else { 0 }).collect::<Vec<u32>>();
        let first: Vec<u32> = (0..256).map(|m| tags::poly_tag(&chi, p, &unit(m))[0]).collect();
        let factor = |k: usize, j: usize| if j + k < 256 { first[j + k] } else { sub(0, first[j + k - 256]) };
        let right = |k: usize| sub(u[256 * p + k][0], masks[256 * p + k][0]);
        let row = |k: usize| (0..256).map(|j| factor(k, j)).chain([right(k)]).collect();
        piece.extend(solve((0..256).map(row).collect(), 256)?);
    }
    Some(piece)
}

/// The coordinator is honest and party 3 is corrupt, follows all steps and reads the network. No message of party 2
/// arrives if late is true. Party 3 tries the key of zeros on each set of key tags for party 2 about itself.
fn key_tags_of_a_late_party(late: bool) -> String {
    let mut c = Committee::new("key tags under zeros", Some(3), false);
    let (me, a) = (c.insider(), PartA::of(&mut c));
    let (mut coordinator, mut wire) = (c.first(0), Wire::default());
    let mut net =
        |c: &mut Committee, p, m: &[u8]| if late && p == 2 { Err(Abort::Link) } else { wire.carry(c, p, m) };
    coordinator.settle(&mut c, &mut net, 0);
    let Ok(Reply::Marks { last: Some((list, replies, _)), .. }) = c.ask(3, &Request::Marks) else {
        panic!("no end")
    };
    let published = coordinator.coordinator.published().expect("final signatures");
    let (kd, first) = (published.kd, kd0(&c, &list));
    let held = seeds::set_seeds(&first, &list, 3, &me.bytes(&list, &a.items(3), &[]));
    let f = key::factors(&replies[2][..VALUES]).expect("factors");
    let pieces = key::pieces(&held, 3, &key::first_view(&first, 0), &replies[0], &f);
    let zeros = key::signing_key(&ZEROS, &kd, b"signing-pair");
    let (mut sent, mut s) = (0, None);
    for (_, _, reply) in &wire.0 {
        let Some(Reply::Final { given, .. }) = reply else { continue };
        for g in given.iter().filter(|g| (g.to, g.about, g.full) == (2, 3, true)) {
            sent += 1;
            let set = key::open_given(&zeros, &kd, 2, g).and_then(|body| key::read_key_tags(&body));
            let seed = key::signing_key(&held[2], &kd, b"signing-seed");
            let hidden = set.and_then(|u| piece_from_tags(&seed, &kd, 3, &u));
            s = s.or(hidden.map(|x| pieces[..3].iter().fold(x, |sum, piece| plus(&sum, piece))));
        }
    }
    format!("sets sent {sent}, {}", forgery(published.ready(&c.purpose), s))
}

#[test]
fn a_missing_part() {
    roomy(|| {
        let complaint = "party 0 answers Ends with Complain";
        report("a forged check, items withheld", &outcome(check_under_zeros(true)), complaint);
        report("a forged check, all items handed on", &outcome(check_under_zeros(false)), complaint);
        report("key tags of a late party", &key_tags_of_a_late_party(true), "sets sent 0, forgery false");
        report("key tags with nobody late", &key_tags_of_a_late_party(false), "sets sent 1, forgery false");
    })
}

/// After a true check, the request with o1 + 1 reaches parties 0 and 1 before the request for the cubes, or while
/// they are at work on it. All parties are then asked for their points on o1 + 1.
fn change_of_view(before: bool) -> Result<String, Refused> {
    let (mut c, a, list) = start("a change of view");
    let (accepts, o1) = squares(&mut c, &a, &list, WHO)?;
    let certificate = c.certify(&list, &accepts);
    let (commits, o2) = cubes(&mut c, &certificate, &o1, WHO)?;
    let ends = check(&mut c, &o2, WHO)?;
    let (delta, moved) = ([1; VALUES], plus(&o1, &[1; VALUES]));
    let change = Request::Commit { certificate: None, opened: moved.clone(), windows: Vec::new() };
    let opened = each(&mut c, &[0, 1], |c, p| {
        match before {
            true => drop(c.ask(p, &change)),
            false => meanwhile::post(&change.encode()),
        }
        open_cubes(c, p, &commits, &ends)
    })?;
    let (_, other) = cubes(&mut c, &None, &moved, WHO)?;
    finish_and_read(&mut c, &a, &list, &plus(&less(&at_zero(&opened), &o2), &other), &delta)
}

#[test]
fn a_change_of_view_races_the_check() {
    roomy(|| {
        report("another o1 during step 9", &outcome(change_of_view(false)), "forgery false");
        report(
            "another o1 before step 9",
            &outcome(change_of_view(true)),
            "party 0 answers Cubes with Order",
        );
    })
}

/// The coordinator adds a root for each cube to the request of step 10. For the trits of s2 it takes the true root
/// times each of the two other cube roots of one in turn if turned is true, and reads how t moves.
fn roots_in_the_request(turned: bool) -> Result<String, Refused> {
    let (mut c, a, list) = start("roots in the request");
    let run = to_cubes(&mut c, &a, &list, WHO)?;
    let f = key::factors(&at_zero(&run.cubes)[..VALUES]).expect("factors");
    let zeta = mul(sub(SPREAD, 1), inverse(2));
    let turns = [zeta, mul(zeta, zeta)];
    let mut moved = Vec::new();
    for turn in turns {
        let by = |k: usize| if turned && k % COEFFS >= 1280 { turn } else { 1 };
        let root = |k: usize| mul(inverse(mul(f.alpha[k], SPREAD)), by(k));
        let roots: Vec<u32> = (0..2 * COEFFS).map(root).collect();
        let points = each(&mut c, &[0, 1], |c, p| {
            let ((other, values), tags) = shown(p, &run.cubes);
            vector(c, p, "Key", &Request::Key { vector: (other, [values, roots.clone()].concat()), tags })
        })?;
        moved.push(at_zero(&points));
    }
    let end = to_end(&mut c, &run, &WHO)?;
    let (t, ready) = (&end.replies[3], end.ready(&c));
    // The trit of a / u = w is (w - w^2) / SPREAD, and the root u r gives the trit of w / r.
    let trit = |w: u32| mul(sub(w, mul(w, w)), inverse(SPREAD));
    let value = |w: [u32; 2], r: u32| add(mul(3, trit(mul(w[0], inverse(r)))), trit(mul(w[1], inverse(r))));
    let all: Vec<[u32; 2]> = (0..9).map(|x| [x / 3, x % 3].map(|e| [1, turns[0], turns[1]][e])).collect();
    let (mut most, mut s2) = ([0; 2], Vec::new());
    for i in 0..t.len() {
        let mut left = all.clone();
        for k in 0..2 {
            let sent = if turned { turns[k] } else { 1 };
            left.retain(|&w| sub(value(w, sent), value(w, 1)) == sub(moved[k][i], t[i]));
            most[k] = most[k].max(left.len());
        }
        s2.push(left.first().map_or(0, |&w| value(w, 1)));
    }
    let low: Vec<i32> = t.iter().map(|&x| 4096 - (4096 + 8192 - (x % 8192) as i32) % 8192).collect();
    let s1 = s1_from_s2(ready.as_ref().expect("a key"), &low, &polys(&s2)).map(|s1| s1.concat());
    Ok(format!(
        "of 9 values, at most {} left after one root and {} after two, {}",
        most[0],
        most[1],
        forgery(ready, s1)
    ))
}

#[test]
fn roots_from_a_request() {
    roomy(|| {
        let refused = "party 0 answers Key with Malformed";
        report("other roots in the request", &outcome(roots_in_the_request(true)), refused);
        report("the true roots in the request", &outcome(roots_in_the_request(false)), refused);
    })
}

/// Parties 0 and 1 end with the corrupt party 3, and late party 2 is repaired. If false_replies is true, the request
/// holds another o1 and the t of party 3's own secret, under party 3's final signature alone.
fn repair(false_replies: bool) -> Result<String, Refused> {
    let mut c = Committee::new("a repair", Some(3), true);
    let (me, a) = (c.insider(), PartA::of(&mut c));
    let list = a.list(&[0, 1]);
    let mut end = run(&mut c, &a, &list, [0, 1, 3])?;
    let (true_repair, mine) = (end.repair(a.items(2), Vec::new()), own_secret());
    if false_replies {
        end.replies[0][0] = add(end.replies[0][0], 1);
        end.replies[3] = key::t_of(&end.published(&c).rho, &mine).expect("a matrix");
        let body = ending(&c.pi, &seeds::list_digest(&c.pi, &list), &end.replies).expect("four replies").1;
        end.finals = vec![(3, me.sign(b"final", &body))];
    }
    match c.ask(2, &end.repair(a.items(2), Vec::new())) {
        Ok(Reply::Final { sig, .. }) => end.finals.push((2, sig)),
        other => return Err(refused("Repair", 2, other)),
    }
    let proved = Published::proved(&end.published(&c), &c.purpose);
    let forged = proved.is_some_and(|pk| forges(&pk, &polys(&mine[..1280])));
    let again = matches!(c.ask(2, &true_repair), Ok(Reply::Final { .. }));
    let (disk, first) = (c.judge_disk(2), kd0(&c, &list));
    let (bytes, replies) =
        (&disk.committed.as_ref().expect("commits").bytes, &disk.last.as_ref().expect("an end").replies);
    let f = key::factors(&replies[2][..VALUES]).expect("factors");
    let held = seeds::set_seeds(&first, &list, 2, bytes);
    let share = key::pieces(&held, 2, &key::first_view(&first, 0), &replies[0], &f);
    let truth = [c.judge_keys(1), c.judge_keys(0)].map(|k| k.expect("keys"));
    let s = plus(&plus(&share[0], &share[1]), &plus(&share[3], &truth[0].pieces[2]));
    let false_share =
        share[0] != truth[0].pieces[0] || share[1] != truth[1].pieces[1] || share[3] != truth[0].pieces[3];
    let long = s.iter().filter(|&&x| centre(x).abs() > 4).count();
    Ok(format!(
        "false share {false_share}, long values in the sum {long}, takes the true repair {again}, \
         forgery under a key with two final signatures {forged}"
    ))
}

#[test]
fn a_repair_on_false_replies() {
    roomy(|| {
        let whole = "false share false, long values in the sum 0, takes the true repair true, \
                     forgery under a key with two final signatures false";
        report("a repair on false replies", &outcome(repair(true)), "party 2 answers Repair with Order");
        report("a repair on true replies", &outcome(repair(false)), whole);
    })
}

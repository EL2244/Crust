//! The level of a key (specification, section 9), in setting A at 2 of 5. Where a tag reads another key K' than the
//! products do, the lock of a corrupt holder gives 11 equations on s1 in each attempt, so 117 attempts fix s1 by
//! elimination alone. Party 0 and the coordinator are corrupt in the first two plays, and nobody in the third. Key
//! generation, hand-off and signing are real, and batches are dealt. Each party tests the committee alike, and honest
//! senders are asked first, so that the refusal of a request is theirs.
use attacks_gyre_helped::algebra::{from_transform, lock_rows, mix, solve};
use attacks_gyre_helped::dealer::round;
use attacks_gyre_helped::judge::{key, report};
use attacks_gyre_helped::lock::{APPROVED, less, read};
use attacks_gyre_helped::run::keygen;
use attacks_gyre_helped::world::{Keys, hand_off, request};
use gyre_helped::field::mul;
use gyre_helped::finish::Session;
use gyre_helped::hand_off::pack_digits;
use gyre_helped::key::{N1, inner, vector};
use gyre_helped::keygen::Committee;
use gyre_helped::pack::{lane, point, weights};
use gyre_helped::sign::formatted;
use gyre_helped::wire::Abort;
use harness::Meter;
use harness::seed::Seeds;
use harness::stock::assert_verifies;

/// One lane, on a key of level 3. The coordinator names a level and senders. Four senders are too few for the degree
/// of the tags. It gives the equations that party 0 reads from its locks, and the public key.
fn equations(named: &[u32], level: usize, attempts: usize) -> Result<(Vec<Vec<u32>>, Vec<u8>), Abort> {
    let keys = Keys::generate(&Committee::setting_a(5, 2, 1, 3).unwrap(), "level");
    let public = &keys.public;
    let mut batch = keys.dealt_batch("level", attempts);
    // The corrupt party's own state: both of its keys, and its points of each group.
    let (holder, helper) = (&keys.holders[0], &keys.helpers[0]);
    let own: Vec<_> = batch.groups[0].iter().map(|g| vector(&pack_digits(&g.e), &g.xi, &g.x)).collect();
    let (mut senders, mut signers) = (keys.senders(&mut batch), keys.signers());
    // K_0 at three lanes and the own point fix the level polynomial, of degree 3. V0 has degree 1, so the lane and
    // the own point fix it, and the tag is <K', V0> plus <K'', own points>.
    let places: Vec<u32> = named.iter().map(|&a| point(a as usize)).collect();
    let known = [holder.k().to_vec(), holder.k().to_vec(), holder.k().to_vec(), helper.k()[0].clone()];
    let to_places = weights(&[lane(0), lane(1), lane(2), point(0)], &places);
    let points: Vec<_> = to_places.iter().map(|w| mix(w, &known)).collect();
    let (at_lane, line) = (&weights(&places, &[lane(0)])[0], weights(&[lane(0), point(0)], &places));
    let part =
        |i: usize| mix(&Vec::from_iter((0..places.len()).map(|q| mul(at_lane[q], line[q][i]))), &points);
    let (gap, beside) = (less(&part(0), holder.k()), part(1));
    let mut rows = Vec::new();
    for g in 0..attempts {
        let request = request(&mut signers, g as u32, &[0, 1], level, named);
        let handed = hand_off(public, &batch, &mut senders, &mut signers, &request)?;
        let got = read(public, &handed, (0, 0), &mut signers, holder)?;
        // The excess is <K' - K, V0> + <K'', own points>, with V0 = seen - c * Sigma.
        let y = inner(&gap, &got.seen).plus(inner(&beside, &own[g])).minus(got.excess);
        rows.extend(lock_rows(public, &gap, &got.c_hat, y));
    }
    Ok((rows, public.pk().clone()))
}

fn verdict(rows: Vec<Vec<u32>>, pk: &[u8]) -> String {
    if rows.iter().flatten().all(|&v| v == 0) {
        return "all equations read 0 = 0".into();
    }
    match solve(rows, N1) {
        None => "the equations do not fix s1".into(),
        Some(hat) => key(pk, &from_transform(&hat.concat())).into(),
    }
}

fn play(named: &[u32], level: usize, attempts: usize) -> String {
    match equations(named, level, attempts) {
        Err(e) => format!("refused ({e:?})"),
        Ok((rows, pk)) => verdict(rows, &pk),
    }
}

#[test]
fn a_lower_level_from_the_request() {
    let refused = "refused (Rule)";
    report("level 1 and four senders, 117 attempts", &play(&[1, 2, 3, 0], 1, 117), refused);
    report("level 1 and five senders, 2 attempts", &play(&[1, 2, 3, 4, 0], 1, 2), refused);
    report("level 3 and four senders, 2 attempts", &play(&[1, 2, 3, 0], 3, 2), refused);
    report("level 3 and five senders, 2 attempts", &play(&[1, 2, 3, 4, 0], 3, 2), "all equations read 0 = 0");
}

/// Key generation for two lanes at the given level, or its refusal in words.
fn two_lanes(level: usize) -> Result<Keys, String> {
    let c = Committee { level, ..Committee::setting_a(5, 2, 2, 2).unwrap() };
    let run = keygen(&mut Meter::new(5), &c, Seeds::Fixed("two lanes"));
    let mut parties = run.map_err(|e| format!("key generation is refused ({e})"))?;
    let holders = parties.iter_mut().filter_map(|p| p.holder_key()).collect();
    let helpers = parties.iter_mut().filter_map(|p| p.helper_key()).collect();
    Ok(Keys { public: parties[0].take_public().unwrap(), holders, helpers })
}

/// All dealings are honest. The level polynomial of K_0 equals K_0 at its first lanes alone. These lanes and the point
/// of party 0 fix it, and so the K' that the tag reads in lane s.
fn below(level: usize, s: usize, attempts: usize) -> Result<String, String> {
    let keys = two_lanes(level)?;
    let (public, mut batch) = (&keys.public, keys.dealt_batch("two lanes", attempts));
    let (holder, helper) = (&keys.holders[0], &keys.helpers[0]);
    let (mut senders, mut signers) = (keys.senders(&mut batch), keys.signers());
    let nodes: Vec<u32> = (0..level).map(lane).chain([point(0)]).collect();
    let known = [vec![holder.k().to_vec(); level], vec![helper.k()[0].clone()]].concat();
    let gap = less(&mix(&weights(&nodes, &[lane(s)])[0], &known), holder.k());
    let mut rows = Vec::new();
    for g in 0..attempts {
        let request = request(&mut signers, g as u32, &[0, 1], level, &[1, 2, 3, 4, 0]);
        let handed = hand_off(public, &batch, &mut senders, &mut signers, &request).unwrap();
        let got = read(public, &handed, (0, s), &mut signers, holder).unwrap();
        rows.extend(lock_rows(public, &gap, &got.c_hat, inner(&gap, &got.seen).minus(got.excess)));
    }
    Ok(verdict(rows, public.pk()))
}

#[test]
fn a_level_below_the_lanes() {
    let play = |level, s, attempts| below(level, s, attempts).unwrap_or_else(|refusal| refusal);
    let refused = "key generation is refused (Rule)";
    report("level 1, lane 1, 117 attempts", &play(1, 1, 117), refused);
    report("level 1, lane 0, 2 attempts", &play(1, 0, 2), refused);
    report("level 2, lane 1, 2 attempts", &play(2, 1, 2), "all equations read 0 = 0");
}

/// Nobody is corrupt. All five helpers are named as senders, and attempts run until one signs.
fn above(level: usize) -> Result<String, String> {
    let keys = two_lanes(level)?;
    let (public, mut batch) = (&keys.public, keys.dealt_batch("above", 40));
    let (mut senders, mut signers) = (keys.senders(&mut batch), keys.signers());
    let (s, m) = ([0, 1], formatted(b"", APPROVED).unwrap());
    for g in 0..40 {
        let request = request(&mut signers, g, &s, level, &[0, 1, 2, 3, 4]);
        let handed = hand_off(public, &batch, &mut senders, &mut signers, &request);
        let handed = handed
            .map_err(|e| format!("the key is made, and sender 0 refuses the list of all five ({e:?})"))?;
        let (mut session, one) = Session::open(public, &handed, 0, 0, &m).unwrap();
        let first = round(&mut signers, &s, |p| p.round1_among(public, &s, &m, &one)).unwrap();
        let two = session.round_two(&first).unwrap();
        let second = round(&mut signers, &s, |p| p.round2(public, &two)).unwrap();
        if let Ok(three) = session.round_three(public, &second) {
            let third = round(&mut signers, &s, |p| p.round3(public, &three)).unwrap();
            assert_verifies(public.pk(), b"", APPROVED, &session.finish(public, &third).unwrap());
            return Ok("the key signs".into());
        }
    }
    Ok("no attempt passes".into())
}

#[test]
fn a_level_above_the_bound() {
    let play = |level| above(level).unwrap_or_else(|refusal| refusal);
    report("level 3", &play(3), "key generation is refused (Rule)");
    report("level 2", &play(2), "the key signs");
}

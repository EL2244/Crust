//! Refusals and mechanisms that show through the public calls alone, each beside a control.
#[allow(dead_code)]
#[path = "../examples/demo.rs"]
mod demo;

use demo::ran;
use harness::Meter;
use harness::seed::{Seeds, fixed};
use mldsa::{Poly, Q, encode, ring};
use rime_wider::{
    Abort, Flagged, Group, KeyGen, LONG_HEAD, Name, Parties, Relay, Row, Session, Signer, deal, describe,
    enrol, parts,
};

const NAME: Name = [7; 16];

fn ramp() -> Row {
    Row::find(7, 10, 0).unwrap()
}

fn dealt(row: &Row) -> (Group, Vec<Signer>) {
    demo::keygen_dealt(&mut Meter::new(10), row, Seeds::Fixed("refusals"), 0).unwrap()
}

/// A session of parties 1 to T up to Flag, on fresh bytes of its number: each signer's state and accept bits. The
/// steps repeat on the same number.
fn flagged(g: &Group, parties: &[Signer], number: u64) -> Vec<(Flagged, Vec<bool>)> {
    let signers = &parties[..g.row().signers()];
    let commit = |p: &Signer| {
        p.on_commit(&Session::ask(g, &NAME), &fixed("refusals", 100 * number + u64::from(p.party()))).unwrap()
    };
    let (states, values): (Vec<_>, Vec<_>) = signers.iter().map(commit).unzip();
    let mut session = Session::committed(g, demo::signer_set(g.row(), 0), &NAME, &values).unwrap();
    let request = session.reveal(g, b"", b"refusals").unwrap();
    let reveal = |(p, c): (&Signer, _)| ran(p.on_reveal(c, &request, b"", b"refusals")).unwrap();
    let (states, values): (Vec<_>, Vec<_>) = signers.iter().zip(states).map(reveal).unzip();
    let seeds = session.revealed(g, &values).unwrap();
    let flag = |(p, r): (&Signer, _)| {
        let (f, sent) = ran(p.on_flag(r, &seeds)).unwrap();
        let bits = &sent[LONG_HEAD..];
        (f, (0..g.row().attempts()).map(|k| bits[k / 8] >> (k % 8) & 1 == 1).collect())
    };
    signers.iter().zip(states).map(flag).collect()
}

/// The answer to a list of attempts, without its head.
fn answer(p: &Signer, f: Flagged, list: &[u8]) -> Result<Vec<u8>, Abort> {
    let request = [&f.awaits()[..], list].concat();
    Ok(ran(p.on_respond(f, &request))?[LONG_HEAD..].to_vec())
}

/// The answer of party 1 to a Respond request in the session of this number.
fn respond(g: &Group, parties: &[Signer], number: u64, request: &[u8]) -> Result<Vec<u8>, Abort> {
    answer(&parties[0], flagged(g, parties, number).remove(0).0, request)
}

/// A session in which party 1 accepts three attempts, and rejects one that party 2 accepts, so that it has a
/// challenge: its number, the three and the one.
fn mixed(g: &Group, parties: &[Signer]) -> (u64, [u8; 3], u8) {
    let found = (0..40).find_map(|number| {
        let all = flagged(g, parties, number);
        let (one, two) = (&all[0].1, &all[1].1);
        let accepted: Vec<u8> = (0..one.len()).filter(|&k| one[k]).map(|k| k as u8).collect();
        let rejected = (0..one.len()).find(|&k| !one[k] && two[k])?;
        Some((number, accepted.get(..3)?.try_into().unwrap(), rejected as u8))
    });
    found.expect("a session with both bits")
}

#[test]
fn a_party_answers_only_attempts_that_it_accepted() {
    for row in [ramp(), Row::find_form(2, 3, 10, 0, false).unwrap()] {
        let (g, parties) = dealt(&row);
        let (number, [a, ..], r) = mixed(&g, &parties);
        let ask = |request: &[u8]| respond(&g, &parties, number, request).map(|z| z.len());
        assert_eq!(ask(&[r, 0]), Err(Abort::Refused));
        assert_eq!(ask(&[a.min(r), 0, a.max(r), 0]), Err(Abort::Refused));
        // The rejected attempt first, and last, whichever the session has.
        let bits = flagged(&g, &parties, number).remove(0).1;
        for k in (0..bits.len() as u8).filter(|&k| bits[usize::from(k)]) {
            assert_eq!(ask(&[k.min(r), 0, k.max(r), 0]), Err(Abort::Refused));
        }
        // Control: an attempt that it accepted.
        assert_eq!(ask(&[a, 0]), Ok(3680));
    }
}

#[test]
fn a_party_answers_one_or_two_attempts_in_rising_order() {
    let (g, parties) = dealt(&ramp());
    let (number, [a, b, c], _) = mixed(&g, &parties);
    let ask = |request: &[u8]| respond(&g, &parties, number, request).map(|z| z.len());
    let refused: [&[u8]; 8] =
        [&[a, 0, b, 0, c, 0], &[b, 0, a, 0], &[a, 0, a, 0], &[], &[a], &[a, 0, b], &[a, 1], &[a, 0, 6, 0]];
    for request in refused {
        assert_eq!(ask(request), Err(Abort::Malformed), "{request:?}");
    }
    // Controls: one attempt, and two in rising order.
    assert_eq!((ask(&[c, 0]), ask(&[a, 0, b, 0]), ask(&[a, 0, c, 0])), (Ok(3680), Ok(7360), Ok(7360)));
}

/// The part of the coefficients of 6 z that pass q / 8 in size, which is three in four for uniform values. At 3 of 10
/// with group estimates a share is a multiple of 1/6, so a response with no mask gives about 0.02, and the difference
/// of two about 0.09.
fn wide(z: &[Poly]) -> f64 {
    let far = |x: &&u32| ring::size(ring::centre(ring::mul(**x, 6))) > Q / 8;
    z.iter().flatten().filter(far).count() as f64 / (256 * z.len()) as f64
}

#[test]
fn only_the_sum_of_all_responses_is_short() {
    let (g, parties) = dealt(&Row::find_form(2, 3, 10, 0, false).unwrap());
    let common = |number: u64| {
        let all = flagged(&g, &parties, number);
        (0..11u8).filter(|&k| all.iter().all(|x| x.1[usize::from(k)])).collect::<Vec<u8>>()
    };
    let number = (0..40).find(|&n| common(n).len() > 1).unwrap();
    let request = [common(number)[0], 0, common(number)[1], 0];
    let mut sum = [[0; 256]; 10];
    for (p, (f, _)) in parties.iter().zip(flagged(&g, &parties, number)) {
        // Each response is masked, and so are the difference of a party's two and the sum of those before the last.
        assert!(p.party() == 1 || wide(&sum) > 0.7);
        let out = answer(p, f, &request).unwrap();
        let z: Vec<Poly> = (0..10).map(|l| encode::unpack(&out, 736 * l, 23)).collect();
        let mut apart = z[..5].to_vec();
        (0..5).for_each(|l| ring::sub_assign(&mut apart[l], &z[5 + l]));
        (0..10).for_each(|l| ring::add_assign(&mut sum[l], &z[l]));
        assert!(wide(&z[..5]) > 0.7 && wide(&z[5..]) > 0.7 && wide(&apart) > 0.7, "party {}", p.party());
    }
    // Control: the masks cancel in the sum of all three, whose deviation is q / 68.
    assert!(ring::vector_norm(&sum, 10) < Q / 8);
}

#[test]
fn signers_reject_at_the_rate_of_their_test() {
    // The table of 7 of 10 passes 0.779 of all attempts, and Rime's test at 3 of 10 passes 1 / M = 0.587.
    for (row, rate) in [(ramp(), 0.779), (Row::find_form(2, 3, 10, 0, false).unwrap(), 0.587)] {
        let (g, parties) = dealt(&row);
        let bits: Vec<bool> = (0..16).flat_map(|n| flagged(&g, &parties, n)).flat_map(|x| x.1).collect();
        let seen = bits.iter().filter(|&&b| b).count() as f64 / bits.len() as f64;
        let deviation = (rate * (1.0 - rate) / bits.len() as f64).sqrt();
        assert!((seen - rate).abs() < 4.0 * deviation, "{seen} of {} bits", bits.len());
    }
}

/// What parties 1 to T send at Commit, Reveal, Flag and Respond in the first session that reaches Respond.
fn sent(g: &Group, parties: &[Signer]) -> [Vec<Vec<u8>>; 4] {
    let signers = &parties[..g.row().signers()];
    let found = (0..40).find_map(|number| {
        let commit = |p: &Signer| {
            p.on_commit(&Session::ask(g, &NAME), &fixed("sent", 100 * number + u64::from(p.party()))).unwrap()
        };
        let (states, commits): (Vec<_>, Vec<_>) = signers.iter().map(commit).unzip();
        let mut session = Session::committed(g, demo::signer_set(g.row(), 0), &NAME, &commits).unwrap();
        let request = session.reveal(g, b"", b"sent").unwrap();
        let reveal = |(p, c): (&Signer, _)| ran(p.on_reveal(c, &request, b"", b"sent")).unwrap();
        let (states, seeds): (Vec<_>, Vec<_>) = signers.iter().zip(states).map(reveal).unzip();
        let request = session.revealed(g, &seeds).unwrap();
        let flag = |(p, r): (&Signer, _)| ran(p.on_flag(r, &request)).unwrap();
        let (states, bits): (Vec<_>, Vec<_>) = signers.iter().zip(states).map(flag).unzip();
        let request = session.flagged(g, &bits).unwrap()?;
        let responses =
            signers.iter().zip(states).map(|(p, f)| ran(p.on_respond(f, &request)).unwrap()).collect();
        Some([commits, seeds, bits, responses])
    });
    found.expect("a session that reaches Respond")
}

/// The refusal, or None, of the coordinator's step k (0 for committed, then revealed, flagged and responded) on these
/// values under the group named, after the honest steps before it under g.
fn step(g: &Group, honest: &[Vec<Vec<u8>>; 4], k: usize, named: &Group, values: &[Vec<u8>]) -> Option<Abort> {
    let s = demo::signer_set(g.row(), 0);
    if k == 0 {
        return Session::committed(named, s, &NAME, values).err();
    }
    let mut session = Session::committed(g, s, &NAME, &honest[0]).unwrap();
    session.reveal(g, b"", b"sent").unwrap();
    if k == 1 {
        return session.revealed(named, values).err();
    }
    session.revealed(g, &honest[1]).unwrap();
    if k == 2 {
        return session.flagged(named, values).err();
    }
    session.flagged(g, &honest[2]).unwrap();
    session.responded(named, values).err()
}

#[test]
fn a_silent_signer_is_named_by_no_step_of_the_coordinator() {
    let (g, parties) = dealt(&ramp());
    let honest = sent(&g, &parties);
    for k in 0..4 {
        for place in [0, 6] {
            let (mut empty, mut longer) = (honest[k].clone(), honest[k].clone());
            empty[place].clear();
            longer[place].push(0);
            assert_eq!(step(&g, &honest, k, &g, &empty), Some(Abort::Nobody), "step {k}");
            // For contrast: a value of another length names its signer.
            assert_eq!(step(&g, &honest, k, &g, &longer), Some(Abort::Party(place as u16 + 1)), "step {k}");
        }
        // Control: the honest values.
        assert_eq!(step(&g, &honest, k, &g, &honest[k]), None, "step {k}");
    }
}

#[test]
fn a_session_takes_no_step_under_another_key() {
    let (g, parties) = dealt(&ramp());
    let (other, _) = demo::keygen_dealt(&mut Meter::new(10), &ramp(), Seeds::Fixed("refusals"), 1).unwrap();
    let honest = sent(&g, &parties);
    for k in 1..4 {
        assert_eq!(step(&g, &honest, k, &other, &honest[k]), Some(Abort::Refused), "step {k}");
        // Control: the session's own key.
        assert_eq!(step(&g, &honest, k, &g, &honest[k]), None, "step {k}");
    }
}

#[test]
fn a_party_checked_on_some_sets_takes_no_state_and_gives_no_share_of_another() {
    let seeds: Vec<[u8; 64]> = (0..10).map(|i| fixed("checked", i)).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(enrol).collect();
    let (record, parcels) = deal(&ramp(), &keys, &fixed("checked/dealer", 0)).unwrap();
    let load =
        |i: usize| Signer::load(&ramp(), &seeds[i], i as u16 + 1, &record, &keys, &parcels[i]).unwrap();
    let whole: Vec<Signer> = (0..10).map(load).collect();
    let (g, sets) = (whole[0].group(), whole[0].sets());
    // The state after Reveal of party 1, loaded with the check on all sets, in a session of s, and the Flag request.
    let revealed = |s: Parties| {
        let signers: Vec<&Signer> = whole.iter().filter(|p| s >> (p.party() - 1) & 1 == 1).collect();
        let commit = |p: &&Signer| {
            p.on_commit(&Session::ask(g, &NAME), &fixed("checked/fresh", u64::from(p.party()))).unwrap()
        };
        let (states, values): (Vec<_>, Vec<_>) = signers.iter().map(commit).unzip();
        let mut session = Session::committed(g, s, &NAME, &values).unwrap();
        let request = session.reveal(g, b"", b"checked").unwrap();
        let reveal = |(p, c): (&&Signer, _)| ran(p.on_reveal(c, &request, b"", b"checked")).unwrap();
        let (mut states, values): (Vec<_>, Vec<_>) = signers.iter().zip(states).map(reveal).unzip();
        (states.remove(0), session.revealed(g, &values).unwrap())
    };
    // On one set the party keeps that set's share alone, and on two it keeps its pieces.
    for count in [1, 2] {
        let p =
            parts::load_checking(&ramp(), &seeds[0], 1, &record, &keys, &parcels[0], &sets[..count]).unwrap();
        assert_eq!(p.cached(), count == 1);
        let (state, request) = revealed(sets[count]);
        assert_eq!(ran(p.on_flag(state, &request)).err(), Some(Abort::Refused));
        assert_eq!(parts::share(&p, sets[count]).err(), Some(Abort::Refused));
        // Controls: a set on which its check ran, and the party that checked all sets.
        let (state, request) = revealed(sets[count - 1]);
        assert!(ran(p.on_flag(state, &request)).is_ok());
        assert!(parts::share(&p, sets[count - 1]) == parts::share(&whole[0], sets[count - 1]));
        let (state, request) = revealed(sets[count]);
        assert!(
            ran(whole[0].on_flag(state, &request)).is_ok() && parts::share(&whole[0], sets[count]).is_ok()
        );
    }
}

/// The refusals, or None, of the four calls that read a list of enrolments: describe, a party's start, the relay and
/// the dealer.
fn read_by_all(seeds: &[[u8; 64]], keys: &[Vec<u8>]) -> [Option<Abort>; 4] {
    let good: Vec<Vec<u8>> = seeds.iter().map(enrol).collect();
    let raw = [&describe(&ramp(), &good).unwrap()[..69], &keys.concat()].concat();
    [
        describe(&ramp(), keys).err(),
        KeyGen::start(&seeds[0], 1, &raw, &[0; 32]).err(),
        Relay::new(&raw).err(),
        deal(&ramp(), keys, &[0; 64]).err(),
    ]
}

#[test]
fn enrolments_must_hold_distinct_keys_and_valid_encapsulation_keys() {
    const IDENTITY: usize = 2592;
    let seeds: Vec<[u8; 64]> = (0..10).map(|i| fixed("enrol", i)).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(enrol).collect();
    // Control: the list as enrolled.
    assert_eq!(read_by_all(&seeds, &keys), [None; 4]);
    // One place repeats another's encapsulation key alone, or its identity key alone.
    for (from, to) in [(0, 9), (8, 9), (0, 1)] {
        for part in [IDENTITY..keys[0].len(), 0..IDENTITY] {
            let mut repeated = keys.clone();
            repeated[to][part.clone()].copy_from_slice(&keys[from][part]);
            assert_eq!(read_by_all(&seeds, &repeated), [Some(Abort::Nobody); 4], "{from} at {to}");
        }
    }
    // The first coefficient of party 10's encapsulation key is 3,329, which FIPS 203 refuses, or, for contrast, 3,328.
    for (low, refusal) in [(1, Some(Abort::Party(10))), (0, None)] {
        let mut changed = keys.clone();
        changed[9][IDENTITY] = low;
        changed[9][IDENTITY + 1] = changed[9][IDENTITY + 1] & 0xf0 | 0x0d;
        assert_eq!(read_by_all(&seeds, &changed), [refusal; 4]);
    }
    // The dealer names a party whose enrolment is shorter than an identity key.
    let mut short = keys.clone();
    short[9].truncate(IDENTITY - 1);
    assert_eq!(deal(&ramp(), &short, &[0; 64]).err(), Some(Abort::Party(10)));
}

/// With recentring the public u_0 counts in the budget: a variance in the sampler's range that fills the budget past 1
/// is refused, and a wider one passes. One above the sampler's range is refused within the budget.
#[test]
fn recentring_counts_in_the_budget_of_a_big_key() {
    let spec = |recentre| rime_wider::big::Spec {
        set: 65,
        t: 9,
        n: 13,
        rho2: [(5184, 100), (2_175_625, 1_000_000)],
        alpha: (600, 100),
        noise: vec![(4000, 100), (5000, 100), (8000, 100), (6000, 100)],
        recentre,
    };
    let s: Parties = (1 << 9) - 1;
    let deal = |recentre| rime_wider::big::deal(&spec(recentre), &[4; 64], &[(1, s), (2, s)]);
    assert!((spec(Some((1, 1))).budget() - spec(None).budget() - 1.0).abs() < 1e-12);
    assert!(matches!(deal(Some((1, 1))), Err(Abort::Refused)));
    assert!(deal(Some((10, 1))).is_ok());
    let above = Some((1_000_000_000, 1));
    assert!(spec(above).budget() <= 1.0 && deal(above).is_err());
}

/// Variances are drawn rounded to 2^-16. Numbers that fill the budget exactly are refused if the rounding in either part
/// passes it, and pass if the rounding is exact or goes up.
#[test]
fn the_budget_of_a_big_key_holds_on_the_variances_that_are_drawn() {
    // At 5 of 7 the budget is 1/alpha + 3/v_1 + 3/v_2 + 1/r_0, with alpha = 2 and rho^2 = 1 + x/2^19 in each part.
    let deal = |x: [u64; 2], noise: [(u64, u64); 2], recentre| {
        let (rho2, noise) = (x.map(|x| ((1 << 19) + x, 1 << 19)), noise.to_vec());
        let spec = rime_wider::big::Spec { set: 65, t: 5, n: 7, rho2, alpha: (2, 1), noise, recentre };
        assert!((spec.budget() - 1.0).abs() < 1e-12);
        rime_wider::big::deal(&spec, &[4; 64], &[(1, 0b11111)]).err()
    };
    let (refused, even) = (Some(Abort::Refused), [(12, 1); 2]);
    // In units of 2^-16 a piece has variance 2^17 + x/4, which rounds down at x = 1 and up at x = 3.
    assert_eq!([deal([0, 0], even, None), deal([3, 3], even, None)], [None; 2]);
    assert_eq!([deal([1, 0], even, None), deal([0, 1], even, None)], [refused; 2]);
    // 66/5 rounds down and 150/13 rounds up. The noise in u_0 is three times a rounded third: 52/3 rounds down, and 28/9
    // and 68/15 round up, while 52 is exact and 28/3 rounds down.
    assert_eq!(deal([0, 0], [(11, 1), (66, 5)], None), refused);
    assert_eq!(deal([0, 0], [(25, 2), (150, 13)], None), None);
    assert_eq!(deal([0, 0], [(12, 1), (13, 1)], Some((52, 1))), refused);
    assert_eq!(deal([0, 0], [(12, 1), (21, 1)], Some((28, 3))), None);
    assert_eq!(deal([0, 0], [(12, 1), (17, 1)], Some((68, 5))), None);
}

/// A variance at an end of the sampler's range is refused if the rounding of the noise in u_0 leaves the range.
#[test]
fn the_noise_in_u0_of_a_big_key_stays_in_the_range_of_the_sampler() {
    let deal = |recentre| {
        let (rho2, noise) = ([(1, 8); 2], vec![(64, 1); 2]);
        let spec = rime_wider::big::Spec {
            set: 65,
            t: 5,
            n: 7,
            rho2,
            alpha: (8, 1),
            noise,
            recentre: Some(recentre),
        };
        rime_wider::big::deal(&spec, &[4; 64], &[(1, 0b11111)]).err()
    };
    // In units of 2^-16 a quarter is 3 * 5461 + 1, so it rounds to under a quarter, and 2 more is 3 * 5462.
    assert_eq!([deal((2, 1)), deal((16386, 8192))], [Some(Abort::Refused), None]);
}

#[test]
fn one_seed_dealt_to_another_list_gives_another_key() {
    let key = |list: &[Vec<u8>]| {
        let record = deal(&ramp(), list, &fixed("dealer", 1)).unwrap().0;
        Group::read(&record).unwrap().public_key().to_vec()
    };
    let list: Vec<Vec<u8>> = (0..10).map(|i| enrol(&fixed("list", i))).collect();
    let first = key(&list);
    assert_eq!(first, key(&list), "the control");
    let (mut last, mut swapped) = (list.clone(), list.clone());
    last[9] = enrol(&fixed("other", 0));
    swapped.swap(3, 4);
    assert!(first != key(&last) && first != key(&swapped));
}

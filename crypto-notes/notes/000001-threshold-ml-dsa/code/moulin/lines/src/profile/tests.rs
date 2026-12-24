use super::*;

fn prime(n: usize) -> bool {
    n >= 2 && (2..).take_while(|d| d * d <= n).all(|d| !n.is_multiple_of(d))
}

/// The names of the conditions that a profile fails.
fn faults(p: &Profile) -> Vec<&'static str> {
    let long = |kind: usize, power: u32| {
        p.own_long.pow(power) + (SHORT..p.levels).map(|k| p.weight(kind, k).pow(power)).sum::<u64>()
    };
    let short = p.own_short.pow(2) + SHORT as u64;
    let conditions = [
        ("lines meet once", prime(p.prime) && p.levels <= p.prime && p.directions <= p.prime),
        ("Paley order", prime(p.lines() - 1) && p.lines().is_multiple_of(4)),
        ("entries suffice", p.lines() >= p.coordinates()),
        ("runs fill the levels", p.lengths.iter().all(|runs| SHORT + runs.iter().sum::<usize>() == p.levels)),
        (
            "variance",
            (0..KINDS).all(|t| p.lines() as u64 * short * long(t, 2) == DIVISOR.pow(2) * p.variance),
        ),
        ("integers", p.own_short.is_multiple_of(2) && (0..KINDS).all(|t| long(t, 1).is_multiple_of(2))),
        ("sums stay small", (0..KINDS).all(|t| long(t, 1) < 1 << 10)),
        ("nonces stay small", (0..KINDS).all(|t| p.lines() as u64 * 11 * long(t, 1) < 1 << 33)),
    ];
    conditions.into_iter().filter(|c| !c.1).map(|c| c.0).collect()
}

#[test]
fn both_profiles_meet_their_conditions() {
    assert_eq!(faults(&D18), [""; 0]);
    assert_eq!(faults(&D35), [""; 0]);
    assert_eq!((D18.signs(), D35.signs()), (5_624_161, 3_824_373));
    // The rejection theorem is stated at these ratios.
    assert_eq!((D18.noise, D35.noise), (165, 24));
}

#[test]
fn each_condition_can_fail() {
    let changed = |change: fn(&mut Profile)| {
        let mut p = D35;
        change(&mut p);
        faults(&p)
    };
    assert!(changed(|p| p.prime = 141).contains(&"lines meet once"));
    assert!(changed(|p| p.counts[2] += 4).contains(&"Paley order"));
    assert_eq!(changed(|p| p.attempts = 241), ["entries suffice"]);
    assert_eq!(changed(|p| p.lengths[0][4] = 1), ["runs fill the levels"]);
    assert_eq!(changed(|p| p.variance += 1), ["variance"]);
    assert_eq!(changed(|p| p.own_long = 22), ["variance", "integers"]);
    assert!(changed(|p| p.weights[2][2] = 12).contains(&"sums stay small"));
    assert!(changed(|p| p.weights[2][2] = 14).contains(&"nonces stay small"));
}

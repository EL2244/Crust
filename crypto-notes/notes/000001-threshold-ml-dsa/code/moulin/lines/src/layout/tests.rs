use crate::profile::{D18, D35, KINDS, Profile};

fn lines(p: &Profile) -> impl Iterator<Item = (usize, usize)> {
    (0..p.directions).flat_map(|a| (0..p.plane()).map(move |i| (a, i)))
}

#[test]
fn kept_lines_take_the_places_in_order() {
    for p in [D18, D35] {
        let kept = lines(&p).filter(|&(a, i)| p.kind(a, i) < KINDS);
        assert!(kept.map(|(a, i)| p.place(a, i)).eq(0..p.lines()));
    }
}

#[test]
fn each_point_lies_on_one_line_of_each_direction() {
    for p in [D18, D35] {
        for a in 0..p.directions {
            let mut seen = vec![0u8; p.points()];
            for (i, k) in (0..p.plane()).flat_map(|i| (0..p.levels).map(move |k| (i, k))) {
                seen[p.meets(a, i / p.prime, i % p.prime, k)] += 1;
            }
            assert!(seen.iter().all(|&n| n == 1));
        }
    }
}

/// The most points that the line (a; 0, 0) shares with another line. Shifts of the plane carry it to all lines.
fn most_shared(p: &Profile) -> usize {
    let shared = |a: usize, (other, i): (usize, usize)| {
        (0..p.levels).filter(|&k| p.meets(a, 0, 0, k) == p.meets(other, i / p.prime, i % p.prime, k)).count()
    };
    let with = |a: usize| lines(p).filter(|&line| line != (a, 0)).map(|line| shared(a, line)).max().unwrap();
    [0, 1, p.mixed, p.directions - 1].map(with).into_iter().max().unwrap()
}

#[test]
fn two_lines_share_at_most_one_point() {
    assert_eq!((most_shared(&D18), most_shared(&D35)), (1, 1));
    // Control: modulo 140 two lines can meet again.
    assert!(most_shared(&Profile { prime: 140, ..D35 }) > 1);
}

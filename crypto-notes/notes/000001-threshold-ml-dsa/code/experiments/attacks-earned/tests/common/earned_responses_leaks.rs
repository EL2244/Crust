//! Moves on keys on small groups beside T - 1 stores.
use super::krate::Parties;
use super::plays;
use super::table::*;
use crate::fractions::{P, Reading, fraction, inverse, mid, modulo, plan, reach, times, weight};

/// The deviation of the first part of a nonce on row 14, and on the rows for tests that take its integers.
pub const NONCE: f64 = 28_623.;
/// The largest denominators that the solver takes on the mean of two responses, the second only where the first does
/// not serve, and the modulus to reach, in deviations of the key.
pub const CAPS: [i64; 2] = [10, 13];
pub const SPAN: f64 = 6.5;
pub fn points(set: Parties) -> Vec<i64> {
    ids(set).into_iter().map(|i| i as i64 + 1).collect()
}
/// What T - 1 stores fix: their shares, each taken from the answering share for a set of them and one more party.
pub struct Known {
    pub set: Parties,
    shares: Vec<Vector>,
}
impl Known {
    pub fn of(t: &Table, set: Parties, other: usize) -> Known {
        let full = set | 1 << other;
        let share = |j: usize| {
            let back = inverse(weight(&points(full), j as i64 + 1, 0), P);
            answer(t.store(j), full).iter().map(|p| p.map(|v| v * back % P)).collect()
        };
        Known { set, shares: ids(set).into_iter().map(share).collect() }
    }
    /// The value at the point of party i of the polynomial through these shares and through zero at 0.
    pub fn at(&self, i: usize) -> Vector {
        let (known, mut sum) = (points(self.set), vec![[0; 256]; self.shares[0].len()]);
        for (j, x) in known.iter().zip(&self.shares) {
            let w = weight(&[&known[..], &[0]].concat(), *j, i as i64 + 1);
            add(&mut sum, &x.iter().map(|p| p.map(|v| v * w % P)).collect());
        }
        sum
    }
    /// The response of party i less the known part of its share under the weight of a set.
    pub fn reading(&self, z: &Vector, x: &Pick, i: usize, weights: Parties) -> Reading {
        let (w, c) = (weight(&points(weights), i as i64 + 1, 0), x.c());
        let less = |(z, k): (&[i64; 256], [i64; 256])| {
            let shift = times(&c, &k.map(|v| v % P * w % P));
            std::array::from_fn(|j| (z[j] - shift[j]).rem_euclid(P))
        };
        let o = z.iter().zip(self.at(i)).map(less).collect();
        Reading { c, a: fraction(&points(weights), &points(self.set), i as i64 + 1), o, dev: NONCE }
    }
}
/// Runs sessions on a set until its honest parties answer one attempt. It gives their responses less the masks with
/// cheaters, in rising order.
pub fn release(t: &mut Table, set: Parties) -> (Pick, Vec<Vector>) {
    let row = t.c.group().row().clone();
    t.meet(set);
    loop {
        t.earn(row.price().saturating_sub(row.attempts() as u64)).expect("credit");
        let f = t.session().expect("flags");
        let found = (0..row.attempts()).find_map(|j| t.pick(&f, j));
        let honest: Vec<_> = ids(set).into_iter().filter(|&i| !t.cheats(i)).collect();
        let out =
            found.map(|x| (honest.iter().map(|&i| t.bare(&f, i, &x).expect("a response")).collect(), x));
        t.expire(set, &f.handles);
        if let Some((all, x)) = out {
            return (x, all);
        }
    }
}
/// A release of the honest signers i < l, read with a key for their masks. The two responses show one value under two
/// noises, and the reading is their mean.
pub fn mean(
    t: &Table,
    known: &Known,
    x: &Pick,
    mut z: Vec<Vector>,
    (i, l): (usize, usize),
    key: &[u8; 32],
) -> Reading {
    t.unmask(&mut z[0], x, i, l, key);
    t.unmask(&mut z[1], x, l, i, key);
    let (mut one, two) = (known.reading(&z[0], x, i, t.set), known.reading(&z[1], x, l, t.set));
    for (v, w) in one.o.as_flattened_mut().iter_mut().zip(two.o.as_flattened()) {
        *v = (*v - mid(*v + w, P) / 2).rem_euclid(P);
    }
    Reading { dev: NONCE / 2f64.sqrt(), ..one }
}
/// The stated read: the key of the pair of i and l.
pub fn leaked(t: &Table, i: usize, l: usize) -> [u8; 32] {
    plays::pair(&t.key.signer(i), l as u16)
}
/// The sets of i, l and all cheaters but one, with the denominator of each.
pub fn options(known: Parties, i: usize, l: usize) -> (Vec<Parties>, Vec<i64>) {
    let sets: Vec<Parties> = ids(known).into_iter().map(|u| known ^ 1 << u | 1 << i | 1 << l).collect();
    let dens = sets.iter().map(|&s| fraction(&points(s), &points(known), i as i64 + 1).1).collect();
    (sets, dens)
}
/// The cheaters and the pair i < l of case number n among all choices of t - 1 cheaters and two others of all parties.
pub fn case(all: usize, t: usize, n: u64) -> (Parties, usize, usize) {
    let (mut left, bytes): (Vec<usize>, [u8; 64]) =
        ((0..all).collect(), attacks_earned::source("case", all, n));
    let word = |a: usize| usize::from(bytes[2 * a]) + 256 * usize::from(bytes[2 * a + 1]);
    let drawn: Vec<usize> = (0..t + 1).map(|a| left.remove(word(a) % left.len())).collect();
    (drawn[2..].iter().map(|j| 1 << j).sum(), drawn[0].min(drawn[1]), drawn[0].max(drawn[1]))
}
/// A leaked pair key in one case, or a false key as control: the releases up to the key, if the case has a plan.
pub fn leak(key: &super::Key, n: u64, dev: f64, truly: bool, most: usize) -> Option<Option<usize>> {
    let row = key.group().row().clone();
    let (cheaters, i, l) = case(row.parties(), row.threshold(), n);
    let (sets, dens) = options(cheaters, i, l);
    let (cap, chosen) =
        CAPS.into_iter().find_map(|cap| Some((cap, plan(&dens, cap, (SPAN * dev) as i64)?)))?;
    let mut t = Table::seated(key, &format!("leak {n}"), 1 << i | 1 << l, cheaters);
    let (known, pair) = (Known::of(&t, cheaters, i), if truly { leaked(&t, i, l) } else { [1; 32] });
    let read = |t: &mut Table, set| {
        let (x, z) = release(t, set);
        mean(t, &known, &x, z, (i, l), &pair)
    };
    let sets: Vec<_> = chosen.iter().map(|&a| sets[a]).collect();
    Some(until_key(&mut t, &sets, (cap, dev), most, read))
}
/// For a case whose denominators reach only a small modulus m: the set on which s1 = r + m s' shows s' under the
/// largest factor, with this factor in the mean of two responses. A factor under 30 is not taken, since the rests shift
/// this mean by about one unit.
pub fn widest(cheaters: Parties, i: usize, l: usize) -> Option<(Parties, f64)> {
    let (sets, dens) = options(cheaters, i, l);
    let m = reach(&dens, CAPS[1]);
    let factor = |s: Parties| {
        let (num, den) = fraction(&points(s), &points(cheaters), i as i64 + 1);
        (m % den == 0).then(|| (s, (2 * num - den) as f64 * m as f64 / (2 * den) as f64))
    };
    sets.into_iter()
        .filter_map(factor)
        .filter(|x| x.1.abs() >= 30.)
        .max_by(|a, b| a.1.abs().total_cmp(&b.1.abs()))
}
/// The first four cases at 17 of 25 that need the second cap.
pub fn harder(dev: f64) -> Vec<u64> {
    let hard = |&n: &u64| {
        let (cheaters, i, l) = case(25, 17, n);
        CAPS.map(|cap| reach(&options(cheaters, i, l).1, cap) >= (SPAN * dev) as i64) == [false, true]
    };
    (0..).filter(hard).take(4).collect()
}
/// Counts of releases as text: how many cases end after each count, and how many do not end.
pub fn tally(all: &[Option<usize>], most: usize) -> String {
    let at = |n| all.iter().filter(|&&x| x == n).count();
    let ends = (1..=most).filter(|&n| at(Some(n)) > 0).map(|n| format!("{} in {n}, ", at(Some(n))));
    format!("{}{} not in {most}", ends.collect::<String>(), at(None))
}
/// The same over cases, as text.
pub fn leaks(key: &super::Key, list: &[u64], dev: f64, truly: bool, most: usize) -> String {
    let all: Vec<_> =
        spread(list.len(), |a| leak(key, list[a], dev, truly, most)).into_iter().flatten().collect();
    format!("{} of {} cases have a plan; the key {}", all.len(), list.len(), tally(&all, most))
}
/// Releases on the planned sets in turn, until the readings give a key that forges. It gives their number, or None
/// after most releases.
pub fn until_key(
    t: &mut Table,
    sets: &[Parties],
    (cap, dev): (i64, f64),
    most: usize,
    mut read: impl FnMut(&mut Table, Parties) -> Reading,
) -> Option<usize> {
    let mut all = Vec::new();
    (1..=most).find(|n| {
        all.push(read(t, sets[(n - 1) % sets.len()]));
        let pk = t.c.group().public_key();
        *n >= sets.len() && crate::fractions::by_residues(pk, &all, cap, dev).is_some_and(|s| t.forges(&s))
    })
}
/// The sets with two honest signers beside cheaters, for all pairs or for those with one party, and their denominators.
pub fn pairs(all: Parties, cheaters: Parties, with: Option<usize>) -> (Vec<Parties>, Vec<i64>) {
    let honest = ids(all ^ cheaters);
    let both = honest.iter().flat_map(|&i| honest.iter().map(move |&l| (i, l))).filter(|x| x.0 < x.1);
    let some = both.filter(|x| with.is_none_or(|w| w == x.0 || w == x.1));
    let (sets, dens): (Vec<_>, Vec<_>) = some.map(|(i, l)| options(cheaters, i, l)).unzip();
    (sets.concat(), dens.concat())
}
/// Responses that show with no mask, on sets that the adversary picks at 7 of 10. The stated read is the mask of the
/// pair in each release, which the play forms from the pair key. It opens both responses, and the play uses the first
/// alone. It gives the modulus that a first response shows, the places at which this residue of s1 is right, and the
/// responses up to the key in a new count.
pub fn opened(key: &super::Key, n: u64, dev: f64) -> (i64, usize, Option<usize>) {
    let cheaters = case(10, 7, n).0;
    let (sets, dens) = pairs(0x3ff, cheaters, None);
    let chosen = plan(&dens, 7, (SPAN * dev) as i64).expect("a plan");
    let mut t = Table::seated(key, &format!("open {n}"), 0x3ff ^ cheaters, cheaters);
    let (known, truth) = (Known::of(&t, cheaters, ids(!cheaters)[0]), true_key(key, 0x7f));
    let read = |t: &mut Table, set: Parties| {
        let ((x, mut z), [i, l]) = (release(t, set), [0, 1].map(|a| ids(set & !cheaters)[a]));
        t.unmask(&mut z[0], &x, i, l, &leaked(t, i, l));
        known.reading(&z[0], &x, i, set)
    };
    let x = read(&mut t, sets[*chosen.iter().min_by_key(|&&a| dens[a]).expect("a set")]);
    let found = modulo(&x).expect("residues");
    let right = (0..1792).filter(|&p| found[p / 256][p % 256] == truth[p / 256][p % 256].rem_euclid(x.a.1));
    let chosen: Vec<_> = chosen.iter().map(|&a| sets[a]).collect();
    (x.a.1, right.count(), until_key(&mut t, &chosen, (7, dev), 8, read))
}

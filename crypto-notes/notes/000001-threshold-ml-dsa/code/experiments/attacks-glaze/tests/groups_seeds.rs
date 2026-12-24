//! What a seed, a root or a rest of honest parties gives beside T - 1 stores, on keys on small groups
//! (specs/glaze-groups.md, section 6, and proofs/glaze-groups.md, section 7). The crate deals and checks keys at 7 of 10,
//! on pairs (row 140) and on triples (row 148). Ideal: six cheaters get the key less the rests of each set of seven,
//! to which the means of many releases tend. They form the best linear estimate of s_1 and round it. A line gives the
//! variance that this estimate leaves by its model, in units of the squared width, and the entries of 1,792 that are
//! right. The lines on counts of releases give variances by the model alone.
#![cfg(feature = "groups")]
use attacks_glaze::groups::{Held, Leak, World};
use attacks_glaze::joined::{Int, members};
use attacks_glaze::report;
use glaze_groups::rests::Table;
use glaze_groups::sets;

const HONEST: [[usize; 4]; 3] = [[0, 1, 2, 3], [0, 3, 6, 9], [1, 4, 5, 8]];

struct Stage {
    w: World,
    offsets: Vec<(u32, Vec<Int>)>,
    all: Vec<Held>,
}

fn mask(parties: &[usize]) -> u32 {
    parties.iter().fold(0, |x, i| x | 1 << i)
}

impl Stage {
    fn new(row: u8, whole: bool) -> Stage {
        let w = (1..5).find_map(|bytes| World::deal(row, 5, bytes, whole)).expect("a deal passes");
        Stage { offsets: w.offsets(), all: w.read(&Vec::from_iter(0..10)), w }
    }

    fn outcome(&self, honest: &[usize], leak: &Leak) -> String {
        let (held, truth) = (self.w.read(&members(1023 ^ mask(honest))), self.w.truth());
        let (s1, left) = self.w.estimate(&self.offsets, &held, leak, &[]);
        let right = s1.as_flattened().iter().zip(truth.as_flattened()).filter(|(a, b)| a == b).count();
        format!("variance {:.2}, {right} right, {}", left[0], self.w.judged(Some(s1)))
    }

    fn seed(&self, group: &[usize]) -> Leak {
        let at = sets::holders(10, group.len(), group[0]).iter().position(|&g| g == mask(group));
        self.w.root_of(mask(group), &self.all[group[0]].seeds.shared[at.expect("a holder")])
    }

    fn root(&self, group: &[usize]) -> Leak {
        let mut root = [0; 64];
        self.w.source().root(group[0], &self.all[group[0]].seeds, mask(group), &mut root);
        Leak::Root(mask(group), root)
    }

    fn rest(&self, i: usize, set: u32) -> Leak {
        let source = self.w.source();
        let rest = Table::new(&source, i, &self.all[i].seeds).expect("a table").rest(set).expect("a rest");
        Leak::Rest(i, set, rest.x[..7].to_vec())
    }
}

fn plays(row: u8, h: usize, expected: [&str; 13]) {
    let (s, mut expected) = (Stage::new(row, true), expected.into_iter());
    let mut say = |play: String, outcome: String| {
        report(&format!("h = {h}, {play}"), &outcome, expected.next().expect("a line"));
    };
    for honest in HONEST {
        say(format!("honest {honest:?}, no leak"), s.outcome(&honest, &Leak::Nothing));
        say(
            format!("honest {honest:?}, the seed of the first {h}"),
            s.outcome(&honest, &s.seed(&honest[..h])),
        );
    }
    let [a, b, c, _] = HONEST[1];
    let (honest, cheaters) = (&HONEST[1], 1023 ^ mask(&HONEST[1]));
    say("the root of one party".into(), s.outcome(honest, &s.root(&[a])));
    say("the root of a pair".into(), s.outcome(honest, &s.root(&[a, b])));
    say("a rest beside six cheaters".into(), s.outcome(honest, &s.rest(a, cheaters | 1 << a)));
    let less = |count: usize| mask(&members(cheaters)[count..]);
    say(
        "a rest beside one more honest signer".into(),
        s.outcome(honest, &s.rest(a, less(1) | mask(&[a, b]))),
    );
    say("a rest beside two more".into(), s.outcome(honest, &s.rest(a, less(2) | mask(&[a, b, c]))));
    // A release shows c times the offset under the nonces of the honest signers, and c has 60 entries of size one.
    // Releases spread evenly on the 120 sets, and a nonce has a seventh of the variance dev1^2 of the row.
    let (held, deviation) = (s.w.read(&members(cheaters)), if h == 2 { 102_500f64 } else { 97_500f64 });
    for (play, leak) in [("no leak", Leak::Nothing), ("the seed", s.seed(&honest[..h]))] {
        let blur = |bits: i32| deviation * deviation / 7.0 / 60.0 / (2f64.powi(bits) / 120.0);
        let left = s.w.estimate(&s.offsets, &held, &leak, &[28, 32, 36, 40, 44].map(blur)).1;
        let left = Vec::from_iter(left[1..].iter().map(|x| format!("{x:.2}")));
        say(format!("{play}, by the model, after 2^28, 2^32, .., 2^44 releases"), left.join(", "));
    }
}

#[test]
fn on_pairs() {
    plays(
        140,
        2,
        [
            "variance 1.00, 933 right, no forgery",
            "variance 0.14, 1697 right, no forgery",
            "variance 1.00, 922 right, no forgery",
            "variance 0.00, 1792 right, a forgery",
            "variance 1.00, 943 right, no forgery",
            "variance 0.00, 1792 right, a forgery",
            "variance 0.65, 1139 right, no forgery",
            "variance 0.00, 1792 right, a forgery",
            "variance 0.00, 1792 right, a forgery",
            "variance 0.28, 1489 right, no forgery",
            "variance 0.56, 1184 right, no forgery",
            "1.98, 1.20, 1.02, 1.00, 1.00",
            "1.85, 0.90, 0.23, 0.02, 0.01",
        ],
    );
}

#[test]
fn on_triples() {
    plays(
        148,
        3,
        [
            "variance 1.00, 936 right, no forgery",
            "variance 0.02, 1792 right, a forgery",
            "variance 1.00, 936 right, no forgery",
            "variance 0.02, 1792 right, a forgery",
            "variance 1.00, 963 right, no forgery",
            "variance 0.02, 1792 right, a forgery",
            "variance 0.20, 1606 right, no forgery",
            "variance 0.36, 1411 right, no forgery",
            "variance 0.00, 1792 right, a forgery",
            "variance 0.22, 1587 right, no forgery",
            "variance 0.18, 1640 right, no forgery",
            "1.76, 1.14, 1.02, 1.00, 1.00",
            "1.73, 1.03, 0.53, 0.09, 0.02",
        ],
    );
}

/// variants/groups-weights-of-size.toml: sets of seven take the weights for sets of ten.
#[test]
fn weights_for_the_size_that_signs() {
    let passing = (1..5).filter(|&bytes| World::deal(148, 5, bytes, true).is_some()).count();
    report("deals that pass the check on all sets", &format!("{passing} of 4"), "3 of 4");
    // The count goes on after a refusal, at which a party stops.
    let s = Stage::new(148, false);
    let (tables, sets) = (s.w.tables(), sets::subsets(1023, 7));
    let formed =
        |set: &u32| members(*set).iter().filter(|&&i| tables[i].key(148, &members(*set)).is_ok()).count();
    let keys = format!("{} of 840", sets.iter().map(formed).sum::<usize>());
    report("keys that Keys forms on a deal with no check", &keys, "840 of 840");
    let outcome = s.outcome(&HONEST[1], &Leak::Nothing);
    report(
        "offsets with no check at the dealer or in Keys",
        &outcome,
        "variance 1.00, 936 right, no forgery",
    );
}

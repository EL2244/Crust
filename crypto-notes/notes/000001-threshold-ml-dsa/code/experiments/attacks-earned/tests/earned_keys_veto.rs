//! One party cheats in key generation, all certify and load, and nobody is named (specs/rime-earned.md, section 10, "The
//! five rounds", and specs/rime-capped-any.md, section 9, on a false opening). Rows 206 (7 of 10, small groups) and 203
//! and 204 (3 of 5, replicated pieces) take the matrix of the stored file, which the cheater knows before it commits on
//! each row. The coordinator is honest, and the cheater *mends* a response by adding c' times a vector that it knows.
#[path = "common/earned.rs"]
mod common;
#[path = "common/earned_keys.rs"]
mod kit;
#[path = "common/earned_keys_pieces.rs"]
mod pieces;

use attacks_earned::compare;
use common::runs::Keys;
use kit::{
    PRIME, Run, Short, Table, fits, image, joined, plus, sets, share, short, signed, spread, sum_q, weight,
};
use mldsa::Set;
use rime_earned::groups::run::probe;

const STORED: &str = include_str!("../results/earned-keys-veto.txt");

/// What party 0 adds to the points for parties 7, 8 and 9, as factors and vectors, and to its image.
#[derive(Default)]
struct Cheat {
    points: Vec<(usize, i64, Short)>,
    image: Option<Short>,
}
impl Cheat {
    fn points(to: &[usize]) -> Cheat {
        let offset = |&j: &usize| (j, 1, short(&format!("offset {j}"), 7, 500_000));
        Cheat { points: to.iter().map(offset).collect(), image: None }
    }
    /// Points of the polynomial that keeps the six derived points and has x more at 0.
    fn shares(x: &[[i32; 256]]) -> Cheat {
        let at =
            |j: usize| (j, weight(&[usize::MAX, 1, 2, 3, 4, 5, 6], usize::MAX, j as i64 + 1), x.to_vec());
        Cheat { points: (7..10).map(at).collect(), image: None }
    }
    fn keys(&self) -> Keys {
        let mut run = Run::first(206, 0).until(3);
        self.points.iter().for_each(|(j, k, x)| run.shift_point(0, *j, *k, x));
        let own = kit::unpacked(&probe::opening(&run.runs[0]), 23, 8);
        let more = self.image.as_ref().map_or(vec![[0; 256]; 8], |e| image(Set::MlDsa87, &run.rho(), e));
        run.open_as(0, &sum_q(&own, &more, true)).unwrap();
        run.end(Some(0)).unwrap()
    }
    /// The first part of the vector in the image, less the offsets under the weights of the set.
    fn mend(&self, set: &[usize]) -> Short {
        let start = self.image.as_ref().map_or(vec![[0; 256]; 7], |e| plus(&[[0; 256]; 7], 1, e, PRIME));
        let inside = self.points.iter().filter(|x| set.contains(&x.0));
        signed(&inside.fold(start, |sum, (j, k, x)| plus(&sum, -weight(set, *j, 0) * k % PRIME, x, PRIME)))
    }
}
/// Whether a set signs the trial string within so many responses, with the mend of party 0 if it is a signer, and the
/// number of names.
fn trial(cheat: &Cheat, keys: &Keys, set: &[usize], mends: bool, asks: usize) -> (bool, usize) {
    let mut table = Table::new(keys.group(), set, u8::from(mends), |i| keys.signer(i));
    let mend = if mends { vec![(0, cheat.mend(set))] } else { Vec::new() };
    (table.signs(b"glaze/trial", asks, true, &mend) > 0, table.named)
}
/// The number of the 36 sets without party 0 whose shares give the first part of the key, then sessions on four sets,
/// with two responses each.
fn veto(cheat: &Cheat) -> String {
    let keys = cheat.keys();
    let (shares, g): (Vec<_>, _) = ((0..10).map(|i| share(&keys.signer(i))).collect(), keys.group());
    let good = |s: &Vec<usize>| !s.contains(&0) && fits(g.public_key(), &joined(s, |i| shares[i].clone()));
    let (low, high, with) = ([1, 2, 3, 4, 5, 6, 7], [3, 4, 5, 6, 7, 8, 9], [0, 4, 5, 6, 7, 8, 9]);
    let jobs = vec![(low, false), (high, false), (with, false), (with, true)];
    let got = spread(jobs, |x| trial(cheat, &keys, &x.0, x.1, 2));
    let word = |a: usize| if got[a].0 { "signs" } else { "fails" };
    format!(
        "{} of 36 sets without it hold the key; 1 to 7 {}, 3 to 9 {}, 0 and 4 to 9 {}, mended {}; {} named",
        sets(10, 7).iter().filter(|s| good(s)).count(),
        word(0),
        word(1),
        word(2),
        word(3),
        got.iter().map(|x| x.1).sum::<usize>()
    )
}
/// The control on names: a response that lacks its length names its sender.
fn short_response(mut table: Table, cheater: usize) -> String {
    let signed = table.signs(b"m", 1, true, &[(cheater, Vec::new())]);
    format!("a short response: {signed} signed, {} named", table.named)
}

#[test]
fn one_party_keeps_a_veto_on_groups() {
    let ways = [
        ("one false point", Cheat::points(&[9])),
        ("three false points", Cheat::points(&[7, 8, 9])),
        ("another vector shared", Cheat::shares(&short("x", 7, 1))),
        ("a vector added to the image", Cheat { points: Vec::new(), image: Some(short("e", 15, 1)) }),
        ("no change", Cheat::default()),
    ];
    let mut lines = ways.map(|(name, cheat)| format!("row 206, {name}: {}", veto(&cheat))).to_vec();
    let keys = Cheat::default().keys();
    let table = Table::new(keys.group(), &[0, 1, 2, 3, 4, 5, 6], 0, |i| keys.signer(i));
    lines.push(format!("row 206, {}", short_response(table, 0)));
    compare("veto on groups", &lines, STORED);
}

/// Party 0 shares a vector and adds its image, with these bounds on both parts, so that the key is longer.
fn wider(one: i32, two: i32) -> Cheat {
    let e = [short("e1", 7, one), short("e2", 8, two)].concat();
    Cheat { image: Some(e.clone()), ..Cheat::shares(&e[..7]) }
}
#[test]
fn a_wider_key_signs_less_often() {
    let got = spread(vec![(0, 0), (0, 5000), (0, 6000), (30_000, 0)], |(one, two)| {
        let keys = wider(one, two).keys();
        let mut table = Table::new(keys.group(), &[3, 4, 5, 6, 7, 8, 9], 0, |i| keys.signer(i));
        let n = table.signs(b"m", 12, false, &[]);
        format!(
            "row 206, bounds {one} and {two}: seven honest parties sign on {n} of 12 responses, {} named",
            table.named
        )
    });
    compare("wider key", &got, STORED);
}

/// The trial on the ten runs of seven parties in cyclic order, of which three lack party 0. On the other keys it runs on
/// these three alone. Each set has six responses.
#[test]
fn the_trial_shows_a_veto_and_can_miss_a_wider_key() {
    let runs: Vec<Vec<usize>> = (0..10).map(|a| kit::ids_of((a..a + 7).map(|i| i % 10))).collect();
    let ways = [
        ("three false points", Cheat::points(&[7, 8, 9]), 0..10),
        ("no change", Cheat::default(), 1..4),
        ("wider key, bounds 0 and 5000", wider(0, 5000), 1..4),
    ];
    let play = |(name, cheat, on): (_, Cheat, std::ops::Range<usize>)| {
        let keys = cheat.keys();
        let got = spread(runs[on].iter().collect(), |s| (s.contains(&0), trial(&cheat, &keys, s, true, 6).0));
        let count = |with| got.iter().filter(|x| x.0 == with && x.1).count();
        let with = if got.len() > 3 { format!(", and {} of 7 with it", count(true)) } else { String::new() };
        format!("row 206, {name}: {} of 3 sets without the author sign{with}", count(false))
    };
    compare("trial", &ways.map(play), STORED);
}

/// Party 5 adds a vector to its opening on replicated pieces: none, the image of a short vector, or a long one.
#[test]
fn a_false_opening_on_pieces() {
    let jobs: Vec<_> = [203, 204].into_iter().flat_map(|row| [0, 1, 2].map(|how| (row, how))).collect();
    let got = spread(jobs, |(row, how)| {
        let mut run = pieces::Run::start(row, 0);
        let (set, rho) = (run.row.format(), run.toss().1);
        let (l, k) = (set.params().l, set.params().k);
        let e = [short("e1", l, [0, 1, 0][how]), short("e2", k, [0, 1, 4_000_000][how])].concat();
        let opening = run.commit_to(&sum_q(&run.true_image(), &image(set, &rho, &e), true));
        let keys = run.end(&opening).unwrap();
        let (mut count, mut named) = ([0; 2], 0);
        for s in sets(5, 3) {
            let mut table = Table::new(keys.group(), &s, 0, |i| keys.signer(i));
            let signs = table.signs(b"glaze/trial", 4, true, &[(pieces::CHEATER, e[..l].to_vec())]);
            count[usize::from(s.contains(&pieces::CHEATER))] += signs;
            named += table.named;
        }
        let name = ["true opening", "short vector added", "long vector added"][how];
        let mut lines = vec![format!(
            "row {row}, {name}: {} of 4 sets without it sign, {} of 6 with it; {named} named",
            count[0], count[1]
        )];
        if how == 0 {
            let table = Table::new(keys.group(), &[2, 3, 4], 1, |i| keys.signer(i));
            lines.push(format!("row {row}, {}", short_response(table, pieces::CHEATER)));
        }
        lines
    });
    compare("false opening", &got.concat(), STORED);
}

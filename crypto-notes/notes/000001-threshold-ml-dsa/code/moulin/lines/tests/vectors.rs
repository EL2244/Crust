//! Test vectors. lines.txt comes from a second program (vectors/make.py), and lean.txt from the Lean definitions that
//! the theorem on the nonce speaks of. runs.txt and packed.txt pin whole runs.
#[path = "../support/run.rs"]
mod run;

use harness::seed::Seeds;
use harness::vectors::{digest, read};
use harness::{Meter, Vectors};
use moulin_core::field::Fp;
use moulin_lines::batch::{Lines, task};
use moulin_lines::clear::{self, Signs};
use moulin_lines::packed::{self, Packed};
use moulin_lines::paley::{Paley, character, entry};
use moulin_lines::profile::{D18, D35, KINDS, Profile};
use moulin_lines::suite::{SUITE_18, SUITE_35};
use moulin_lines::{hash, signs, sums};

/// Signs that follow rules, so that no hash is needed.
fn ruled(p: &Profile) -> Signs {
    let sign = |negative: bool| if negative { -1 } else { 1 };
    let mut secret = Vec::from_iter((0..p.points()).map(|i| sign(i % 3 == 0)));
    secret.extend((0..p.lines()).map(|l| sign(l % 2 == 1)));
    secret.extend((0..p.lines()).map(|l| sign(l % 5 == 0)));
    secret.extend((0..p.coordinates()).map(|v| sign(v % 7 == 3)));
    let mut public = vec![0; p.public_bytes()];
    for (a, k) in (0..p.directions).flat_map(|a| (0..p.levels).map(move |k| (a, k))) {
        for (b, c) in (0..p.prime).flat_map(|b| (0..p.prime).map(move |c| (b, c))) {
            public[p.row(a, k, b) + c / 8] |= u8::from((a + k + 2 * b + 3 * c) % 7 < 3) << (c % 8);
        }
    }
    Signs { secret, public }
}

fn words(values: impl IntoIterator<Item = i64>) -> String {
    harness::hex(&digest(&Vec::from_iter(values.into_iter().flat_map(i64::to_le_bytes))))
}

/// The coin of a batch of three dealers: their 64-byte pieces, in the order of their numbers.
fn pieces() -> Vec<u8> {
    Vec::from_iter((0..3u8).flat_map(|d| [0x31 + d; 64]))
}

/// All that the crate forms for one profile, by the maps on shares where there is one.
struct Formed {
    p: Profile,
    chi: Vec<i8>,
    /// Under the ruled signs and under the drawn ones: both factors mod P, and the nonces.
    blocks: [[Vec<Fp>; 3]; 2],
    /// U v and U^T v for v_j = j^2 + 1.
    products: [Vec<Fp>; 2],
}

impl Formed {
    fn new(p: Profile) -> Self {
        let paley = Paley::new(p.lines());
        let block = |signs: Signs| {
            let secret = signs.residues();
            let (short, long) = sums::factors(&p, &signs.public, &secret);
            let mixed = paley.apply(&Vec::from_iter(short.iter().zip(long.iter()).map(|(&s, &l)| s * l)));
            let nonces = secret[p.outer()..].iter().zip(mixed.iter()).map(|(&s, &x)| s * x).collect();
            [short.to_vec(), long.to_vec(), nonces]
        };
        let blocks = [block(ruled(&p)), block(Signs::draw(&p, &core::array::from_fn(|i| i as u8)))];
        let v = Vec::from_iter((0..p.lines() as u64).map(|j| Fp::reduce(j * j + 1)));
        let products = [paley.apply(&v).to_vec(), paley.apply_transposed(&v).to_vec()];
        Self { p, chi: character(p.lines() - 1), blocks, products }
    }

    /// The value under a name of the file, without its first number.
    fn value(&self, name: &str) -> String {
        let (p, four) = (&self.p, Fp::reduce(4));
        let parts = Vec::from_iter(name.split(' '));
        let number = |i: usize| parts[i].parse::<usize>().unwrap();
        let block = &self.blocks[usize::from(parts[0] == "drawn")];
        match (parts[0], parts.get(1).copied()) {
            ("sizes", _) => format!("points {} lines {} signs {}", p.points(), p.lines(), p.signs()),
            ("kinds", _) => {
                let lines = || (0..p.directions).flat_map(|a| (0..p.plane()).map(move |i| p.kind(a, i)));
                [0, 1, 2, 3].map(|t| lines().filter(|&kind| kind == t).count().to_string()).join(" ")
            }
            ("variance", _) => p.variance.to_string(),
            ("line", _) if p.kind(number(1), number(2)) == KINDS => "dropped".into(),
            ("line", _) => {
                let (kind, l) = (p.kind(number(1), number(2)), p.place(number(1), number(2)));
                let (short, long) = (block[0][l], block[1][l].centred());
                format!("kind {kind} place {l} factors {} {} {long}", (four * short).centred(), short.value())
            }
            ("entry", _) => entry(&self.chi, number(1), number(2)).to_string(),
            ("product", _) => self.products.each_ref().map(|x| x[number(1)].value().to_string()).join(" "),
            ("public", _) => harness::hex(&digest(&signs::expand(p, &[0x11; 64], &pieces()))),
            (_, Some("short")) => words(block[0].iter().map(|&x| (four * x).centred())),
            (_, Some("long")) => words(block[1].iter().map(|x| x.centred())),
            (_, Some("nonces")) => words(block[2].iter().map(|x| x.centred())),
            (_, Some("start")) => {
                Vec::from_iter(block[2][..4].iter().map(|x| x.centred().to_string())).join(" ")
            }
            _ => panic!("no value is named {name}"),
        }
    }

    /// The names of this profile's lines whose values differ.
    fn misses(&self, lines: &[(String, String)]) -> Vec<String> {
        let head = format!("{} ", self.p.directions);
        let own =
            Vec::from_iter(lines.iter().filter_map(|(name, due)| Some((name.strip_prefix(&head)?, due))));
        assert!(own.len() >= 20, "the file holds lines for the profile");
        own.into_iter().filter(|(name, due)| **due != self.value(name)).map(|x| x.0.to_string()).collect()
    }
}

fn second() -> Vec<(String, String)> {
    read(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/lines.txt"))
}

#[test]
fn the_maps_meet_the_vectors_of_the_second_program() {
    assert_eq!(second().len(), 83);
    for p in [D18, D35] {
        assert_eq!(Formed::new(p).misses(&second()), [""; 0]);
    }
}

#[test]
fn a_piece_and_its_hash_meet_the_vectors() {
    let due = |name: &str| second().into_iter().find(|line| line.0 == name).unwrap().1;
    assert_eq!(harness::hex(&hash::piece(&[0x11; 64], &pieces())), due("piece"));
    assert_eq!(harness::hex(&hash::bind(&[0x11; 64], [3, 0], &pieces()[..64])), due("binding hash"));
    // Control: the number of another dealer.
    assert_ne!(harness::hex(&hash::bind(&[0x11; 64], [2, 0], &pieces()[..64])), due("binding hash"));
}

#[test]
fn the_clear_nonce_meets_the_vectors() {
    for p in [D18, D35] {
        let name = format!("{} drawn nonces", p.directions);
        let due = second().into_iter().find(|line| line.0 == name).unwrap().1;
        let paley = Paley::new(p.lines());
        assert_eq!(words(clear::block(&p, &paley, &core::array::from_fn(|i| i as u8))), due);
        // Control: another seed.
        assert_ne!(words(clear::block(&p, &paley, &[0; 32])), due);
    }
}

#[test]
fn a_changed_weight_misses_the_vectors() {
    let mut p = D35;
    p.weights[0][3] = 9;
    let misses = Formed::new(p).misses(&second());
    assert!(misses.contains(&"ruled long".into()) && misses.contains(&"drawn nonces".into()));
    assert!(!misses.contains(&"ruled short".into()));
    p = D18;
    p.own_short = 44;
    assert!(Formed::new(p).misses(&second()).contains(&"line 0 0".into()));
}

#[test]
fn a_line_of_another_kind_misses_the_vectors() {
    let mut p = D35;
    p.counts = [1_603, 0, 17_323];
    let misses = Formed::new(p).misses(&second());
    assert_eq!(misses[..2], ["kinds", "line 21 1603"]);
    assert!(misses.contains(&"drawn long".into()) && !misses.contains(&"drawn short".into()));
}

#[test]
fn the_negated_character_misses_the_vectors() {
    let mut formed = Formed::new(D35);
    formed.chi.iter_mut().for_each(|x| *x = -*x);
    assert!(formed.misses(&second()).contains(&"entry 1 3".into()));
    formed.products.swap(0, 1);
    assert!(formed.misses(&second()).contains(&"product 32768".into()));
}

#[test]
fn a_run_from_fixed_seeds_repeats() {
    let head = "A run of support/run.rs on Seeds::Fixed(\"vectors\"): a key at 3 of 4, the tasks of both suites, and two\nbatches of the small suite, without and with the sealed layer, spent one attempt at a time. A transcript is\nharness::Meter's digest.";
    let mut vectors = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/runs.txt"), head);
    let (mut world, set) = (run::majority::World::new(4, Seeds::Fixed("vectors")), [1, 2, 3, 4]);
    let committee = world.committee(3, 0, 4);
    let shared = world.keygen(&mut Meter::new(4), &committee, 0).ok().unwrap();
    vectors.bytes("task 18", &task(&shared, &set, &SUITE_18).unwrap().write());
    vectors.bytes("task 35", &task(&shared, &set, &SUITE_35).unwrap().write());
    for (number, form) in [(0, ""), (2, "sealed ")] {
        world.sealed = number > 0;
        let mut meter = Meter::new(4).with_transcript();
        let made =
            run::prepare::<Lines<run::Small>>(&mut world, &mut meter, &shared, &run::SMALL, &set, number);
        let (task, mut batch) = made.ok().unwrap();
        vectors.bytes(&format!("{form}batch transcript"), &meter.transcript());
        let (spent, signed) = run::spend(&mut world, &mut meter, &shared, &task, &mut batch, 4).ok().unwrap();
        vectors.text(&format!("{form}attempts and signatures"), &format!("{spent} {signed}"));
        vectors.bytes(&format!("{form}whole transcript"), &meter.transcript());
    }
    vectors.finish();
}

#[test]
fn a_packed_run_from_fixed_seeds_repeats() {
    let head = "A run of support/run.rs on Seeds::Fixed(\"vectors\"): a key at 3 of 5, the packed tasks of both suites with\ntwo slots and three holders, and two packed batches of the small suite, without and with the sealed layer,\nspent block by block, one attempt at a time. A transcript is harness::Meter's digest.";
    let mut vectors = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/packed.txt"), head);
    let (mut world, set) = (run::majority::World::new(5, Seeds::Fixed("vectors")), [1, 2, 3, 4, 5]);
    let committee = world.committee(3, 0, 5);
    let shared = world.keygen(&mut Meter::new(5), &committee, 0).ok().unwrap();
    let task = |suite| packed::task(&shared, &set, suite, 2, 3).unwrap();
    vectors.bytes("task 18", &task(&SUITE_18).write());
    vectors.bytes("task 35", &task(&SUITE_35).write());
    for (number, form) in [(0, ""), (2, "sealed ")] {
        world.sealed = number > 0;
        let (mut meter, suite) = (Meter::new(5).with_transcript(), &run::SMALL);
        let made = run::prepare_on::<Packed<run::Small>>(
            &mut world,
            &mut meter,
            &shared,
            suite,
            task(suite),
            number,
        );
        let (task, mut batch) = made.ok().unwrap();
        vectors.bytes(&format!("{form}batch transcript"), &meter.transcript());
        let spent = run::spend_packed(&mut world, &mut meter, &shared, suite, &task, &mut batch, 4);
        let (spent, signed) = spent.ok().unwrap();
        vectors.text(&format!("{form}attempts and signatures"), &format!("{spent} {signed}"));
        vectors.bytes(&format!("{form}whole transcript"), &meter.transcript());
    }
    vectors.finish();
}

/// The small profile of lean.txt, with three kinds of lines and two attempts.
const D7: Profile = Profile {
    prime: 29,
    levels: 12,
    directions: 7,
    mixed: 3,
    counts: [200, 300, 298],
    weights: [[3, 5, 0, 0, 0, 0], [1, 0, 7, 2, 0, 0], [4, 9, 6, 0, 0, 0]],
    lengths: [[2, 6, 0, 0, 0, 0], [1, 1, 5, 1, 0, 0], [4, 2, 2, 0, 0, 0]],
    own_long: 6,
    attempts: 2,
    ..D35
};

/// The fixed signs of the Lean program, where a true bit is the sign 1.
fn fixed(tag: u64, x: usize) -> i8 {
    let prime = (1 << 31) - 1;
    if ((x as u64 * 2_654_435_761 + tag * 40_503) % prime).pow(2) % prime % 2 == 1 { 1 } else { -1 }
}

/// The names in lean.txt whose values the crate misses, with U or, as a control, with its transpose.
fn misses_of_lean(p: &Profile, transposed: bool) -> Vec<String> {
    let q = p.prime;
    let (mut lines, mut public) = (vec![(0, 0, 0); p.lines()], vec![0; p.public_bytes()]);
    for (a, i) in (0..p.directions).flat_map(|a| (0..p.plane()).map(move |i| (a, i))) {
        if p.kind(a, i) < KINDS {
            let (l, b, c) = (p.place(a, i), i / q, i % q);
            lines[l] = (a, b, c);
            for k in 0..p.levels {
                public[p.row(a, k, b) + c / 8] |= u8::from(fixed(1, 100 * l + k) < 0) << (c % 8);
            }
        }
    }
    let mut secret = vec![0; p.points()];
    for (k, y, z) in (0..p.levels).flat_map(|k| (0..q * q).map(move |i| (k, i / q, i % q))) {
        secret[p.point(k, y, z)] = fixed(2, 1_000_000 * k + 1_000 * y + z);
    }
    for (tag, count) in [(3, p.lines()), (4, p.lines()), (5, p.coordinates())] {
        secret.extend((0..count).map(|l| fixed(tag, l)));
    }
    let signs = Signs { secret, public };
    let shares = signs.residues();
    let (short, long) = sums::factors(p, &signs.public, &shares);
    let values = Vec::from_iter(short.iter().zip(long.iter()).map(|(&s, &l)| s * l));
    let (paley, chi) = (Paley::new(p.lines()), character(p.lines() - 1));
    let mixed = if transposed { paley.apply_transposed(&values) } else { paley.apply(&values) };
    let value = |name: &str| {
        let parts = Vec::from_iter(name.split(' '));
        let number = |i: usize| parts[i].parse::<usize>().unwrap();
        let by_level = |from: usize, each: &dyn Fn(usize, usize, usize, usize) -> String| {
            let (a, b, c) = lines[number(1)];
            Vec::from_iter((from..p.levels).map(|k| each(a, b, c, k))).join(" ")
        };
        match parts[0] {
            "points" => by_level(0, &|a, b, c, k| {
                let point = p.meets(a, b, c, k) - p.point(k, 0, 0);
                format!("{},{}", point / q, point % q)
            }),
            "weights" => by_level(4, &|a, b, c, k| p.weight(p.kind(a, q * b + c), k).to_string()),
            "reads" => by_level(0, &|a, b, c, k| {
                let shown = 1 - 2 * signs::bit(&signs.public, p.row(a, k, b), c) as i8;
                (shown * signs.secret[p.meets(a, b, c, k)]).to_string()
            }),
            "value" => values[number(1)].centred().to_string(),
            "mixer" => entry(&chi, number(1), number(2)).to_string(),
            _ => {
                let v = 2_816 * number(1) + 1_280 * (number(2) - 1) + number(3);
                (shares[p.outer() + v] * mixed[v]).centred().to_string()
            }
        }
    };
    let head = format!("{} ", p.directions);
    let all = read(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/lean.txt"));
    assert_eq!(all.len(), 202);
    let own = all.iter().filter_map(|(name, due)| Some((name.strip_prefix(&head)?, due)));
    own.filter(|(name, due)| value(name) != **due).map(|x| x.0.to_string()).collect()
}

#[test]
fn the_maps_meet_the_definitions_in_lean() {
    for p in [D7, D18, D35] {
        assert_eq!(misses_of_lean(&p, false), [""; 0]);
    }
}

#[test]
fn other_maps_miss_the_definitions_in_lean() {
    let count = |misses: &[String], kind: &str| misses.iter().filter(|name| name.starts_with(kind)).count();
    for (p, nonces) in [(D7, 40), (D18, 3), (D35, 3)] {
        let misses = misses_of_lean(&p, true);
        assert_eq!((misses.len(), count(&misses, "nonce")), (nonces, nonces), "the transpose of U");
    }
    let misses = misses_of_lean(&Profile { mixed: 4, ..D7 }, false);
    assert!(misses.contains(&"points 3321".into()) && misses.contains(&"weights 2723".into()), "another gap");
    let misses = misses_of_lean(&Profile { counts: [201, 299, 298], ..D7 }, false);
    assert!(misses.contains(&"weights 2723".into()) && count(&misses, "points") == 0, "another kind");
    let misses = misses_of_lean(&Profile { own_short: 42, ..D7 }, false);
    assert!(count(&misses, "value") >= 9 && count(&misses, "reads") == 0, "another own weight");
}

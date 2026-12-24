//! The pool on squares. On dealt slots each pair (K, J) gives its E, each half of the chain is true on all its bit
//! strings, and the audit of moulin-mpc finds each mask used once. Whole sessions give true coins and signatures.
#[allow(dead_code)]
mod common;
#[path = "common/squares.rs"]
mod dealt;
#[path = "cases/programs.rs"]
mod programs;
use common::pool::{changed, cut, session, split, sum};
use common::run;
use dealt::{FAR, run, shape};
use glaze::draw::Draw;
use glaze::params::UNITS_PER_LN2;
use glaze_joined::coordinator::{Block, commit_request};
use glaze_joined::form::{BOUND, Form, LATE, PLAIN, TOSSED};
use glaze_joined::gates::comb;
use glaze_joined::keys::{Group, Key};
use glaze_joined::listing::FOUR;
use glaze_joined::pool::{DESIGN, DESIGN_ON_SQUARES, Family, Pool, Public, Request};
use glaze_joined::rows::{GROUPED, ROWS};
use glaze_joined::sign::{Abort as Refusal, Signer};
use glaze_joined::slots::{Slots, choose};
use glaze_joined::squares::{Squares, forms, upper};
use glaze_joined::wire::{HEAD, get_fps, put_fps};
use glaze_proof::Fp as Link;
use harness::meter::{Meter, Phase, Silence};
use harness::seed::Seeds;
use moulin_core::field::Fp;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::{Engine, Lattice, Plain};
use moulin_mpc::error::Abort;
use moulin_mpc::layout::{Layout, SLOTS};
use moulin_mpc::program::audit::{NONE, Run, Walk, ensure};
use moulin_mpc::program::{Program, Wire, Wires};
use moulin_mpc::session::Step;
use moulin_mpc::task::Task;
use moulin_mpc::testing::World;
use moulin_mpc::wire::{Vector, read_into, write_values};
use programs::{flags, shapes, with_bits};
use std::sync::Arc;

const SEEDS: Seeds = Seeds::Fixed("glaze-joined/squares");

/// Two short chains, and the chain and comb of each row.
fn sizes() -> Vec<(usize, usize)> {
    let mut sizes = vec![(4, 64), (5, 128)];
    sizes.extend(ROWS.iter().chain(&GROUPED).map(|r| (r.core.chain, r.comb)));
    sizes.sort_unstable();
    sizes.dedup();
    sizes
}

#[test]
fn each_pair_gives_its_value_and_each_link_is_true() {
    programs::pairs([sizes(), vec![(23, 128)]].concat());
}

#[test]
fn each_half_is_true_on_all_its_bit_strings() {
    for (chain, points) in (4..24usize).flat_map(|n| [(n, 64), (n, 128)]) {
        for s in flags() {
            let half = chain.div_ceil(2);
            // Coin k has the bits of k in its lower half, and those of 5 k + 3, which run through all strings too.
            let bits =
                |k: usize, i: usize| if i < half { k >> i } else { (5 * k + 3) >> (i - half) } & 1 == 1;
            let make = || Slots::new(1 << (half - 2), chain, points, s).expect("within the caps");
            let (run, all) = run(&make, with_bits(&make(), 1, &|k, i| i < chain && bits(k, i)), &|_, _| ());
            let (c, mut forms) = (upper(chain, FAR), vec![[Fp::ZERO; 2]; 1 << half]);
            for (i, &wires) in all[0].view().2.iter().enumerate() {
                for (k, x) in run.world.values(wires).into_iter().enumerate() {
                    let from = if i < half { 0 } else { half };
                    assert_eq!(x.value(), (from..=i).all(|j| bits(k, j)) as u64, "{chain} {s:?} {i} {k}");
                    if i >= half {
                        forms[k] = [0, 1].map(|p| forms[k][p] + c[p][i - half] * x);
                    }
                }
            }
            assert!(forms.iter().all(|f| f[0] * f[0] == f[1]) && forms.iter().any(|f| f[0] != f[1]));
        }
    }
}

/// The join: each count of leading ones in the lower half beside each count in the upper half.
#[test]
fn the_join_is_true_on_all_pairs_of_counts() {
    for (chain, s) in
        (4..24usize).flat_map(|n| [(0, 0), (4, 0), (0, 1)].map(|(f, t)| (n, shape(f, t, [0, 0, 1]))))
    {
        let (low, high) = (chain.div_ceil(2), chain / 2);
        let counts = |k: usize| (k % (low + 1), (k / (low + 1)).min(high));
        let make =
            || Slots::new(((low + 1) * (high + 1)).div_ceil(4), chain, 64, s).expect("within the caps");
        let bit =
            |k: usize, i: usize| if i < low { i < counts(k).0 } else { i - low < counts(k).1 && i < chain };
        let (run, all) = run(&make, with_bits(&make(), 1, &bit), &|_, _| ());
        for (k, e) in run.world.values(all[0].view().1).into_iter().enumerate() {
            let ones = if counts(k).0 < low { counts(k).0 } else { low + counts(k).1 };
            let steps = if ones == chain { FAR } else { ones as u64 * UNITS_PER_LN2 };
            assert_eq!(e.value(), steps + comb(6)[0], "chain {chain}, {s:?}, coin {k}");
        }
    }
}

#[test]
fn each_string_of_a_half_is_true_beside_each_count() {
    programs::strings(sizes());
}

#[test]
fn the_forms_of_squares_are_the_squares_of_the_forms() {
    for index in [6, 7] {
        let c = forms(comb(index));
        let at =
            |x: &[Fp], h: usize| (0..x.len()).filter(|s| s & h == *s).fold(Fp::ZERO, |sum, s| sum + x[s]);
        for (set, h) in (0..8).flat_map(|set| (0..1 << (index - 3)).map(move |h| (set, h))) {
            assert!(at(&c[set][0], h) * at(&c[set][0], h) == at(&c[set][1], h));
            assert!(at(&c[set][0], h) != at(&c[set][1], h), "the control");
        }
    }
}

/// The largest sum of a row of B^2.
fn largest_row(layout: &Layout) -> usize {
    let near = |x: usize| {
        let pairs = (0..layout.pairs()).map(|p| layout.pair(p)).filter(move |p| p.contains(&x));
        pairs.map(move |p| if p[0] == p[1] { (x, 2) } else { (p[0] + p[1] - x, 1) })
    };
    let degree = |x: usize| near(x).map(|n| n.1).sum::<usize>();
    (0..layout.ciphertexts()).map(|x| near(x).map(|(y, w)| w * degree(y)).sum()).max().expect("a ciphertext")
}

fn audit(slots: &Slots, run: &Run) -> Result<(), String> {
    let mut walk = Walk::new(run)?;
    ensure(walk.bare.is_empty(), "a value opens with no mask")?;
    ensure(walk.ordered(&run.rounds, 0..0), "no order of the masks exists")?;
    ensure(walk.read_later(&run.rounds), "a mask is read in its own round or before")?;
    let own = |k: usize| (0..slots.chain + slots.index).map(move |i| slots.source(k, i) as u32);
    let (mut masks, mut sources) = (Vec::new(), Vec::new());
    for k in 0..slots.coins {
        let mut quartet: Vec<u32> = (k / 4 * 4..k / 4 * 4 + 4).flat_map(own).collect();
        quartet.sort_unstable();
        ensure(
            walk.reads(&[slots.plain(k) as u32]) == quartet,
            "a link reads other values than its quartet's",
        )?;
        for m in 0..slots.masks() {
            let read = walk.reads(&[slots.mask(k, m) as u32]);
            ensure(read.iter().all(|c| own(k).any(|x| x == *c)), "a mask hides a value of another coin")?;
            masks.push(slots.mask(k, m));
        }
        masks.push(slots.plain(k));
        sources.extend(own(k).map(|x| slots.layout().square(x as usize)));
    }
    masks.sort_unstable();
    sources.sort_unstable();
    let shown = slots.layout().shown_ranges().iter().cloned().flatten();
    ensure(shown.eq(sources), "the engine opens more than the squares of sources")?;
    let masked = (0..walk.masked.len()).filter(|&c| walk.masked[c] != NONE);
    ensure(masked.eq(masks), "the masks are not those of the places")
}

#[test]
fn each_mask_serves_once_and_only_the_squares_of_sources_open() {
    let rows = |s| sizes().into_iter().map(move |(chain, points)| (2, chain, points, s));
    let small = shapes().into_iter().flat_map(|s| rows(s).chain([(3, 9, 128, s), (2, 12, 64, s)]));
    // These pass the end of a group of each size, and put units of three and of two into larger groups.
    let large = [
        (4_200, 4, 128, shape(7, 0, [3, 1, 1])),
        (4_200, 4, 64, shape(7, 0, [1, 2, 1])),
        (2_100, 4, 64, shape(4, 0, [1, 0, 0])),
        (2, 9, 64, shape(3, 0, [0, 1, 0])),
        (2, 9, 64, shape(4, 0, [0, 0, 1])),
    ];
    for (quartets, chain, points, s) in small.chain(large) {
        let make = || Slots::new(quartets, chain, points, s).expect("within the caps");
        let run = run(&make, World::new(make().layout(), 1, "audit"), &|_, _| ()).0;
        assert_eq!(
            audit(&make(), &run),
            Ok(()),
            "{quartets} quartets, chain {chain}, {points} points, {s:?}"
        );
        assert_eq!(
            largest_row(make().layout()),
            [23, 16, 9, 4][s.groups.iter().take_while(|&&g| g == 0).count()]
        );
    }
}

#[test]
fn the_audit_sees_planted_faults() {
    let make = || Slots::new(2, 13, 128, shape(7, 0, [1, 0, 0])).expect("within the caps");
    let (slots, one) = (make(), |slot: usize| Wires::run(Wire::slot(slot), 1));
    let planted = |at: usize, value: usize, mask: usize| {
        let more = |round: usize, p: &mut Program| {
            if round == at {
                let x = p.combine(one(value), Fp::ONE, one(mask), -Fp::ONE);
                p.open(x);
            }
        };
        audit(&slots, &run(&make, World::new(slots.layout(), 1, "audit"), &more).0)
    };
    let (spare, other, mu, first) = (SLOTS - 1, SLOTS - 2, slots.plain(6), slots.mask(3, 0));
    let fault = |words: &str| Err(words.to_string());
    assert_eq!(planted(3, spare, first), fault("a mask serves twice"));
    assert_eq!(planted(6, spare, mu), fault("a mask serves twice"));
    assert_eq!(planted(3, mu, spare), fault("no order of the masks exists"));
    assert_eq!(
        planted(0, slots.layout().square(first), spare),
        fault("a mask is read in its own round or before")
    );
    assert_eq!(planted(3, other, spare), fault("the masks are not those of the places"));
    assert_eq!(planted(99, other, spare), Ok(()), "the twin passes");
}

#[test]
fn a_zero_square_ends_the_program_and_no_stage_follows_the_last() {
    let make = || Slots::new(1, 13, 128, shape(0, 0, [0; 3])).expect("within the caps");
    for i in [0, 5, 14, 19] {
        let start = |value: i64| {
            let source = make().source(i % 4, i);
            let mut world = World::with(make().layout(), 1, "zero", |x| x[source] = Fp::from_i64(value));
            Squares::new(make(), FAR).stage(&mut world.programs[0])
        };
        assert_eq!([start(0), start(5)], [Err(Abort::OpenedValue), Ok(true)], "{i}");
    }
    // An opened square with no root.
    let (shares, opened) = (vec![Fp::ZERO; SLOTS], make().layout().shown_count());
    let other = (2..).map(Fp::from_i64).find(|x| x.inverse_root().is_none()).expect("a value");
    for (value, end) in [(other, Err(Abort::OpenedValue)), (Fp::ONE, Ok(true))] {
        let mut program = Program::public(make().layout());
        program.take_products(&shares, &[vec![Fp::ONE; 7], vec![value], vec![Fp::ONE; opened - 8]].concat());
        assert_eq!(Squares::new(make(), FAR).stage(&mut program), end);
    }
    let (mut run, mut all) = run(&make, World::new(make().layout(), 1, "end"), &|_, _| ());
    assert_eq!(all[0].stage(&mut run.world.programs[0]), Err(Abort::OutOfTurn));
}

#[test]
fn shapes_that_do_not_fit_are_refused() {
    let fits = |quartets, chain, points, s| Slots::new(quartets, chain, points, s).is_some();
    let plain = shape(0, 0, [0; 3]);
    assert!(fits(1, 4, 64, plain) && fits(1, 23, 128, plain) && fits(1, 9, 128, shape(3, 1, [1, 0, 0])));
    assert!(
        !fits(0, 9, 64, plain) && !fits(1, 3, 64, plain) && !fits(1, 24, 64, plain) && !fits(1, 9, 32, plain)
    );
    assert!(!fits(1, 9, 128, shape(4, 1, [1, 0, 0])) && !fits(1, 9, 128, shape(8, 0, [1, 0, 0])));
    assert!(!fits(1, 9, 128, shape(0, 2, [0; 3])) && !fits(usize::MAX / 2, 9, 128, plain));
    // Units with no place: four bits in a group of three, three in a group of two, and one unit too many.
    assert!(!fits(1, 9, 128, shape(1, 0, [0, 1, 0])) && fits(1, 9, 64, shape(1, 0, [0, 1, 0])));
    assert!(!fits(1, 9, 128, shape(2, 0, [0, 0, 1])) && fits(1, 9, 128, shape(4, 0, [0, 0, 1])));
    assert!(fits(2_048, 4, 64, shape(4, 0, [0, 0, 1])) && !fits(2_049, 4, 64, shape(4, 0, [0, 0, 1])));
    // One cap each: 176 ciphertexts of 57 slots a coin, and 192 pairs.
    assert!(fits(12_647, 14, 128, plain) && !fits(12_648, 14, 128, plain));
    assert!(fits(1, 9, 128, shape(0, 0, [21, 0, 1])) && !fits(1, 9, 128, shape(0, 0, [21, 0, 2])));
    assert!(!fits(1, 9, 128, shape(0, 0, [1 << 62, 0, 0])));
}

/// The choices of calc/variants/_small_pool.py.
#[test]
fn the_choice_is_the_cheapest_shape() {
    for (quartets, chain, points, signers, tree, flags, groups) in [
        (1, 8, 128, 5, 0, 0, [0, 0, 0]),
        (23, 14, 128, 17, 1, 0, [0, 0, 0]),
        (72, 14, 128, 17, 0, 0, [0, 0, 0]),
        (1_148, 14, 128, 17, 0, 7, [1, 0, 0]),
        (2_295, 14, 128, 17, 0, 7, [1, 1, 0]),
        (4_096, 9, 128, 7, 0, 7, [1, 1, 2]),
        (12_285, 14, 128, 17, 0, 7, [3, 3, 6]),
        (612, 22, 64, 17, 0, 7, [0, 1, 0]),
        (612, 22, 64, 17, 1, 3, [0, 1, 0]),
        (12_000, 18, 64, 13, 0, 7, [0, 6, 6]),
        (8_190, 12, 128, 17, 1, 3, [2, 2, 0]),
    ] {
        let found = choose(quartets, chain, points, signers, tree == 1);
        assert_eq!(found, Some(shape(flags, tree, groups)), "{quartets} {chain}");
        assert!(Slots::new(quartets, chain, points, shape(flags, tree, groups)).is_some());
    }
    // One ciphertext holds 284 coins at a chain of 14, or 260 with the tree.
    let size =
        |q, tree| Slots::new(q, 14, 128, shape(0, tree, [0; 3])).expect("slots").layout().ciphertexts();
    assert_eq!([size(71, 0), size(72, 0), size(65, 1), size(66, 1)], [1, 2, 1, 2]);
    assert!(choose(13_654, 14, 128, 17, false).is_none() && choose(1, 14, 128, 129, false).is_none());
    assert!(choose(1, 3, 128, 17, false).is_none());
}

#[test]
fn sessions_give_true_coins_and_the_task_names_the_layout() {
    let (group, keys) = cut(&[0, 2, 4], 2, 14, 5, 64);
    let (mut tasks, mut names) = (Vec::new(), Vec::new());
    for (family, rounds) in [(Family::Kinds, 24), (Family::Squares, 19), (Family::Tree, 16)] {
        let (request, mut crs) = (Request::of(&group, &[0, 2, 4], 40, family), Crs::new());
        request.expand(&mut crs).expect("within the caps");
        let mut meter = Meter::new(5);
        meter.begin(Phase::Offline);
        let (ready, public) = session::<Plain>(&mut meter, &crs, &keys, &request, SEEDS, 0).expect("a pool");
        let views = Vec::from_iter(ready.iter().map(|r| r.view()));
        let coins = (0..200).map(|k| split(sum(&views, |v| v.e[k]).to_u64(), 14, group.follows.far, comb(6)));
        let none = coins.map(|c| c.expect("a coin")).filter(|c| c.0 == 0).count();
        assert!((65..136).contains(&none) && meter.of(Phase::Offline).rounds == rounds, "{family:?} {none}");
        tasks.push((request.clone(), crs, Pool::<Plain>::coordinator(&request).expect("a task").1));
        names.push(public.sid);
    }
    // A party refuses the task of another family, and the same bytes give another name.
    for (a, b) in (0..3).flat_map(|a| (0..3).map(move |b| (a, b))) {
        let start = Pool::<Plain>::party(&tasks[a].1, &keys[0], &tasks[a].0, &tasks[b].2, 0, &[1; 64]);
        assert_eq!(start.err(), (a != b).then_some(Abort::Task));
        assert_eq!(names[a] == names[b], a == b);
    }
    let short = cut(&[0, 1], 2, 3, 2, 64).0;
    assert!(Pool::<Plain>::coordinator(&Request::of(&short, &[0, 1], 1, Family::Kinds)).is_ok());
    assert!(Pool::<Plain>::coordinator(&Request::of(&short, &[0, 1], 1, Family::Squares)).is_err());
}

/// The task holds the shape for the count of quartets and of signers: three of five under a threshold of two, on blocks
/// of six, at sizes where two or five signers give another shape, and at sizes with unlike flags and counts of groups.
#[test]
fn the_task_holds_the_chosen_shape() {
    for (chain, points, blocks, other) in
        [(12, 128, 410, 2), (12, 128, 456, 5), (22, 64, 255, 3), (22, 64, 6_000, 3)]
    {
        let group = cut(&[0, 1, 2], 2, chain, 6, points).0;
        let at =
            |signers| choose((6usize * blocks).div_ceil(4), chain, points, signers, false).expect("a shape");
        assert!(if other == 3 {
            [shape(4, 0, [0, 0, 1]), shape(7, 0, [0, 5, 4])].contains(&at(3))
        } else {
            at(3) != at(other)
        });
        let name = |family, design| {
            let task = Pool::<Plain>::coordinator(&Request::of(&group, &[0, 1, 2], blocks, family));
            Task::read(design, &task.expect("a task").1).expect("a task").name.expect("a name")
        };
        let (mut want, s) = ([0; 64], at(3));
        let bytes =
            [s.cross[0], s.cross[1], s.cross[2], 0, s.groups[0], s.groups[1], s.groups[2]].map(|x| x as u8);
        Draw::new("glaze-joined/squares-task", &[&name(Family::Kinds, DESIGN), &bytes]).fill(&mut want);
        assert_eq!(name(Family::Squares, DESIGN_ON_SQUARES), want, "{blocks}");
    }
}

/// On the lattice engine the final check weighs each round of openings and the links.
#[test]
fn the_final_check_weighs_the_openings() {
    let (group, keys) = cut(&[0, 1], 2, 4, 2, 64);
    let (request, mut crs) = (Request::of(&group, &[0, 1], 1, Family::Squares), Crs::new());
    request.expand(&mut crs).expect("within the caps");
    // Rounds 4 to 6 hold the program's openings, and round 9 the links.
    for at in [99, 4, 6, 9] {
        let mut flip = |round: usize, _: &[Vec<u8>], replies: &mut [Vec<u8>]| {
            replies.iter_mut().filter(|_| round == at).for_each(|r| r[12] ^= 1)
        };
        let ran = changed::<Lattice>(&mut Meter::new(5), &crs, &keys, &request, SEEDS, 0, &mut flip);
        match ran {
            Ok(_) => assert_eq!(at, 99),
            Err((_, _, why)) => assert!(matches!(why, Silence::Aborted(Abort::Openings)), "{at}"),
        }
    }
}

/// The reply on the products of one ciphertext. An opened square times four is still a square, and the final check
/// refuses it. All hidden slots go to the first signer and none to the second, each below the modulus.
#[test]
fn the_reply_on_products_is_weighed_and_counted() {
    let (group, keys) = cut(&[0, 1], 2, 4, 2, 64);
    let (request, mut crs) = (Request::of(&group, &[0, 1], 1, Family::Squares), Crs::new());
    request.expand(&mut crs).expect("within the caps");
    let end = |change: &dyn Fn(usize, &mut Vec<u8>)| {
        let mut third = |round: usize, _: &[Vec<u8>], replies: &mut [Vec<u8>]| {
            replies.iter_mut().enumerate().filter(|_| round == 3).for_each(|(p, r)| change(p, r))
        };
        match changed::<Lattice>(&mut Meter::new(5), &crs, &keys, &request, SEEDS, 0, &mut third) {
            Err((place, round, Silence::Aborted(why))) => Some((place, round, why)),
            ran => ran.map(|_| None).expect("a pool"),
        }
    };
    assert_eq!(end(&|_, _| ()), None);
    // Four coins have ten sources each, and the check reads the reply of round 13.
    let (len, hidden) = (Vector::values(40).len(), Vector::values(SLOTS - 40).len());
    for at in [0, 39] {
        let times_four = |_, reply: &mut Vec<u8>| {
            let mut squares: Vec<Fp> = Vec::new();
            read_into(&reply[..len], &mut squares);
            squares[at] = squares[at] * Fp::from_i64(4);
            reply[..len].copy_from_slice(&write_values(&squares[..40]));
        };
        assert_eq!(end(&times_four), Some((0, 13, Abort::Openings)), "{at}");
    }
    let moved = |at: usize, change: fn(&mut Vec<u8>, usize)| {
        end(&|p, reply| {
            if p == at {
                change(reply, hidden)
            }
        })
    };
    assert_eq!(moved(1, |reply, _| reply.extend([0; 11])), Some((1, 3, Abort::Form)));
    assert_eq!(moved(0, |reply, _| reply.truncate(reply.len() - 11)), Some((0, 3, Abort::Form)));
    assert_eq!(moved(0, |reply, hidden| reply.truncate(reply.len() - hidden)), Some((0, 3, Abort::Form)));
    assert_eq!(
        moved(0, |reply, _| reply.iter_mut().rev().take(6).for_each(|b| *b = 255)),
        Some((0, 3, Abort::Form))
    );
}

/// A reference string that was expanded for one ciphertext serves no pool on two.
#[test]
fn a_string_for_fewer_ciphertexts_is_refused() {
    let (group, keys) = cut(&[0, 1], 2, 14, 5, 64);
    let [small, large] = [1, 80].map(|blocks| Request::of(&group, &[0, 1], blocks, Family::Squares));
    let (task, mut crs) = (Pool::<Plain>::coordinator(&large).expect("a task").1, Crs::new());
    for (expanded, end) in [(&small, Some(Abort::Task)), (&large, None)] {
        expanded.expand(&mut crs).expect("within the caps");
        assert_eq!(Pool::<Plain>::party(&crs, &keys[0], &large, &task, 0, &[1; 64]).err(), end);
    }
}

/// Layouts with crosses on the lattice engine: a group of four, of three under the tree, and of two.
#[test]
fn crossed_layouts_give_true_coins() {
    for (chain, size, blocks, index, family, s) in [
        (14, 1024, 5, 7, Family::Squares, shape(7, 0, [1, 0, 0])),
        (22, 306, 8, 6, Family::Tree, shape(3, 1, [0, 1, 0])),
        (22, 383, 4, 6, Family::Squares, shape(4, 0, [0, 0, 1])),
    ] {
        let ((group, keys), coins) = (cut(&[0, 1, 2], 2, chain, size, 1 << index), size * blocks);
        assert_eq!(choose(coins / 4, chain, 1 << index, 3, s.tree == 1), Some(s));
        let (request, mut crs) = (Request::of(&group, &[0, 1, 2], blocks, family), Crs::new());
        request.expand(&mut crs).expect("within the caps");
        let mut meter = Meter::new(5);
        meter.begin(Phase::Offline);
        let ready = session::<Lattice>(&mut meter, &crs, &keys, &request, SEEDS, 0).expect("a pool").0;
        let program = Squares::new(Slots::new(coins / 4, chain, 1 << index, s).expect("slots"), FAR);
        assert_eq!(meter.of(Phase::Offline).rounds, program.rounds() as u64 + 12);
        let views = Vec::from_iter(ready.iter().map(|r| r.view()));
        let all = (0..coins)
            .map(|k| split(sum(&views, |v| v.e[k]).to_u64(), chain, group.follows.far, comb(index)));
        assert!(all.map(|c| c.expect("a coin")).filter(|c| c.0 == 0).count().abs_diff(coins / 2) < 180);
    }
}

#[test]
fn other_forms_keep_the_layout_by_kinds() {
    let mut group = cut(&[0, 1], 2, 6, 2, 64).0;
    let task = |g: &Group, family| Pool::<Plain>::coordinator(&Request::of(g, &[0, 1], 1, family)).err();
    assert_eq!(task(&group, Family::Squares), None);
    for (kind, level, refused) in
        [(PLAIN, 228, true), (BOUND, 192, true), (LATE, 192, true), (TOSSED, 192, false)]
    {
        group.row.form = Form { kind, level };
        let end = refused.then_some(Abort::Task);
        assert_eq!([task(&group, Family::Kinds), task(&group, Family::Tree)], [None, end]);
    }
}

#[test]
fn a_pool_on_one_ciphertext_signs() {
    let (group, keys) = common::keys::quick(run::SMALL, 0, 4);
    let (request, mut crs) = (Request::of(&group, &keys[0].set, 8, Family::Tree), Crs::new());
    request.expand(&mut crs).expect("within the caps");
    let mut meter = Meter::new(5);
    meter.begin(Phase::Offline);
    let (ready, pool) = session::<Lattice>(&mut meter, &crs, &keys, &request, SEEDS, 0).expect("a pool");
    assert!(meter.of(Phase::Offline).sent.iter().all(|&x| x < 2_520_000));
    let mut signers = run::signers(&group, keys, ready);
    let signed =
        run::sign(&mut meter, &group, &mut signers, &pool, &mut 0, b"m", SEEDS, &mut run::Counts::default());
    harness::stock::assert_verifies(&group.public.pk, &[], b"m", &signed.expect("a signature"));
}

/// The tossed form signs on squares, in two more rounds of the pool, and the task of one family serves no other.
#[test]
fn the_tossed_form_signs_on_squares() {
    let rounds = |form: Form| {
        let (group, keys) = common::keys::quick_in(form, run::SMALL, 0, 4);
        let (request, mut crs) = (Request::of(&group, &keys[0].set, 8, Family::Squares), Crs::new());
        request.expand(&mut crs).expect("within the caps");
        let other =
            Pool::<Plain>::coordinator(&Request::of(&group, &keys[0].set, 8, Family::Tree)).unwrap().1;
        assert!(Pool::<Plain>::party(&crs, &keys[0], &request, &other, 0, &[1; 64]).is_err());
        let mut meter = Meter::new(5);
        meter.begin(Phase::Offline);
        let (ready, pool) = session::<Plain>(&mut meter, &crs, &keys, &request, SEEDS, 0).expect("a pool");
        let (rounds, mut signers) = (meter.of(Phase::Offline).rounds, run::signers(&group, keys, ready));
        let mut counts = run::Counts::default();
        let signed = run::sign(&mut meter, &group, &mut signers, &pool, &mut 0, b"m", SEEDS, &mut counts);
        harness::stock::assert_verifies(&group.public.pk, &[], b"m", &signed.expect("a signature"));
        rounds
    };
    assert_eq!(rounds(Form::TOSSED), rounds(Form::PLAIN) + 2);
}

/// The coordinator alone moves a hidden square that feeds E alone, and takes the move out of the links. The session
/// passes, and this gives the signers on its pool with the links.
fn moved<E: Engine + Send>(
    group: &Arc<Group>,
    keys: Vec<Key>,
    delta: i64,
) -> (Vec<Signer>, Public, Vec<[Link; 4]>) {
    let (set, blocks, form) = (keys[0].set.clone(), 8, group.row.form);
    let (request, mut crs) = (Request::of(group, &set, blocks, Family::Squares), Crs::new());
    request.expand(&mut crs).unwrap();
    let q = request.setting().quartets();
    let (n, points) = (group.row.core.chain, group.row.comb);
    let slots = Slots::new(q, n, points, choose(q, n, points, set.len(), false).unwrap()).unwrap();
    let rounds = Squares::new(Slots::new(q, n, points, slots.shape).unwrap(), 1).rounds();
    let rounds = rounds + 2 * form.tossed() as usize;
    let (list_r, toss_r, link_r) = (4 + rounds, 5 + rounds, 6 + rounds);
    let (mut hub, task) = Pool::<E>::coordinator(&request).unwrap();
    let seeds = SEEDS;
    let (mut parties, mut messages): (Vec<_>, Vec<_>) = (0..set.len())
        .map(|i| {
            Pool::<E>::party(&crs, &keys[i], &request, &task, 0, &seeds.get::<64>("pool", i, 0)).unwrap()
        })
        .unzip();
    let (mut digest, mut sid, mut list, mut lambda) = ([0u8; 64], [0u8; 64], Vec::new(), None);
    let mut at_list = [0u8; 64];
    let (mut ready, mut public) = (Vec::new(), None);
    for round in 0.. {
        for (p, m) in messages.iter().enumerate() {
            hub.take(p, m).unwrap();
        }
        let turn = hub.close(&crs).unwrap();
        let mut common = turn.replies.common(0).to_vec();
        let mut private = Vec::from_iter((0..set.len()).map(|p| turn.replies.private(p).to_vec()));
        if round == 0 {
            sid = moulin_mpc::task::Task::read(DESIGN_ON_SQUARES, &task).unwrap().sid(&common);
            digest = sid;
        }
        if round == 3 {
            let held: Vec<usize> = slots.layout().held(0, set.len()).into_iter().flatten().collect();
            let mut v: Vec<Fp> = Vec::new();
            read_into(&private[0], &mut v);
            v.truncate(held.len());
            // The last mask of a coin serves a term that E alone reads.
            for k in 0..slots.coins {
                let place = slots.layout().square(slots.mask(k, slots.masks() - 1));
                let at = held.iter().position(|&x| x == place).unwrap();
                v[at] = v[at] + Fp::from_i64(2 * delta);
            }
            private[0] = write_values(&v);
        }
        if round == toss_r {
            lambda = Some(glaze_joined::toss::lambda(
                &glaze_joined::listing::toss_seed(request.setting(), &sid, &at_list, &list, &common).unwrap(),
            ));
        }
        if round == link_r {
            let len = Vector::values(4 * q).len();
            let mut v: Vec<Fp> = Vec::new();
            read_into(&common[..len], &mut v);
            v.truncate(4 * q);
            let l: [[glaze_proof::Fp; 4]; 4] = lambda.unwrap();
            for g in 0..q {
                for j in 0..4 {
                    for p in 0..4 {
                        v[4 * g + j] =
                            v[4 * g + j] - Fp::from_i64(l[p][j].to_u64() as i64) * Fp::from_i64(delta);
                    }
                }
            }
            common[..len].copy_from_slice(&write_values(&v));
        }
        digest = moulin_mpc::hash::hash(moulin_mpc::labels::VIEW, &[&digest, &common]);
        if round == list_r {
            (list, at_list) = (common.clone(), digest);
        }
        let done = turn.done.is_some();
        for p in 0..set.len() {
            match parties[p].round(&crs, &[&common[..], &private[p]].concat()) {
                Ok(Step::Send(m)) => messages[p] = m,
                Ok(Step::Done(r)) => ready.push(r),
                Ok(_) => panic!(),
                Err(e) => panic!("party {p} stops in round {round}: {e:?}"),
            }
        }
        if done {
            public = Some(ready[0].public());
            break;
        }
    }
    let views = Vec::from_iter(ready.iter().map(|r| r.view()));
    let true_form = (0..4 * q)
        .filter(|&k| {
            split(
                (sum(&views, |v| v.e[k]) - glaze_proof::Fp::from_i64(delta)).to_u64(),
                n,
                group.follows.far,
                comb(7),
            )
            .is_some()
        })
        .count();
    assert_eq!(true_form, 4 * q);
    (run::signers(group, keys, ready), public.unwrap(), views[0].links.clone())
}

/// How signing ends if the coordinator then lists the true shares of the link.
fn listed<E: Engine + Send>(form: Form, delta: i64) -> Result<Vec<u8>, run::Fail> {
    let (group, keys) = common::keys::quick_in(form, run::SMALL, 0, 4);
    let (mut signers, pool, _) = moved::<E>(&group, keys, delta);
    let mut counts = run::Counts::default();
    run::sign(&mut Meter::new(5), &group, &mut signers, &pool, &mut 0, b"m", SEEDS, &mut counts)
}

/// A step of the signer at a place.
type Act<'a> = &'a dyn Fn(usize, &mut Signer) -> Result<Vec<u8>, Refusal>;

/// The coordinator takes the move out of the share of member at(i) in the list for signer i. This gives the counts of
/// answers on the first three blocks that are called, and the count of signatures.
fn edited(form: Form, t: usize, delta: i64, at: fn(usize) -> usize) -> (Vec<usize>, usize) {
    let (group, keys) = run::small_in(form, t, 2, 0);
    let (mut signers, pool, links) = moved::<Plain>(&group, keys, delta);
    let (mut answers, mut signed) = (Vec::new(), 0);
    for b in 0..pool.blocks {
        let mut all =
            |step: Act| Vec::from_iter(signers.iter_mut().enumerate().filter_map(|(i, s)| step(i, s).ok()));
        let committed = all(&|_, s| s.commit(&commit_request(&pool, b), &[7; 32]));
        let mut block = Block::new(&group, &pool, b, &committed).expect("sums");
        let request = block.reveal_request();
        assert!(block.take_seeds(b"m", &all(&|_, s| run::reveal(s, &request, b"m"))));
        let request = block.score_request((0..2).map(|k| block.steer(k)).collect());
        assert!(block.take_scores(&all(&|_, s| s.score(&request, &[8; 32]))));
        let Some(k) = block.call() else { continue };
        let request = block.prove_request(k);
        let first =
            all(&|_, s| if form.tossed() { s.fix(&request, &[9; 32]) } else { s.prove(&request, &[9; 32]) });
        let shares = Vec::from_iter(first.iter().map(|f| get_fps(&f[..FOUR], 4).expect("a share")));
        let edit = |message: &[u8], i: usize| {
            let others = |j: usize| (0..5).filter(|&p| p != at(i)).fold(Link::ZERO, |x, p| x + shares[p][j]);
            let fit = Vec::from_iter((0..4).map(|j| links[(2 * b + k) / 4][j] - others(j)));
            let (mut out, from) = (message.to_vec(), HEAD + FOUR * at(i));
            out[from..from + FOUR].copy_from_slice(&put_fps(&fit));
            out
        };
        let each = if form.tossed() {
            let request = block.call_request(&first).expect("a call");
            let request = block.open_request(&all(&|i, s| s.call(&edit(&request, i)))).expect("all call");
            block.opened_requests(&all(&|_, s| s.open(&request))).expect("all open")
        } else {
            let each = block.answer_requests(&first).expect("requests");
            Vec::from_iter(each.iter().enumerate().map(|(i, m)| edit(m, i)))
        };
        let responses = all(&|i, s| s.answer(&each[i]));
        signed += block.combine(k, &responses).is_some() as usize;
        answers.push(responses.len());
        if answers.len() == 3 {
            break;
        }
    }
    (answers, signed)
}

/// With a changed share the sum test passes. The proofs refuse where T sign, and where more sign the masks stay on.
#[test]
fn a_changed_share_of_the_link_gives_no_signature() {
    let [next, first]: [fn(usize) -> usize; 2] = [|i| (i + 1) % 5, |i| (i == 0) as usize];
    for (form, t, at, due) in [
        (Form::PLAIN, 5, first, 0),
        (Form::PLAIN, 3, next, 5),
        (Form::TOSSED, 5, first, 0),
        (Form::TOSSED, 3, first, 2),
    ] {
        let ((all, some), (answers, none)) = (edited(form, t, 0, at), edited(form, t, 1, at));
        assert!(some > 0 && all.iter().all(|&x| x == 5), "the twin: {form:?} {t} {all:?}");
        assert!(none == 0 && !answers.is_empty() && answers.iter().all(|&x| x == due), "{t} {answers:?}");
    }
}

#[test]
fn a_moved_hidden_square_is_refused_before_a_response() {
    let refused = |end| matches!(end, Err(run::Fail::Party(_, why)) if format!("{why:?}").contains("Nobody"));
    for form in [Form::PLAIN, Form::TOSSED] {
        assert!(listed::<Plain>(form, 0).is_ok() && refused(listed::<Plain>(form, 1)));
    }
    assert!(refused(listed::<Lattice>(Form::PLAIN, 1)));
}

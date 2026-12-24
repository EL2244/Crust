use super::*;
use crate::layout::{SIGN_SOURCES, placement};
use graupel::dealer::{correlate, key_passes};
use graupel_fhe::dealer::Dealer;
use graupel_fhe::opening::{PRIMES, Ring};
use graupel_fhe::table::{RowKind, main_rows};
use moulin_mpc::program::audit;
use moulin_mpc::testing::World;

/// Runs the program among two parties on a tape. It gives the count of each round's openings, the values that the long
/// row carries, and whether the openings meet the slots.
fn play(name: &str, change: impl Fn(usize, &mut [Fp])) -> Result<(Vec<usize>, Vec<i64>, bool), Abort> {
    play_on(World::new(placement().layout(), 2, name), change)
}

fn play_on(
    mut world: World,
    change: impl Fn(usize, &mut [Fp]),
) -> Result<(Vec<usize>, Vec<i64>, bool), Abort> {
    let placement = placement();
    let mut states = Vec::new();
    for state in world.each(|program| Secrets::new(program, &placement)) {
        states.push(state?);
    }
    let mut counts = Vec::new();
    loop {
        let mut more = true;
        for (state, program) in states.iter_mut().zip(world.programs.iter_mut()) {
            more = state.stage(program)?;
        }
        if !more {
            break;
        }
        let round = counts.len();
        counts.push(world.open_with(|sums| change(round, sums)));
    }
    let hold = world.openings_hold();
    states.pop();
    let kept: Vec<_> =
        states.into_iter().zip(&world.programs).map(|(state, program)| state.keep(program)).collect();
    let value = |k: usize| (kept[0].0.value(0, k) + kept[1].0.value(0, k)).centred();
    Ok((counts, (0..SECRETS + 2).map(value).collect(), hold))
}

#[test]
fn the_program_makes_the_secrets_of_the_specification() {
    let (counts, xi, hold) = play("keygen program", |_, _| ()).unwrap();
    assert!(hold);
    // Table 4, by round from 4 to 17. The sums in Less come as 21, 10, 5, 2 and 1 for each comparison.
    let less = |round: usize, comparisons: usize| comparisons * [21, 10, 5, 2, 1][round];
    let mut due = vec![
        256_971 + 5_632 + 61_440 + 20_160 + 304_640 + 132,
        5_632 + 61_440 + 76_800 + less(0, 6),
        61_440 + 2 * 2_816 + less(1, 6),
        61_440 + 121_856 + 128 + 127 + less(2, 6),
        2 * 61_440 + less(3, 6),
        less(4, 6),
        6,
        2,
    ];
    due.extend((0..5).map(|round| less(round, 4)));
    due.push(2);
    assert_eq!(counts, due);
    // The laws: a share of values other than 0 near 1/16, 1/2 and 1/2, and s on [-4, 4] with mean square 20/3.
    let filled = |x: &[i64]| x.iter().filter(|&&v| v != 0).count() as f64 / x.len() as f64;
    assert!([SK, OK, G].iter().all(|range| xi[range.clone()].iter().all(|v| v.abs() <= 1)));
    assert!((filled(&xi[SK]) - 0.0625).abs() < 0.005, "{}", filled(&xi[SK]));
    assert!((filled(&xi[OK]) - 0.5).abs() < 0.02 && (filled(&xi[G]) - 0.5).abs() < 0.04);
    let mean_square = xi[S].iter().map(|v| v * v).sum::<i64>() as f64 / S.len() as f64;
    assert!(xi[S].iter().all(|v| v.abs() <= 4) && (mean_square - 20.0 / 3.0).abs() < 0.5);
    // The products: each g_j ok in the small ring, a by its sum, and sk^2 by the row that a dealer forms from sk.
    let (ring, p) = (Ring::new(), PRIMES[0] as i64);
    for j in 0..LOCK_KEYS {
        let key = graupel_fhe::dealer::spread(&xi[G][LOCK_KEY * j..LOCK_KEY * (j + 1)]);
        let product = ring.mul(&ring.from_integers(&key), &ring.from_integers(&xi[OK]));
        let product = ring.residues(&product, OPENING);
        assert!(
            (0..OPENING).all(|i| product[i] as i64 == xi[G_OK][OPENING * j + i].rem_euclid(p)),
            "g_{j} ok"
        );
    }
    let a = correlate(&xi[S], &xi[S], SECOND_WEIGHT);
    assert_eq!(xi[A], a[..GAMMA]);
    let row = main_rows().into_iter().find(|row| row.kind == RowKind::Relinearize).unwrap();
    let (zeros, gamma) = (vec![0; MAIN], vec![0; GAMMA]);
    let half = vec![0; row.primes.len() * MAIN];
    let formed = Dealer::new(&xi[SK], &xi[OK], &xi[S], &gamma).stored(&row, &half, &zeros);
    assert!(formed == Dealer::linear(&xi[SK], &xi[SK2], &xi[OK], &xi[S], &gamma).stored(&row, &half, &zeros));
    // The bits meet the tests in the clear.
    let norm: i64 = xi[SK2].iter().map(|v| v * v).sum();
    let key = FIRST_WEIGHT * a[0] + a[1..GAMMA].iter().map(|v| v * v).sum::<i64>();
    assert_eq!(
        xi[SECRETS..],
        [(norm as u64 <= CAPS[0]) as i64, (key as u64 <= CAPS[1]) as i64],
        "{norm} {key}"
    );
    assert!(xi[SECRETS + 1] == 0 || key_passes(&xi[S]));
    println!("norm of sk^2 {:.0}, key value {key}", (norm as f64).sqrt());
}

#[test]
fn a_false_opening_fails_the_final_sum() {
    // The twin is the honest run above.
    let (_, _, hold) = play("keygen program", |round, sums| {
        if round == 4 {
            sums[70_000] = sums[70_000] + Fp::ONE;
        }
    })
    .unwrap();
    assert!(!hold);
}

/// The openings of rounds 10 and 11, counted from round 4: the candidates' bits and the two masked values.
const RANGES: usize = 6;
const MASKED: usize = 7;

#[test]
fn a_source_of_zero_gives_no_sign() {
    // The twin is the honest run above. The sources are those of sk, of the last candidate bit and of a thinning.
    let (placement, name) = (placement(), "keygen program");
    let mut world = World::new(placement.layout(), 2, name);
    let program = &mut world.programs[0];
    let free = placement.free(program, SOURCES, 0, SIGN_SOURCES);
    let twins = placement.twins(program, BY_SIGNS, 0, 3 * MAIN)[0];
    let wires = [program.at(free, 0), program.at(free, SIGN_SOURCES - 1), program.at(twins, 3 * MAIN - 1)];
    for wire in wires {
        let world = World::with(placement.layout(), 2, name, |slots| slots[wire.0 as usize] = Fp::ZERO);
        assert_eq!(play_on(world, |_, _| ()).err(), Some(Abort::OpenedValue));
    }
}

#[test]
fn two_candidates_must_open_as_in_range() {
    let with = |bits: [i64; CANDIDATES]| {
        let set = |round, sums: &mut [Fp]| {
            if round == RANGES {
                sums.copy_from_slice(&bits.map(Fp::from_i64));
            }
        };
        play("keygen program", set).err()
    };
    assert_eq!(with([0, 0, 0, 0, 1, 1]), None);
    assert_eq!(with([0, 0, 0, 0, 0, 1]), Some(Abort::FewCandidates));
    assert_eq!(with([0; CANDIDATES]), Some(Abort::FewCandidates));
    assert_eq!(with([1, 1, 0, 0, 0, 2]), Some(Abort::OpenedValue));
}

#[test]
fn each_bit_turns_at_its_cap() {
    let (_, xi, _) = play("keygen program", |_, _| ()).unwrap();
    let norm: i64 = xi[SK2].iter().map(|v| v * v).sum();
    let key = 171_500 * xi[A.start] + xi[A][1..].iter().map(|v| v * v).sum::<i64>();
    let bits = |change: &dyn Fn(&mut [Fp])| {
        let set = |round, sums: &mut [Fp]| {
            if round == MASKED {
                change(sums);
            }
        };
        play("keygen program", set).unwrap().1[SECRETS..].to_vec()
    };
    // A change of an opening moves the tested value by as much.
    let room = [15_000 * 15_000 - norm, 82_261_899_999 - key];
    let moved = |more: [i64; 2]| {
        bits(&|sums| (0..2).for_each(|i| sums[i] = sums[i] + Fp::from_i64(room[i] + more[i])))
    };
    assert_eq!([moved([0, 1]), moved([1, 0])], [[1, 0], [0, 1]]);
    // An opening below the cap, where the interval of the mask wraps around P.
    assert_eq!(bits(&|sums| sums.fill(Fp::from_i64(5))), [0, 0]);
}

#[test]
fn each_mask_serves_once_and_each_source_one_role() {
    let (placement, mut world) = (placement(), World::new(placement().layout(), 1, "audit"));
    let mut own = world.each(|program| Secrets::new(program, &placement).unwrap());
    let run = audit::play(world, |i, program| own[i].stage(program).unwrap(), |_| ());
    let (mut walk, sets) = (audit::Walk::new(&run).unwrap(), placement.rows());
    assert!(walk.ordered(&run.rounds, 0..0), "an order of the masks exists");
    walk.rows(&sets).unwrap();
    // Six bits of candidates and two sums open with no mask, and each sum stands under a candidate of its own.
    let bare = walk.bare.clone();
    assert_eq!(bare.len(), CANDIDATES + 2);
    let candidates = Vec::from_iter(bare[..CANDIDATES].iter().map(|&j| walk.reads(&[walk.opened[j][0]])));
    let under = [CANDIDATES, CANDIDATES + 1].map(|k| {
        let direct = walk.direct(walk.opened[bare[k]][0]);
        assert_eq!(audit::common(&walk.reads(&direct[..1]), &candidates.concat()), 0);
        let mask = walk.reads(&direct[1..]);
        candidates.iter().position(|candidate| *candidate == mask).expect("a candidate masks the sum")
    });
    assert_ne!(under[0], under[1]);
    // The four keys and the candidates read separate sources, and no step reads a bare mask or a small row.
    let mut all = candidates.concat();
    for (range, each) in [(SK, 5), (OK, 2), (G, 2), (S, 2)] {
        let read = walk.reads(&Vec::from_iter(range.clone().map(|k| sets[LONG].mask(0, k).0)));
        assert_eq!(read.len(), each * range.len());
        all.extend(read);
    }
    all.sort_unstable();
    assert!(all.windows(2).all(|w| w[0] < w[1]), "no source serves twice");
    let bare_masks = (SECRETS + 2..sets[LONG].masks()).map(|k| sets[LONG].mask(0, k));
    let small = (0..3 * sets[SMALL].rows()).map(|i| sets[SMALL].mask(i / 3, i % 3));
    assert!(bare_masks.chain(small).all(|wire| walk.masked[wire.0 as usize] == audit::NONE));
}

//! The audit of moulin-mpc on whole plays of the program, the counts of its openings, and the values of its nonces and
//! of its noise.
use moulin_core::dist::{CELLS, THRESHOLDS};
use moulin_core::field::P;
use moulin_core::ntt::{forward, inverse};
use moulin_lines::clear;
use moulin_lines::paley::Paley;
use moulin_lines::profile::{KINDS, Profile};
use moulin_mpc::program::audit::{NONE, Run, Walk, common, ensure, play, without};
use moulin_mpc::program::outside::Linear;
use moulin_mpc::testing::World;

use super::*;
use crate::suite::{Eighteen, SMALL, Suite, Ten};

fn toss() -> Coin {
    Coin::on([1; 64], 1, [2; 64])
}

fn placed<S: Suite>() -> Placement {
    Placement::new(&S::PROFILE, S::STACKS)
}

/// A run at one holder. more opens further values after the last round.
fn block(
    placement: &Placement,
    change: impl FnOnce(&mut [Fp]),
    more: impl Fn(&mut Program),
) -> (Run, Vec<BlockProgram>) {
    let (mut world, mixer) =
        (World::with(placement.layout(), 1, "audit", change), Arc::new(Mixer::new(placement.profile())));
    let mut own = world.each(|p| BlockProgram::new(p, placement, &mixer, &toss(), &SMALL).unwrap());
    let mut ended = [false; 2];
    let stage = |i: usize, program: &mut Program| {
        let staged = own[i].stage(program).unwrap();
        if staged || ended[i] {
            return staged;
        }
        ended[i] = true;
        more(program);
        true
    };
    (play(world, stage, |_| ()), own)
}

/// The sources that the entry of each kept line must read: two own signs, and each point of weight other than 0.
fn line_counts(p: &Profile) -> Vec<usize> {
    let kinds = (0..p.directions * p.plane()).map(|i| p.kind(i / p.plane(), i % p.plane()));
    let count = |kind| 2 + (0..p.levels).filter(|&k| p.weight(kind, k) != 0).count();
    kinds.filter(|&kind| kind < KINDS).map(count).collect()
}

/// L3 and L5 on a whole play: each mask serves once and in an order, and each source has one role. It gives the count
/// of void attempts.
fn audit(placement: &Placement, run: &Run) -> Result<usize, String> {
    let (mut walk, sets, profile) = (Walk::new(run)?, placement.rows(), placement.profile());
    let attempts = profile.attempts;
    ensure(walk.ordered(&run.rounds, 0..0), "no order of the masks exists")?;
    ensure(walk.read_later(&run.rounds), "a mask is read in the round of its tie")?;
    walk.rows(&sets)?;
    let bits: Vec<_> = walk.bare.clone().iter().map(|&j| walk.reads(&[walk.opened[j][0]])).collect();
    ensure(bits.len() == 2 * attempts, "two values an attempt open with no mask")?;
    ensure(bits.iter().all(|b| walk.sources(b) == [CANDIDATE_BITS, 0]), "a bit does not read 44 sources")?;
    let (entries, mixed) = walk.outside(1);
    for (&entry, count) in entries.iter().zip(line_counts(profile)) {
        let read = walk.reads(&[entry]);
        ensure(walk.sources(&read) == [count, 0], "an entry reads another count of sources")?;
    }
    let lines = walk.reads(&entries);
    ensure(walk.sources(&lines) == [profile.outer(), 0], "the lines read another count of sources")?;
    // A comparison with a multiple of 2 or of 4 does not read the lowest bit or the two lowest bits. The last number
    // meets an odd threshold too.
    let unread = (0..NUMBERS - 1).map(|i| NOISE[i].trailing_zeros().min(2) as usize).sum::<usize>();
    let low = NUMBERS * NUMBER_BITS + NOISE_BITS - unread;
    let (mut roles, mut void) = ([bits.clone(), vec![lines]].concat(), 0);
    for a in 0..attempts {
        let masks =
            |set: &Placed, range: core::ops::Range<usize>| Vec::from_iter(range.map(|k| set.mask(0, k).0));
        let (test, cells, cover) = (&sets[1 + 3 * a], &sets[2 + 3 * a], &sets[2 + 3 * attempts + a]);
        let nonce = walk.reads_beside(&masks(test, 0..COORDINATES), mixed.clone());
        ensure(walk.sources(&nonce) == [COORDINATES, 0], "a nonce reads another count of last signs")?;
        let product = walk.reads_beside(&masks(test, COORDINATES..COORDINATES + N), mixed.clone());
        let due = walk.sources(&product) == [COORDINATES; 2] && common(&product, &nonce) == COORDINATES;
        ensure(due, "u reads other values")?;
        roles.push(nonce);
        let all = walk.reads(&Vec::from_iter((0..cover.rows()).map(|r| cover.mask(r, 0).0)));
        ensure(walk.sources(&all) == [0, 3], "a cover reads more than three free masks")?;
        let last = test.mask(0, test.masks() - 1).0;
        if walk.masked[last as usize] == NONE {
            void += 1;
            continue;
        }
        let (noise, cell) = (walk.reads(&[last]), walk.reads(&masks(cells, 0..cells.masks())));
        let own = bits[2 * a..2 * a + 2].iter().find(|b| common(b, &noise) == CANDIDATE_BITS);
        let own = own.ok_or("the noise takes no candidate of its attempt")?;
        ensure(cell.len() == 7 && common(&cell, own) == 7, "the cell reads more than seven bits of r")?;
        ensure(walk.sources(&noise) == [low + CANDIDATE_BITS, 0], "the noise reads other sources")?;
        roles.push(without(&noise, own));
    }
    let mut all = roles.concat();
    all.sort_unstable();
    ensure(all.windows(2).all(|w| w[0] < w[1]), "a source serves twice")?;
    Ok(void)
}

/// The nonces that the test rows carry, as integers.
fn carried(kept: &[(usize, AttemptRows)]) -> Vec<(usize, Vec<i64>)> {
    let nonce = |rows: &AttemptRows| {
        let mut x = Vec::from_iter((0..COORDINATES).map(|k| rows.test.value(0, k)));
        x.chunks_mut(N).for_each(inverse);
        x.iter().map(|x| x.centred()).collect()
    };
    kept.iter().map(|(a, rows)| (*a, nonce(rows))).collect()
}

/// The rows of the noise: a number, the threshold that Table 3 of the specification of signs on lines gives for 18
/// directions, and the power of 2 that E gains if the number lies below it.
#[rustfmt::skip]
const TABLE: [(usize, u64, u32); 13] = [
    (0, 35_171_180_431_874, 31), (1, 35_157_988_778_625, 32), (2, 35_131_605_498_088, 33), (3, 35_078_839_144_703, 34),
    (4, 34_973_308_099_424, 35), (5, 34_762_259_299_995, 36), (6, 34_340_268_004_762, 37), (7, 33_497_135_030_854, 38),
    (8, 31_817_640_115_096, 39), (9, 28_512_002_006_738, 40), (10, 22_302_893_581_649, 41), (11, 14_593_915_081_228, 42),
    (11, 2_585_452_528_077, 42),
];

/// The slots of the sources of each attempt's bits: twelve numbers of 46 bits, 124 low bits, and two candidates of 44.
fn bit_sources(placement: &Placement) -> Vec<Vec<usize>> {
    let mut program = Program::public(placement.layout());
    let sources = |a| {
        let bits = placement.attempt_bits(&mut program, a, 0, 764);
        Vec::from_iter((0..764).map(|i| program.at(bits, i).0 as usize))
    };
    (0..placement.profile().attempts).map(sources).collect()
}

/// Whether the kept attempts are those with a candidate below P, and each carries E + r for the first such candidate r
/// and the indicators of r's cell. E is formed in the clear from the signs of the sources and these rows.
fn carries_noise(
    placement: &Placement,
    run: &Run,
    kept: &[(usize, AttemptRows)],
    table: &[(usize, u64, u32); 13],
) -> bool {
    let number = |slots: &[usize]| {
        slots.iter().rev().fold(0, |x, &slot| 2 * x + (run.world.slots[slot].centred() > 0) as u64)
    };
    let due = bit_sources(placement).into_iter().enumerate().filter_map(|(a, at)| {
        let high =
            table.iter().map(|&(u, threshold, e)| ((number(&at[46 * u..][..46]) < threshold) as u64) << e);
        let e = high.chain(at[552..676].chunks(31).map(number)).sum::<u64>();
        let r = at[676..].chunks(44).map(number).find(|&r| r < P)?;
        Some((
            a,
            Fp::reduce(e + r),
            Vec::from_iter((0..CELLS).map(|j| Fp::reduce((r >> 37 == j as u64) as u64))),
        ))
    });
    due.eq(kept.iter().map(|(a, rows)| {
        (*a, rows.test.value(0, NOISE_AT), Vec::from_iter((0..CELLS).map(|j| rows.cells.value(0, j))))
    }))
}

/// Whether each test row carries u, the sum over the polynomials b of the scale times slot k of x_b times slot 255 - k
/// of the key's mask m_b.
fn carries_u(placement: &Placement, run: &Run, stages: BlockProgram) -> bool {
    let mut program = Program::public(placement.layout());
    let masks = stages.loading.m(&mut program, &stages.sets);
    let mut m = Vec::from_iter((0..COORDINATES).map(|k| run.world.slots[program.at(masks, k).0 as usize]));
    m.chunks_mut(N).for_each(forward);
    stages.keep(&run.world.programs[0]).attempts.iter().all(|(_, rows)| {
        let term = |b: usize, k: usize| {
            Fp::from_i64(SMALL.scale(b)) * rows.test.value(0, N * b + k) * m[N * b + N - 1 - k]
        };
        let u = |k: usize| (0..POLYNOMIALS).fold(Fp::ZERO, |sum, b| sum + term(b, k));
        (0..N).all(|k| rows.test.value(0, COORDINATES + k) == u(k))
    })
}

/// The nonces by the definition over the integers, from the signs of the sources.
fn defined(placement: &Placement, run: &Run, toss: &Coin) -> Vec<i64> {
    let (mut program, profile) = (Program::public(placement.layout()), placement.profile());
    let sources = [placement.line_sources(&mut program), placement.last_signs(&mut program)[0]];
    let value = |wires: Wires| {
        Vec::from_iter((0..wires.len()).map(|i| run.world.slots[program.at(wires, i).0 as usize]))
    };
    let values = sources.map(value).concat();
    let secret = values.iter().map(|a| if a.centred() > 0 { 1 } else { -1 }).collect();
    let signs = clear::Signs { secret, public: Lines::new(*profile, toss).public().to_vec() };
    clear::nonces(profile, &Paley::new(profile.lines()), &signs)
}

/// The audit, the counts by round and the values on one play.
fn whole<S: Suite>(copies: usize) {
    let placement = placed::<S>();
    let (mut run, mut stages) = block(&placement, |_| (), |_| ());
    let (na, lines) = (S::PROFILE.attempts, S::PROFILE.lines());
    let live = na - audit(&placement, &run).unwrap();
    let counts = Vec::from_iter(run.rounds.windows(2).map(|w| w[1][1] - w[0][1]));
    assert_eq!(run.rounds[0][1], S::PROFILE.signs() + 764 * na);
    assert_eq!(counts[0], 8_835 + 2 * 2_946 + copies + 2 * lines + (3_315 + 128 + 426 + 320) * na);
    assert_eq!(counts[1..6].iter().sum::<usize>(), 2_946 + (2_816 + 2_816 + 256 + 611 + 234) * na);
    assert_eq!((counts[6], counts[7]), (2 * na, 121 * live));
    assert!(run.world.openings_hold());
    let kept = stages.swap_remove(0).keep(&run.world.programs[0]).attempts;
    assert!(carries_noise(&placement, &run, &kept, &TABLE));
    let (got, due) = (carried(&kept), defined(&placement, &run, &toss()));
    assert!(
        got.len() == live && got.iter().all(|(a, x)| x[..] == due[COORDINATES * a..COORDINATES * (a + 1)])
    );
    // Control: under another coin the definition gives other nonces.
    let other = defined(&placement, &run, &Coin::on([1; 64], 1, [3; 64]));
    assert!((0..due.len()).filter(|&v| due[v] == other[v]).count() < due.len() / 1_000);
    // moulin-mpc sets aside 50,000 shares for each unit that the layout names, and for four more. A longer program would
    // hold two copies of all shares while it grows.
    let (layout, next) = (placement.layout(), run.world.programs[0].sum(&[]).0 as usize);
    assert!(next <= layout.products().end + 1 + 50_000 * (layout.attempts + 4));
}

#[test]
fn a_small_block_passes_the_audit_and_gives_the_defined_nonces() {
    whole::<Ten>(28_160);
}

#[test]
fn the_block_passes_the_audit_and_gives_the_defined_nonces() {
    whole::<Eighteen>(135_168);
}

/// A copy that carries another entry would void the rejection test while signatures still verify.
#[test]
fn each_triple_of_copies_carries_the_entries_that_its_attempts_read() {
    let holds = |mut placement: Placement, plant: Option<usize>| {
        plant.into_iter().for_each(|triple| placement.move_entry(triple));
        let (run, mut stages) = block(&placement, |_| (), |_| ());
        carries_u(&placement, &run, stages.swap_remove(0))
    };
    assert!(
        holds(placed::<Ten>(), None) && !holds(placed::<Ten>(), Some(0)) && !holds(placed::<Ten>(), Some(1))
    );
    assert!(holds(placed::<Eighteen>(), None) && !holds(placed::<Eighteen>(), Some(3)));
}

/// Sets the four top bits of both candidates of an attempt, which makes it void.
fn voided(placement: &Placement, attempt: usize) -> impl FnOnce(&mut [Fp]) {
    let mut program = Program::public(placement.layout());
    let first = NUMBERS * NUMBER_BITS + NOISE_BITS;
    let bits = placement.attempt_bits(&mut program, attempt, first, 2 * CANDIDATE_BITS);
    let top =
        Vec::from_iter((0..8).map(|i| program.at(bits, CANDIDATE_BITS * (i / 4) + 40 + i % 4).0 as usize));
    move |slots| top.iter().for_each(|&c| slots[c] = Fp::from_i64(5))
}

#[test]
fn a_void_attempt_is_dropped() {
    let placement = placed::<Ten>();
    let left = |(run, mut stages): (Run, Vec<BlockProgram>)| {
        let kept = stages.swap_remove(0).keep(&run.world.programs[0]).attempts;
        (audit(&placement, &run).unwrap(), Vec::from_iter(kept.iter().map(|attempt| attempt.0)))
    };
    assert_eq!(left(block(&placement, |_| (), |_| ())), (0, Vec::from_iter(0..10)));
    assert_eq!(left(block(&placement, voided(&placement, 9), |_| ())), (1, Vec::from_iter(0..9)));
    assert_eq!(left(block(&placement, voided(&placement, 0), |_| ())), (1, Vec::from_iter(1..10)));
}

/// Turns the sources at these slots so that their signs give the bits of a number.
fn plant(slots: &mut [Fp], at: &[usize], number: u64) {
    for (j, &slot) in at.iter().enumerate() {
        let size = Fp::from_i64(slots[slot].centred().abs());
        slots[slot] = if number >> j & 1 == 1 { size } else { -size };
    }
}

/// Each number lies just below its threshold in one attempt and on it in another, and so do the candidates at P.
#[test]
fn the_noise_and_the_mask_change_at_their_thresholds() {
    let placement = placed::<Ten>();
    let at = bit_sources(&placement);
    let borders = |slots: &mut [Fp]| {
        for (a, (u, threshold, _)) in
            (0..4).flat_map(|a| TABLE[..12 + a / 2].iter().map(move |row| (a, *row)))
        {
            plant(slots, &at[a][46 * u..][..46], threshold - 1 + a as u64 % 2);
        }
        for (a, candidates) in [(4, [P, P - 1]), (5, [P - 1, 0]), (6, [P, P]), (7, [(1 << 44) - 1, 1 << 37])]
        {
            plant(slots, &at[a][676..720], candidates[0]);
            plant(slots, &at[a][720..], candidates[1]);
        }
    };
    let (run, mut stages) = block(&placement, borders, |_| ());
    let kept = stages.swap_remove(0).keep(&run.world.programs[0]).attempts;
    assert!(kept.iter().map(|attempt| attempt.0).eq((0..10).filter(|&a| a != 6)));
    assert!(carries_noise(&placement, &run, &kept, &TABLE));
    // Controls: the thresholds of a batch give other values, and so does a move of any one threshold by 1.
    assert!(!carries_noise(&placement, &run, &kept, &THRESHOLDS));
    for (row, up) in (0..26).map(|i| (i / 2, i % 2 == 0)) {
        let mut moved = TABLE;
        moved[row].1 = if up { moved[row].1 + 1 } else { moved[row].1 - 1 };
        assert!(!carries_noise(&placement, &run, &kept, &moved));
    }
}

#[test]
fn the_audit_sees_planted_faults() {
    let profile = Ten::PROFILE;
    let shared = |from, to| {
        let mut placement = placed::<Ten>();
        placement.reuse_free(from, to);
        audit(&placement, &block(&placement, |_| (), |_| ()).0)
    };
    // A point twice, a point as an own sign, an own sign twice, and a point in the noise of an attempt.
    let (points, second, outer) = (profile.points(), profile.second(), profile.outer());
    for (from, to) in [(5, 20_000), (5, points + 9), (points + 9, second + 70), (77, outer + 580)] {
        assert!(shared(from, to).is_err());
    }
    let placement = placed::<Ten>();
    let more = |open: &dyn Fn(&mut Program)| audit(&placement, &block(&placement, |_| (), open).0);
    // A second opening under the mask of a short sum or under a copy, and the opening of a carried sum with no mask.
    let twice = |p: &mut Program| {
        let (mask, free) = (placement.entry_masks(p)[0].slice(3, 4), placement.rows()[3].mask(0, 0));
        let x = p.combine(Wires::run(free, 1), Fp::ONE, mask, -Fp::ONE);
        p.open(x);
    };
    let bare = |p: &mut Program| {
        let mask = placement.entry_masks(p)[1];
        let x = p.sum(&[p.at(mask, 3).times(Fp::from_i64(2))]);
        p.open(Wires::run(x, 1));
    };
    let copy = |p: &mut Program| {
        let (mask, free) = (placement.copies().0[28_000], placement.rows()[3].mask(0, 0));
        let x = p.combine(Wires::run(free, 1), Fp::ONE, Wires::run(mask, 1), -Fp::ONE);
        p.open(x);
    };
    // Two new ties in one round, of which the second reads the mask of the first.
    let early = |p: &mut Program| {
        let [a, b, c] = [0, 1, 2].map(|k| Wires::run(placement.rows()[3].mask(0, k), 1));
        p.open_masked(a, b);
        p.open_masked(b, c);
    };
    assert!([more(&twice), more(&copy)].iter().all(|found| *found == Err("a mask serves twice".into())));
    assert_eq!(more(&early), Err("a mask is read in the round of its tie".into()));
    assert!(more(&bare).is_err());
}

/// A map whose transpose drops one input.
struct Blind(Mixer);

impl Linear for Blind {
    fn apply(&self, inputs: &[Fp]) -> moulin_core::secret::Secret<Vec<Fp>> {
        self.0.apply(inputs)
    }

    fn transpose(&self, outputs: &[Fp]) -> Vec<Fp> {
        let mut weights = self.0.transpose(outputs);
        weights[7] = Fp::ZERO;
        weights
    }

    fn reads(&self, output: usize) -> Option<Vec<usize>> {
        self.0.reads(output)
    }
}

/// The final check reads through the mixer: a false opened value fails it, and so does a false transpose.
#[test]
fn the_weights_pass_through_the_maps() {
    fn holds(map: impl Linear + 'static, shift: Fp) -> bool {
        let (placement, map) = (placed::<Ten>(), Arc::new(map));
        let mut world = World::new(placement.layout(), 2, "maps");
        world.each(|p| {
            let [left, right] = placement.entry_masks(p);
            let mixed = p.outside(left, Ten::PROFILE.coordinates(), map.clone());
            p.open_masked(mixed, right.slice(0, mixed.len()));
        });
        world.open_with(|sums| sums[11] = sums[11] + shift);
        world.openings_hold()
    }
    let mixer = || Mixer::new(&Ten::PROFILE);
    assert!(holds(mixer(), Fp::ZERO) && !holds(mixer(), Fp::ONE));
    assert!(!holds(Blind(mixer()), Fp::ZERO));
}

/// tests/lies.rs has the squares that have no root.
#[test]
fn a_zero_source_is_refused() {
    let (placement, mixer) = (placed::<Ten>(), Arc::new(Mixer::new(&Ten::PROFILE)));
    let mut public = Program::public(placement.layout());
    let sources = [
        placement.line_sources(&mut public),
        placement.last_signs(&mut public)[0],
        placement.attempt_bits(&mut public, 0, 0, 46),
        placement.attempt_bits(&mut public, 4, 552, 124),
        placement.attempt_bits(&mut public, 9, 676, 88),
    ];
    let starts = |zero: Option<usize>| {
        let change = |slots: &mut [Fp]| zero.into_iter().for_each(|c| slots[c] = Fp::ZERO);
        let mut world = World::with(placement.layout(), 1, "zero", change);
        world.each(|p| BlockProgram::new(p, &placement, &mixer, &toss(), &SMALL).err())
    };
    assert_eq!(starts(None), [None; 2]);
    for wires in sources {
        let last = public.at(wires, wires.len() - 1).0 as usize;
        assert_eq!(starts(Some(last)), [Some(Abort::OpenedValue); 2]);
    }
}

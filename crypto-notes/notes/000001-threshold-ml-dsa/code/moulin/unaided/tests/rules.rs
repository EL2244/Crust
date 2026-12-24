//! Rules L2 to L5 of the engine's specification (section 5.3), on the formulas and openings of the three programs in
//! each layout, with planted faults that the checks must find. The checks see which slots a formula reads. That it reads
//! the right product of a row, and what a party keeps after the last round, is held against values in provenance.rs.
use std::collections::BTreeSet;
use std::ops::Range;

use moulin_core::dist::{BLOCK, CANDIDATE_BITS, COORDINATES};
use moulin_core::field::Fp;
use moulin_core::fips::LEN_L;
use moulin_core::params::{FIPS_SMALL, KeyDist, Params, WIDE_SMALL};
use moulin_mpc::layout::SLOTS;
use moulin_mpc::program::audit::{NONE, Run, Walk, common, play};
use moulin_mpc::program::{Program, Wire, Wires};
use moulin_mpc::testing::World;
use moulin_mpc::toss::Coin;
use moulin_unaided::batch::program::BatchProgram;
use moulin_unaided::keygen::program::KeygenProgram;
use moulin_unaided::placement::*;
use moulin_unaided::reshare::program::ReshareProgram;

#[derive(Clone, Copy)]
enum Kind {
    Keygen(Params),
    Reshare,
    Batch(usize),
}

/// One round of a program at the party or the coordinator with this number.
type Stage<'a> = Box<dyn FnMut(usize, &mut Program) -> bool + 'a>;

/// A layout, with its slots by what the rules ask of them.
struct Roles {
    kind: Kind,
    placement: Placement,
    /// Sources of signs, whose squares open.
    signs: Vec<usize>,
    /// Those among them that enter both weighted sums of an entry. One formula reads each of the others.
    weighted: BTreeSet<usize>,
    /// Sources of trits, first keys, bare masks, m and m'', which are never the mask of a tie.
    kept: Vec<usize>,
    /// The values bl, which C9's sums alone read.
    blinds: Vec<usize>,
    /// All other values.
    rest: Vec<usize>,
    /// The values R that C9's sums read beside bl, which in a resharing are M.
    dealt: Vec<usize>,
    /// The slots of pairs that multiply two values which belong together.
    products: BTreeSet<usize>,
}

impl Roles {
    fn new(kind: Kind) -> Self {
        let placement = match kind {
            Kind::Keygen(params) => Placement::keygen(params.key),
            Kind::Reshare => Placement::reshare(),
            Kind::Batch(attempts) => Placement::batch(attempts),
        };
        let (p, mut program) = (&placement, Program::public(placement.layout()));
        let program = &mut program;
        let (mut signs, mut kept, mut blinds, mut rest) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let (mut twins, mut squared, mut weighted) = (Vec::new(), Vec::new(), Vec::new());
        match kind {
            Kind::Keygen(params) => {
                signs.push(p.quotient_bits(program));
                signs.extend((0..KEY_CANDIDATES).map(|c| p.candidate_bits(program, c)));
                if params.key == KeyDist::Wide {
                    signs.push(p.key_signs(program));
                } else {
                    let [sources, masks] = p.trit_sources(program);
                    kept.push(sources);
                    rest.push(masks);
                    twins.push([masks, sources]);
                    squared.push(sources);
                }
                blinds.push(p.sum_masks(program));
                twins.push(p.gram_masks(program));
                squared.push(p.test_masks(program));
                rest.extend([p.dealt_masks(program), p.test_masks(program)]);
                rest.extend(p.gram_masks(program));
            }
            Kind::Reshare => {
                kept.push(p.mac_masks(program));
                blinds.push(p.sum_masks(program));
            }
            Kind::Batch(attempts) => {
                kept.push(p.mac_masks(program));
                rest.push(program.list(&p.copies().0));
                for b in 0..attempts / 4 {
                    let (entry, last) = (p.entry_masks(program, b), p.last_signs(program, b));
                    signs.extend((0..BLOCK_RUNS).map(|j| p.block_run(program, b, j)));
                    weighted.extend((0..14).map(|j| p.block_run(program, b, j)));
                    signs.push(last[0]);
                    rest.extend(entry.into_iter().chain([last[1]]));
                    twins.extend([entry, last]);
                }
                for a in 0..attempts {
                    signs.push(p.attempt_bits(program, a, 0, 764));
                    rest.push(p.noise_masks(program, a));
                    squared.push(p.noise_masks(program, a));
                }
            }
        }
        let dealt = if let Kind::Keygen(_) = kind { p.dealt_masks(program) } else { p.mac_masks(program) };
        let slots = |all: &[Wires]| {
            Vec::from_iter(
                all.iter()
                    .flat_map(|&w| (0..w.len()).map(move |i| (w, i)))
                    .map(|(w, i)| program.at(w, i).0 as usize),
            )
        };
        let [signs, mut kept, blinds, mut rest, squared] =
            [&signs, &kept, &blinds, &rest, &squared].map(|all| slots(all));
        let (layout, sets, weighted) = (p.layout(), p.rows(), BTreeSet::from_iter(slots(&weighted)));
        let mut products = BTreeSet::from_iter(squared.iter().map(|&x| layout.square(x)));
        for [left, right] in twins {
            products
                .extend(slots(&[left]).into_iter().zip(slots(&[right])).map(|(a, b)| layout.product(a, b)));
        }
        for (s, set) in sets.iter().enumerate() {
            for r in 0..set.rows() {
                let (first, bare) = ([0, 1, 2].map(|l| set.key(r, l).0 as usize), bare(kind, s, r));
                let mut later = BTreeSet::new();
                for k in 0..set.masks() {
                    let mask = set.mask(r, k).0 as usize;
                    if bare.contains(&k) { &mut kept } else { &mut rest }.push(mask);
                    for key in [0, 1, 2].map(|l| set.key_beside(r, k, l).0 as usize) {
                        products.insert(layout.product(key, mask));
                        later.insert(key);
                    }
                }
                rest.extend(later.into_iter().filter(|key| !first.contains(key)));
                kept.extend(first);
            }
        }
        let mut dealt = match kind {
            Kind::Keygen(_) => slots(&[dealt]),
            Kind::Reshare => {
                let m = (0..3 * KEY_ROWS).map(|i| sets[RESHARED_KEY].mask(i / 3, i % 3));
                let chi = (0..3).map(|l| sets[3].key(0, l));
                m.chain(chi).map(|w| w.0 as usize).chain(slots(&[dealt])).collect()
            }
            Kind::Batch(_) => Vec::new(),
        };
        dealt.sort_unstable();
        let (copies, met) = p.copies();
        for (copy, n) in copies.iter().map(|w| w.0 as usize).zip(met) {
            assert!(n < COORDINATES);
            let masks = (0..p.attempts()).map(|a| sets[1 + 3 * a].mask(0, n).0 as usize);
            products.extend(masks.filter(|x| x % SLOTS == copy % SLOTS).map(|x| layout.product(x, copy)));
        }
        Self { kind, placement, signs, weighted, kept, blinds, rest, dealt, products }
    }

    /// A play of the program. The plant acts after each round's stage, which it is told by number from 0.
    fn play(&self, plant: impl Fn(usize, &mut Program)) -> Run {
        let (p, toss) = (&self.placement, Coin::on([1; 64], 4, [2; 64]));
        let mut world = World::new(p.layout(), 1, "rules");
        let mut stage: Stage = match self.kind {
            Kind::Keygen(params) => {
                let mut own = world.each(|program| KeygenProgram::new(program, p, &params).unwrap());
                Box::new(move |i, program| own[i].stage(program, &toss).unwrap())
            }
            Kind::Reshare => {
                let mut own = world.each(|program| ReshareProgram::new(program, p));
                Box::new(move |i, program| own[i].stage(program, &toss).unwrap())
            }
            Kind::Batch(_) => {
                let mut own = world.each(|program| BatchProgram::new(program, p, &FIPS_SMALL).unwrap());
                Box::new(move |i, program| own[i].stage(program).unwrap())
            }
        };
        let mut rounds = [0; 2];
        let planted = |i: usize, program: &mut Program| {
            let staged = stage(i, program);
            if staged {
                plant(rounds[i], program);
                rounds[i] += 1;
            }
            staged
        };
        play(world, planted, |_| ())
    }

    /// The checks that fail on a play.
    fn broken(&self, mut run: Run) -> Vec<&'static str> {
        let one = run.world.programs[0].one();
        let end = run.world.programs[0].sum(&[one.times(Fp::ONE)]).0;
        let (layout, Ok(mut walk)) = (self.placement.layout(), Walk::new(&run)) else {
            return vec!["L5: a mask or a source serves twice"];
        };
        let (fresh, one) = (layout.fresh().end, one.0 as usize);
        let factors = |at: usize| layout.pair((at - fresh) / SLOTS).map(|k| SLOTS * k + at % SLOTS);
        // How many formulas read each slot.
        let (mut readers, mut wire) = (vec![0u32; one], one as u32 + 1);
        while wire < end {
            let inputs = walk.direct(wire);
            inputs.iter().filter(|&&x| (x as usize) < one).for_each(|&x| readers[x as usize] += 1);
            // The outputs of the map that mixes a block all read the same inputs.
            let mixed = inputs.len() == BLOCK && wire + 1 < end && walk.direct(wire + 1) == inputs;
            wire += if mixed { BLOCK as u32 } else { 1 };
        }
        let read = |range: Range<usize>| range.filter(|&at| readers[at] > 0);
        let mut broken = Vec::new();
        let mut check = |holds: bool, name| broken.extend((!holds).then_some(name));

        let mut named = vec![0u8; fresh];
        [&self.signs, &self.kept, &self.blinds, &self.rest]
            .into_iter()
            .flatten()
            .for_each(|&x| named[x] += 1);
        check(named.iter().all(|&count| count < 2), "L2: a slot has two roles");
        let mut used = read(0..fresh).chain(read(fresh..one).flat_map(factors));
        check(used.all(|x| named[x] > 0), "L2: a formula reads a slot with no role");
        let due = |x: &usize| readers[*x] == 1 + u32::from(self.weighted.contains(x));
        check(self.signs.iter().all(due), "L2: a source of a sign has another count of readers");

        let shown = Vec::from_iter(layout.products().filter(|&at| layout.shown(at)));
        let squares = BTreeSet::from_iter(self.signs.iter().map(|&x| layout.square(x)));
        let slots = walk.opened.iter().map(|x| x[0] as usize).filter(|&x| x < one);
        let exact = squares.iter().eq(&shown) && slots.eq(shown.iter().copied());
        check(exact, "L3: the opened slots are not the squares of the signs' sources");
        check(shown.iter().all(|&at| readers[at] == 0), "L3: a formula reads an opened slot");

        check(
            read(fresh..one).all(|at| self.products.contains(&at)),
            "L4: a product joins values of two roles",
        );

        let (first, sums) = (run.rounds[0][1], self.blinds.len());
        let own = |(l, &x): (usize, &usize)| readers[x] == 1 && walk.masked[x] as usize == first + l;
        check(self.blinds.iter().enumerate().all(own), "L5: a value besides its sum reads bl");
        let dealt = |(l, &x): (usize, &usize)| {
            let read =
                walk.direct(walk.opened[first + l][0]).into_iter().map(|y| y as usize).filter(|&y| y != x);
            BTreeSet::from_iter(read).iter().eq(&self.dealt)
        };
        check(self.blinds.iter().enumerate().all(dealt), "L2: a sum of C9 reads other values than R");
        let mut unmasked = self.signs.iter().chain(&self.kept);
        check(unmasked.all(|&x| walk.masked[x] == NONE), "L5: a tie takes a mask that is kept");
        check(walk.ordered(&run.rounds, first..first + sums), "L5: no order of the masks exists");
        walk.opened[first..first + sums].fill([one as u32, NONE]);
        check(
            walk.read_later(&run.rounds),
            "L5: a value reads the mask of a tie of its round or a later one",
        );
        let bare = walk.bare.clone();
        let due = match self.kind {
            Kind::Keygen(_) => KEY_CANDIDATES + 2,
            Kind::Reshare => 0,
            Kind::Batch(attempts) => 2 * attempts,
        };
        check(bare.len() == due, "L5: another count of values opens with no mask");
        // Before its sum, 22 ties of neighbouring bits, 39 ties of the comparison and one bit read a picked candidate.
        let mut picks = Vec::new();
        for &sum in bare.iter().skip(KEY_CANDIDATES).filter(|_| matches!(self.kind, Kind::Keygen(_))) {
            let direct = walk.direct(walk.opened[sum][0]);
            let (picked, value) = (walk.reads(&direct[1..]), walk.reads(&direct[..1]));
            let (mut alone, mut beside) = (0, 0);
            for j in first + sums..bare[KEY_CANDIDATES] {
                let read = walk.reads(&[walk.opened[j][0]]);
                let shared = common(&read, &picked);
                alone += usize::from(shared > 0 && shared == read.len());
                beside += usize::from(shared > 0 && shared < read.len());
            }
            let sources =
                (0..KEY_CANDIDATES * CANDIDATE_BITS).map(|i| self.signs[1_536 * QUOTIENT_BITS + i] as u32);
            let apart = picked.len() == CANDIDATE_BITS && common(&Vec::from_iter(sources), &value) == 0;
            check(apart && [alone, beside] == [62, 0], "L5: another value reads a picked candidate");
            check(common(&picks, &picked) == 0, "L5: two sums read one candidate");
            picks = picked;
        }
        broken
    }
}

/// The masks of row r of set s that carry nothing: those of conversion, of the seed, m, of the digits and of the cover.
fn bare(kind: Kind, s: usize, r: usize) -> Range<usize> {
    match kind {
        Kind::Keygen(_) => [LEN_L..LEN_L + 3, 0..3, 0..0, 0..0, 0..0][s].clone(),
        Kind::Reshare => [LEN_L..LEN_L + 3, 0..3, 0..3, 0..0][s].clone(),
        Kind::Batch(attempts) if s <= 3 * attempts => 0..if s.is_multiple_of(3) { 3 } else { 0 },
        Kind::Batch(attempts) => 0..usize::from(s > 1 + 3 * attempts && r < 3),
    }
}

#[test]
fn the_three_programs_keep_the_rules_in_each_layout() {
    let keys = [Kind::Keygen(FIPS_SMALL), Kind::Keygen(WIDE_SMALL), Kind::Reshare];
    for kind in keys.into_iter().chain((4..=32).step_by(4).map(Kind::Batch)) {
        let roles = Roles::new(kind);
        assert_eq!(roles.broken(roles.play(|_, _| ())), [""; 0]);
    }
}

/// A formula that reads this slot.
fn reading(slot: usize) -> impl Fn(usize, &mut Program) {
    move |_, program| _ = program.sum(&[Wire::slot(slot).times(Fp::ONE)])
}

/// Opens the sum of these slots under a mask.
fn tie(program: &mut Program, slots: &[usize], mask: usize) {
    let terms = Vec::from_iter(slots.iter().map(|&x| Wire::slot(x).times(Fp::from_i64(3))));
    let value = program.sum(&terms);
    program.open_masked(Wires::run(value, 1), Wires::run(Wire::slot(mask), 1));
}

#[test]
fn planted_faults_on_slots_are_found() {
    let mut roles = Roles::new(Kind::Batch(4));
    let layout = roles.placement.layout();
    let empty = Placement::batch_with_blinds(4).1[0].0 as usize;
    assert_eq!(roles.broken(roles.play(reading(empty))), ["L2: a formula reads a slot with no role"]);
    let opened = roles.broken(roles.play(reading(layout.square(roles.signs[5]))));
    assert!(opened.contains(&"L3: a formula reads an opened slot"));
    let sets = roles.placement.rows();
    let stray = layout
        .product(sets[0].mask(0, 0).0 as usize, roles.placement.copies().0[0].0 as usize / SLOTS * SLOTS);
    assert!(roles.broken(roles.play(reading(stray))).contains(&"L4: a product joins values of two roles"));
    let twice = roles.broken(roles.play(reading(roles.signs[9])));
    assert_eq!(twice, ["L2: a source of a sign has another count of readers"]);
    // The last three plants change the lists of roles, as another layout would.
    let mut reshare = Roles::new(Kind::Reshare);
    reshare.dealt.pop();
    assert_eq!(reshare.broken(reshare.play(|_, _| ())), ["L2: a sum of C9 reads other values than R"]);
    roles.rest.push(roles.signs[7]);
    assert_eq!(roles.broken(roles.play(|_, _| ())), ["L2: a slot has two roles"]);
    roles.rest.pop();
    let source = roles.signs.pop().unwrap();
    roles.rest.push(source);
    let found = roles.broken(roles.play(|_, _| ()));
    assert_eq!(found, ["L3: the opened slots are not the squares of the signs' sources"]);
}

#[test]
fn planted_faults_on_masks_are_found() {
    let roles = Roles::new(Kind::Batch(4));
    let digit = |k| roles.placement.rows()[3].mask(0, k).0 as usize;
    let kept = |round, program: &mut Program| {
        if round == 0 {
            tie(program, &[digit(0)], digit(1))
        }
    };
    assert_eq!(roles.broken(roles.play(kept)), ["L5: a tie takes a mask that is kept"]);
    // A value of the first round reads a mask of the test row, whose tie opens in the third.
    let carried = roles.placement.rows()[1].mask(0, 0).0 as usize;
    let early = |round, program: &mut Program| {
        if round == 0 {
            tie(program, &[carried], digit(1))
        }
    };
    let found = roles.broken(roles.play(early));
    assert!(found.contains(&"L5: a value reads the mask of a tie of its round or a later one"));
    let again = |round, program: &mut Program| {
        if round == 0 {
            let terms = [Wire::slot(digit(0)).times(Fp::from_i64(3)), Wire::slot(carried).times(Fp::ONE)];
            let value = program.sum(&terms);
            program.open(Wires::run(value, 1));
        }
    };
    assert_eq!(roles.broken(roles.play(again)), ["L5: a mask or a source serves twice"]);
    let circle = |round, program: &mut Program| {
        if round == 0 {
            tie(program, &[digit(0)], digit(1));
            tie(program, &[digit(1)], digit(0));
        }
    };
    assert!(roles.broken(roles.play(circle)).contains(&"L5: no order of the masks exists"));
    let bare = |round, program: &mut Program| {
        if round == 3 {
            let value = program.sum(&[carried, digit(0)].map(|x| Wire::slot(x).times(Fp::from_i64(2))));
            program.open(Wires::run(value, 1));
        }
    };
    assert_eq!(roles.broken(roles.play(bare)), ["L5: another count of values opens with no mask"]);
    let roles = Roles::new(Kind::Reshare);
    assert_eq!(roles.broken(roles.play(reading(roles.blinds[2]))), ["L5: a value besides its sum reads bl"]);
    // One more value on each candidate's first source, alone and beside a bare mask.
    let roles = Roles::new(Kind::Keygen(FIPS_SMALL));
    let seed = |c: usize| roles.placement.rows()[SEED].mask(c / 3, c % 3).0 as usize;
    let source = |c: usize| roles.signs[1_536 * QUOTIENT_BITS + CANDIDATE_BITS * c];
    for more in [&[][..], &[seed(11)]] {
        let plant = |round, program: &mut Program| {
            for c in (0..KEY_CANDIDATES).filter(|_| round == 1) {
                tie(program, &[&[source(c)], more].concat(), seed(c));
            }
        };
        assert!(roles.broken(roles.play(plant)).contains(&"L5: another value reads a picked candidate"));
    }
}

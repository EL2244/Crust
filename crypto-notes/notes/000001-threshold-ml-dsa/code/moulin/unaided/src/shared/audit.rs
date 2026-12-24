//! The audit of moulin-mpc on the programs of a batch, of key generation and of resharing. Each mask serves once and in
//! an order. In a batch each source serves one role, and attempts read separate sources but for the block that four
//! nonces share. In key generation the walk follows the candidates alone, beside a test that the placement's regions
//! are distinct, and tests/provenance.rs tests what the program makes of the other sources.
use moulin_core::dist::{BLOCK, CANDIDATE_BITS, COORDINATES, NOISE_BITS, NUMBER_BITS, NUMBERS, THRESHOLDS};
use moulin_core::params::{FIPS_SMALL, KeyDist, Params, WIDE_SMALL};

use crate::batch::program::BatchProgram;
use crate::error::Abort;
use crate::field::Fp;
use crate::keygen::program::KeygenProgram;
use crate::layout::SLOTS;
use crate::mac::Placed;
use crate::placement::{DEAL_SUMS, KEY_CANDIDATES, Placement};
use crate::program::audit::{NONE, Run, Walk, common, ensure, masks_serve_their_rows, play, public, without};
use crate::program::{Program, Wire, Wires};
use crate::reshare::program::ReshareProgram;
use crate::testing::{World, tape};
use crate::toss::Coin;

fn batch(placement: &Placement, change: impl FnOnce(&mut [Fp]), more: impl Fn(&mut Program)) -> Run {
    let mut world = World::with(placement.layout(), 1, "audit", change);
    let mut own = world.each(|program| BatchProgram::new(program, placement, &FIPS_SMALL).unwrap());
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
    play(world, stage, |_| ())
}

fn keygen(placement: &Placement, params: &Params, change: impl Fn(&mut [Fp])) -> Run {
    let (mut world, toss) = (World::new(placement.layout(), 1, "audit"), Coin::on([1; 64], 4, [2; 64]));
    let mut own = world.each(|program| KeygenProgram::new(program, placement, params).unwrap());
    play(world, |i, program| own[i].stage(program, &toss).unwrap(), change)
}

fn reshare(placement: &Placement, change: impl Fn(&mut [Fp])) -> Run {
    let (mut world, toss) = (World::new(placement.layout(), 1, "audit"), Coin::on([1; 64], 4, [2; 64]));
    let mut own = world.each(|program| ReshareProgram::new(program, placement));
    play(world, |i, program| own[i].stage(program, &toss).unwrap(), change)
}

/// The audit of a batch. It gives the count of void attempts.
fn audit_batch(placement: &Placement, run: &Run) -> Result<usize, String> {
    let (mut walk, sets, attempts) = (Walk::new(run)?, placement.rows(), placement.attempts());
    ensure(walk.ordered(&run.rounds, 0..0), "no order of the masks exists")?;
    walk.rows(&sets)?;
    let bits: Vec<_> = walk.bare.clone().iter().map(|&j| walk.reads(&[walk.opened[j][0]])).collect();
    ensure(bits.len() == 2 * attempts, "two values an attempt open with no mask")?;
    // A comparison with a constant whose last digit of base 4 is 0 does not read the two lowest bits.
    let unread = |i| THRESHOLDS.iter().filter(|t| t.0 == i).all(|t| t.1 % 4 == 0) as usize;
    let low = NUMBERS * NUMBER_BITS + NOISE_BITS - 2 * (0..NUMBERS).map(unread).sum::<usize>();
    let (mut roles, mut void, mut nonces) = (bits.clone(), 0, Vec::new());
    for a in 0..attempts {
        let masks =
            |set: &Placed, range: core::ops::Range<usize>| Vec::from_iter(range.map(|k| set.mask(0, k).0));
        let (test, cells, cover) = (&sets[1 + 3 * a], &sets[2 + 3 * a], &sets[2 + 3 * attempts + a]);
        nonces.push(walk.reads(&masks(test, 0..COORDINATES)));
        let product = walk.reads(&masks(test, COORDINATES..COORDINATES + 256));
        let due = [nonces[a].len(), COORDINATES];
        ensure(
            walk.sources(&product) == due && common(&product, &nonces[a]) == due[0],
            "u reads other values",
        )?;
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
        roles.push(without(&noise, own));
        ensure(
            walk.sources(&noise) == [low + CANDIDATE_BITS, 0],
            "the noise reads another count of sources",
        )?;
    }
    // Each entry of a block reads 21 sources, and each nonce its block and one more source a coordinate.
    for (input, nonces) in walk.mapped(BLOCK).iter().zip(nonces.chunks(4)) {
        let mut block = Vec::new();
        for &wire in input {
            let entry = walk.reads(&[wire]);
            ensure(walk.sources(&entry) == [21, 0], "an entry does not read 21 sources")?;
            block.extend(entry);
        }
        block.sort_unstable();
        for nonce in nonces {
            roles.push(without(nonce, &block));
            ensure(walk.sources(nonce) == [block.len() + COORDINATES, 0], "a nonce reads another block")?;
        }
        roles.push(block);
    }
    let mut all = roles.concat();
    all.sort_unstable();
    ensure(bits.iter().all(|b| walk.sources(b) == [CANDIDATE_BITS, 0]), "a bit does not read 44 sources")?;
    ensure(all.windows(2).all(|w| w[0] < w[1]), "a source serves twice")?;
    Ok(void)
}

/// The audit of key generation or resharing, whose first six openings after the squares no step reads.
fn audit_keys(placement: &Placement, run: &Run, changed: &Run) -> Result<(), String> {
    let mut walk = Walk::new(run)?;
    let (first, other) = (run.rounds[0][1], &changed.world.programs[0]);
    let rest =
        |[values, stored]: [&[Fp]; 2]| [&values[..first], &values[first + DEAL_SUMS..], stored].concat();
    ensure(
        rest(public(walk.program)) == rest(public(other)) && public(walk.program)[0] != public(other)[0],
        "a step reads the sums",
    )?;
    ensure(walk.ordered(&run.rounds, first..first + DEAL_SUMS), "no order of the masks exists")?;
    walk.rows(&placement.rows())?;
    let bare = walk.bare.clone();
    let bits: Vec<_> = bare.iter().take(6).map(|&j| walk.reads(&[walk.opened[j][0]])).collect();
    let mut all = bits.concat();
    for &j in bare.iter().skip(6) {
        let direct = walk.direct(walk.opened[j][0]);
        let (value, mask) = (walk.reads(&direct[..1]), walk.reads(&direct[1..]));
        ensure(
            bits.contains(&mask) && common(&bits.concat(), &value) == 0,
            "a sum has no candidate as its mask",
        )?;
        all.extend(mask);
    }
    all.sort_unstable();
    let twice = all.windows(2).filter(|w| w[0] == w[1]).count();
    let thrice = all.windows(3).filter(|w| w[0] == w[2]).count();
    let keyed = bare.len() == 8 && twice == 2 * CANDIDATE_BITS && thrice == 0;
    ensure(bare.is_empty() || keyed, "the key test does not take two separate candidates")
}

/// Whether the sources of the key, of kappa and of the candidates, and the free masks of key generation, are distinct.
fn roles_apart(placement: &Placement, key: KeyDist) -> bool {
    let program = &mut Program::public(placement.layout());
    let mut roles = vec![placement.quotient_bits(program), placement.dealt_masks(program)];
    roles.extend([placement.sum_masks(program), placement.test_masks(program)]);
    roles.extend(placement.gram_masks(program));
    roles.extend((0..KEY_CANDIDATES).map(|c| placement.candidate_bits(program, c)));
    match key {
        KeyDist::Wide => roles.push(placement.key_signs(program)),
        _ => roles.push(placement.trit_sources(program)[0]),
    }
    let mut all = Vec::from_iter(roles.iter().flat_map(|&w| (0..w.len()).map(move |i| (w, i))));
    let mut slots = Vec::from_iter(all.drain(..).map(|(w, i)| program.at(w, i).0));
    slots.sort_unstable();
    slots.windows(2).all(|w| w[0] < w[1])
}

fn moved(sums: &mut [Fp]) {
    sums[..DEAL_SUMS].iter_mut().for_each(|x| *x = *x + Fp::ONE);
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
fn attempts_read_separate_sources_under_masks_of_their_own() {
    for attempts in [4, 8, 32] {
        let placement = Placement::batch(attempts);
        assert!(audit_batch(&placement, &batch(&placement, |_| (), |_| ())).is_ok());
        assert!(audit_batch(&placement, &batch(&placement, voided(&placement, 2), |_| ())).unwrap() >= 1);
    }
}

/// The count of these slots that an opened value of the run reads, alone or in a product.
fn read_of(run: &Run, slots: &[Wire]) -> usize {
    let program = &run.world.programs[0];
    let (weights, layout) = (program.weigh(tape("weights")).0, &program.layout);
    let read = |at: usize| {
        let beside = (0..layout.pairs()).filter(|&p| layout.pair(p).contains(&(at / SLOTS)));
        let mut places = beside.map(|p| layout.products().start + SLOTS * p + at % SLOTS).chain([at]);
        places.any(|x| weights[x] != Fp::ZERO)
    };
    slots.iter().filter(|w| read(w.0 as usize)).count()
}

/// No value of a program reads a blind of the layer for identifiable abort, and the audit of a batch passes with one
/// sum opened under each blind. With a source in the place of a blind, both tests fail.
#[test]
fn sheet_sums_open_under_blinds_of_their_own() {
    let (placement, blinds) = Placement::reshare_with_blind();
    let run = reshare(&placement, |_| ());
    assert_eq!([read_of(&run, &blinds), read_of(&run, &[placement.rows()[0].mask(0, 0)])], [0, 1]);
    for attempts in (4..=32).step_by(4) {
        let (placement, blinds) = Placement::batch_with_blinds(attempts);
        let sets = placement.rows();
        let audit = |blinds: &[Wire]| {
            let open = |p: &mut Program| {
                let sum = |(k, blind): (usize, &Wire)| {
                    let (key, mask) = (sets[3 * k].key(0, 0), sets[3 * k].mask(0, 0));
                    p.sum(&[key.times(Fp::from_i64(5)), mask.times(Fp::from_i64(9)), blind.times(Fp::ONE)])
                };
                let sums = Vec::from_iter(blinds.iter().enumerate().map(sum));
                let sums = p.list(&sums);
                p.open(sums);
            };
            audit_batch(&placement, &batch(&placement, |_| (), open))
        };
        assert_eq!(read_of(&batch(&placement, |_| (), |_| ()), &blinds), 0, "{attempts}");
        assert!(audit(&blinds).is_ok(), "{attempts}");
        if attempts == 4 {
            let (mut public, mut planted) = (Program::public(placement.layout()), blinds.clone());
            let bits = placement.attempt_bits(&mut public, 3, 2, 1);
            planted[2] = Wire(public.at(bits, 0).0);
            assert_eq!(read_of(&batch(&placement, |_| (), |_| ()), &planted), 1);
            assert_eq!(audit(&planted), Err("a source is a mask".into()));
        }
    }
}

#[test]
fn key_generation_and_resharing_use_each_mask_once() {
    for params in [FIPS_SMALL, WIDE_SMALL] {
        let placement = Placement::keygen(params.key);
        let runs = [keygen(&placement, &params, |_| ()), keygen(&placement, &params, moved)];
        assert_eq!(audit_keys(&placement, &runs[0], &runs[1]), Ok(()));
        assert!(roles_apart(&placement, params.key));
    }
    for (from, to) in [(0, 12_544 + 19), (12_544, 12_544 + 30_720), (0, 1)] {
        let mut placement = Placement::keygen(KeyDist::Wide);
        placement.reuse_free(from, to);
        assert!(!roles_apart(&placement, KeyDist::Wide));
    }
    let placement = Placement::reshare();
    assert_eq!(audit_keys(&placement, &reshare(&placement, |_| ()), &reshare(&placement, moved)), Ok(()));
}

#[test]
fn masks_of_rows_hide_what_the_rows_carry() {
    let toss = Coin::on([1; 64], 4, [2; 64]);
    let holds = |run: &Run, sets: &[Placed]| masks_serve_their_rows(&Walk::new(run).unwrap(), sets);
    for plant in [false, true] {
        let placement = Placement::batch(4);
        let mut world = World::new(placement.layout(), 1, "audit");
        let mut own = world.each(|program| BatchProgram::new(program, &placement, &FIPS_SMALL).unwrap());
        let (bare, mut ended) = (placement.rows()[3].mask(0, 0), [!plant; 2]);
        let stage = |i: usize, p: &mut Program| {
            let staged = own[i].stage(p).unwrap();
            if staged || core::mem::replace(&mut ended[i], true) {
                return staged;
            }
            let x = p.sum(&[p.one().times(Fp::ONE)]);
            p.open_masked(Wires::run(x, 1), Wires::run(bare, 1));
            true
        };
        let run = play(world, stage, |_| ());
        assert_eq!(holds(&run, &own[0].sets), !plant);
    }
    for params in [FIPS_SMALL, WIDE_SMALL] {
        let placement = Placement::keygen(params.key);
        let mut world = World::new(placement.layout(), 1, "audit");
        let mut own = world.each(|program| KeygenProgram::new(program, &placement, &params).unwrap());
        let run = play(world, |i, program| own[i].stage(program, &toss).unwrap(), |_| ());
        assert!(holds(&run, own[0].sets()));
    }
    let placement = Placement::reshare();
    let mut world = World::new(placement.layout(), 1, "audit");
    let mut own = world.each(|program| ReshareProgram::new(program, &placement));
    let run = play(world, |i, program| own[i].stage(program, &toss).unwrap(), |_| ());
    assert!(holds(&run, &own[0].sets));
}

#[test]
fn the_audit_sees_planted_faults() {
    let shared = |from, to| {
        let mut placement = Placement::batch(4);
        placement.reuse_free(from, to);
        audit_batch(&placement, &batch(&placement, |_| (), |_| ()))
    };
    // A bit of one attempt's candidate, an entry's sign and a bit of its own in the noise of an attempt.
    let attempt = |a: usize, bit: usize| 21 * BLOCK + (764 + 1_165) * a + bit;
    for (from, to) in
        [(attempt(0, 727), attempt(1, 557)), (77, attempt(3, 580)), (attempt(0, 590), attempt(0, 554))]
    {
        assert!(shared(from, to).is_err());
    }
    let placement = Placement::batch(4);
    let sets = placement.rows();
    let more = |open: &dyn Fn(&mut Program)| audit_batch(&placement, &batch(&placement, |_| (), open));
    let (carried, free) = (sets[1].mask(0, 0), sets[3].mask(0, 0));
    // A second opening under a used mask, a value that reads its own mask, and an opening with no mask.
    let twice = |p: &mut Program| {
        let x = p.combine(Wires::run(free, 1), Fp::ONE, Wires::run(carried, 1), -Fp::ONE);
        p.open(x);
    };
    let own = |p: &mut Program| {
        let x = p.sum(&[carried.times(Fp::ONE), free.times(Fp::ONE), p.one().times(Fp::ONE)]);
        p.open_masked(Wires::run(x, 1), Wires::run(free, 1));
    };
    let bare = |p: &mut Program| {
        let x = p.sum(&[carried.times(Fp::from_i64(2))]);
        p.open(Wires::run(x, 1));
    };
    assert_eq!(more(&twice), Err("a mask serves twice".into()));
    assert_eq!(more(&own), Err("no order of the masks exists".into()));
    assert!(more(&bare).is_err());
    let mut placement = Placement::keygen(KeyDist::Wide);
    placement.reuse_free(12_544 + 30_720, 12_544 + 30_720 + 50);
    let runs = [keygen(&placement, &WIDE_SMALL, |_| ()), keygen(&placement, &WIDE_SMALL, moved)];
    assert!(audit_keys(&placement, &runs[0], &runs[1]).is_err());
    let mut placement = Placement::keygen(KeyDist::Wide);
    placement.reuse_free(0, 12_544 + 30_720 + 50);
    let runs = [keygen(&placement, &WIDE_SMALL, |_| ()), keygen(&placement, &WIDE_SMALL, moved)];
    assert_eq!(audit_keys(&placement, &runs[0], &runs[1]), Err("a sum has no candidate as its mask".into()));
}

/// C7: a source of a bit that is zero ends the program at its start, and a range value that is no bit ends it at the
/// choice of a candidate.
#[test]
fn a_zero_square_or_a_range_value_that_is_no_bit_is_refused() {
    let placement = Placement::batch(4);
    let mut public = Program::public(placement.layout());
    let bits = placement.attempt_bits(&mut public, 3, 0, 1);
    let source = public.at(bits, 0).0 as usize;
    let end = |value: i64, error: i64| {
        let mut world =
            World::with(placement.layout(), 1, "kinds", |slots| slots[source] = Fp::from_i64(value));
        let mut own = BatchProgram::new(&mut world.programs[0], &placement, &FIPS_SMALL)?;
        world.programs.truncate(1);
        while own.stage(&mut world.programs[0])? {
            world.open_with(|sums| {
                if sums.len() == 8 {
                    sums[6] = sums[6] + Fp::from_i64(error);
                }
            });
        }
        Ok(())
    };
    assert_eq!([end(5, 0), end(0, 0), end(5, 2)], [Ok(()), Err(Abort::OpenedValue), Err(Abort::OpenedValue)]);
}

/// The same two cases of C7 in key generation.
#[test]
fn key_generation_refuses_a_zero_square_or_a_range_value_that_is_no_bit() {
    let (placement, toss) = (Placement::keygen(KeyDist::Fips204), Coin::on([1; 64], 4, [2; 64]));
    let mut public = Program::public(placement.layout());
    let bits = placement.quotient_bits(&mut public);
    let source = public.at(bits, 0).0 as usize;
    let end = |value: i64, error: i64| {
        let mut world =
            World::with(placement.layout(), 1, "audit", |slots| slots[source] = Fp::from_i64(value));
        let mut own = KeygenProgram::new(&mut world.programs[0], &placement, &FIPS_SMALL)?;
        world.programs.truncate(1);
        while own.stage(&mut world.programs[0], &toss)? {
            world.open_with(|sums| {
                if sums.len() == KEY_CANDIDATES {
                    sums[0] = sums[0] + Fp::from_i64(error);
                }
            });
        }
        Ok(())
    };
    assert_eq!([end(5, 0), end(0, 0), end(5, 2)], [Ok(()), Err(Abort::OpenedValue), Err(Abort::OpenedValue)]);
}

/// How many of these slots an opened value of the run reads, alone or in a product.
fn read_by(run: &Run, slots: &[crate::program::Wire]) -> usize {
    let program = &run.world.programs[0];
    let (weights, l) = (program.weigh(crate::testing::tape("weights")).0, &program.layout);
    let read = |w: usize| {
        let product = |p: usize| weights[l.products().start + 16_384 * p + w % 16_384] != Fp::ZERO;
        weights[w] != Fp::ZERO || (0..l.pairs()).any(|p| l.pair(p).contains(&(w / 16_384)) && product(p))
    };
    slots.iter().filter(|w| read(w.0 as usize)).count()
}

#[test]
fn no_opened_value_reads_a_blind() {
    let (placement, blinds) = Placement::reshare_with_blind();
    assert_eq!(read_by(&reshare(&placement, |_| ()), &blinds), 0);
    for attempts in [4, 24] {
        let (placement, blinds) = Placement::batch_with_blinds(attempts);
        let run = batch(&placement, |_| (), |_| ());
        assert_eq!(read_by(&run, &blinds), 0, "{attempts}");
        assert_eq!(read_by(&run, &[placement.rows()[0].mask(0, 0)]), 1, "the control");
    }
}

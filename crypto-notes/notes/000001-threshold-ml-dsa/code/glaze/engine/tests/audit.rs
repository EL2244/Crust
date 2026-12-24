//! The audit of moulin-mpc on the pool's program, for Lemma U of the proof: each opened value is the square of a source
//! or lies under a mask of its own, a mask is a twin, a later key or the mask of E, no value that opens in its round
//! or before reads it, and E reads the signs of its own attempt. Planted faults are seen.
use glaze_engine::gates::Gates;
use glaze_engine::place::{INDEX, Placement, ROW, Sign, twins};
use moulin_core::field::Fp;
use moulin_mpc::error::Abort;
use moulin_mpc::mac::Placed;
use moulin_mpc::program::audit::{NONE, Run, Walk, ensure, play};
use moulin_mpc::program::{Program, Wire, Wires};
use moulin_mpc::testing::World;

const FAR: u64 = 9_123_456_789_012;

/// The program on dealt slots. After the stage of each round, more may add openings to that round.
fn run(place: &Placement, more: &dyn Fn(usize, &mut Program)) -> Run {
    let world = World::new(place.layout(), 1, "audit");
    let (mut gates, mut round) = ([Gates::new(place, FAR), Gates::new(place, FAR)], [0; 2]);
    let stage = |i: usize, program: &mut Program| {
        let staged = gates[i].stage(program).expect("squares");
        if staged {
            more(round[i], program);
        }
        round[i] += 1;
        staged
    };
    play(world, stage, |_| ())
}

fn signs(chain: usize) -> Vec<Sign> {
    (0..chain).map(Sign::Chain).chain((0..INDEX).map(Sign::Index)).collect()
}

fn audit(place: &Placement, run: &Run) -> Result<(), String> {
    let (mut walk, attempts) = (Walk::new(run)?, place.attempts);
    ensure(walk.bare.is_empty(), "a value opens with no mask")?;
    ensure(walk.ordered(&run.rounds, 0..0), "no order of the masks exists")?;
    ensure(walk.read_later(&run.rounds), "a mask is read in its own round or before")?;
    walk.rows(&[Placed::new(&place.stacks, (0..2 * attempts as u32).collect(), attempts, ROW)])?;
    let mut masks = Vec::new();
    for k in 0..attempts {
        let mut own: Vec<u32> = signs(place.chain).iter().map(|&s| place.sign(s, k) as u32).collect();
        own.sort_unstable();
        let e = walk.reads(&[place.mask(k, 0).0 as u32]);
        ensure(e == own && walk.sources(&e) == [own.len(), 0], "E reads other values than its own signs")?;
        for s in signs(place.chain) {
            // The last twin of sign 6 is spare.
            let used = twins(s, place.chain) - (s == Sign::Index(6)) as usize;
            masks.extend((0..used).map(|j| place.twin(s, j, k)));
        }
        masks.extend((0..3).map(|l| place.key(k, true, l)));
        masks.push(place.mask(k, 0).0);
    }
    masks.sort_unstable();
    let masked = (0..walk.masked.len()).filter(|&c| walk.masked[c] != NONE);
    ensure(masked.eq(masks), "the masks are not the twins, the later keys and the masks of E")
}

#[test]
fn each_mask_serves_once_and_attempts_read_their_own_signs() {
    // The last three pass the end of a group of each kind or of a stack of MACs.
    for (attempts, chain) in [(1, 3), (1, 12), (48, 13), (800, 22), (5_500, 9), (9_000, 13), (16_400, 3)] {
        let place = Placement::new(attempts, chain).expect("within the caps");
        assert_eq!(audit(&place, &run(&place, &|_, _| ())), Ok(()), "{attempts} attempts, chain {chain}");
    }
}

#[test]
fn the_audit_sees_planted_faults() {
    let place = Placement::new(4, 13).expect("within the caps");
    let one = |slot: usize| Wires::run(Wire::slot(slot), 1);
    let planted = |at: usize, fault: &dyn Fn(&mut Program)| {
        audit(
            &place,
            &run(&place, &|round, program| {
                if round == at {
                    fault(program)
                }
            }),
        )
    };
    let (spare, mu, key) = (place.twin(Sign::Index(6), 4, 0), place.mask(1, 2).0, place.key(2, false, 0));
    let (first, last) = (place.twin(Sign::Chain(10), 0, 3), place.mask(0, 0).0);
    let fault = |words: &str| Err(words.to_string());
    // A second opening under a twin that served.
    let twice = |p: &mut Program| {
        let x = p.combine(one(mu), Fp::ONE, one(first), -Fp::ONE);
        p.open(x);
    };
    assert_eq!(planted(3, &twice), fault("a mask serves twice"));
    // A part of mu opens with no mask.
    let bare = |p: &mut Program| {
        let x = p.sum(&[Wire::slot(mu).times(Fp::from_i64(2)), Wire::slot(key).times(Fp::from_i64(2))]);
        p.open(Wires::run(x, 1));
    };
    assert_eq!(planted(3, &bare), fault("a value opens with no mask"));
    // A value reads its own mask.
    let own = |p: &mut Program| {
        let x = p.sum(&[Wire::slot(mu).times(Fp::ONE), Wire::slot(spare).times(Fp::from_i64(2))]);
        p.open_masked(Wires::run(x, 1), one(spare));
    };
    assert_eq!(planted(3, &own), fault("no order of the masks exists"));
    // A value reads the mask of E before E opens under it.
    let early = |p: &mut Program| {
        p.open_masked(one(last), one(spare));
    };
    assert_eq!(planted(3, &early), fault("no order of the masks exists"));
    // A value reads a twin in the round in which the twin serves.
    let same = |p: &mut Program| {
        p.open_masked(one(first), one(spare));
    };
    assert_eq!(planted(0, &same), fault("a mask is read in its own round or before"));
    // A part of mu or a first key serves as a mask.
    let under_mu = |p: &mut Program| {
        p.open_masked(one(spare), one(mu));
    };
    assert_eq!(
        planted(3, &under_mu),
        fault("the masks are not the twins, the later keys and the masks of E")
    );
    let under_key = |p: &mut Program| {
        p.open_masked(one(spare), one(key));
    };
    assert!(planted(3, &under_key).is_err());
    assert_eq!(planted(3, &|_| ()), Ok(()), "the twin passes");
}

#[test]
fn a_zero_square_ends_the_program() {
    let place = Placement::new(4, 13).expect("within the caps");
    for sign in [Sign::Chain(0), Sign::Chain(12), Sign::Index(1), Sign::Index(6)] {
        for attempt in 0..4 {
            let start = |value: i64| {
                let source = place.sign(sign, attempt);
                let mut world =
                    World::with(place.layout(), 1, "zero", |slots| slots[source] = Fp::from_i64(value));
                Gates::new(&place, FAR).stage(&mut world.programs[0])
            };
            assert_eq!([start(0), start(5)], [Err(Abort::OpenedValue), Ok(true)], "{sign:?} {attempt}");
        }
    }
}

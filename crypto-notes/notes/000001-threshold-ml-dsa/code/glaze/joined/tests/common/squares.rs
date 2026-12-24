//! The program on squares, on dealt slots.
use glaze_joined::slots::{Shape, Slots};
use glaze_joined::squares::Squares;
use moulin_mpc::program::Program;
use moulin_mpc::program::audit::{Run, play};
use moulin_mpc::testing::World;

pub const FAR: u64 = 9_123_456_789_012;

/// The flags x_c, x_l and x_h are the bits of flags, from the highest.
pub fn shape(flags: usize, tree: usize, groups: [usize; 3]) -> Shape {
    Shape { cross: [flags >> 2, flags >> 1 & 1, flags & 1], tree, groups }
}

pub fn lambda() -> [[glaze_proof::Fp; 4]; 4] {
    core::array::from_fn(|p| {
        core::array::from_fn(|j| glaze_proof::Fp::new(7 + (p * p + 11 * j * (p + 1)) as u64))
    })
}

type Make<'a> = &'a dyn Fn() -> Slots;

/// The program with its links. After the stage of each round, more may add openings to that round.
pub fn run(make: Make, world: World, more: &dyn Fn(usize, &mut Program)) -> (Run, Vec<Squares>) {
    let count = world.programs.len();
    let (mut all, mut round) =
        (Vec::from_iter((0..count).map(|_| Squares::new(make(), FAR))), vec![0; count]);
    let last = all[0].rounds();
    let stage = |i: usize, program: &mut Program| {
        if round[i] <= last && !all[i].stage(program).expect("squares") {
            all[i].links(program, &lambda());
        }
        if round[i] <= last {
            more(round[i], program);
        }
        round[i] += 1;
        round[i] <= last + 1
    };
    let run = play(world, stage, |_| ());
    (run, all)
}

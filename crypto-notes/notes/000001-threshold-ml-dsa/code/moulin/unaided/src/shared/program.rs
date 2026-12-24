use moulin_core::params::KeyDist;

use crate::field::Fp;
use crate::placement::Placement;
use crate::program::Program;
use crate::testing::World;

/// x y + x^2 on two random values, with one opened value changed on its way back.
fn run(change: impl FnOnce(&mut [Fp])) -> (bool, bool) {
    let placement = Placement::keygen(KeyDist::Wide);
    let mut world = World::new(placement.layout(), 3, "products");
    let made = world.each(|program| {
        let (values, [r, r2], squared) =
            (placement.dealt_masks(program), placement.gram_masks(program), placement.test_masks(program));
        let (x, y) = (values.slice(0, 4), values.slice(4, 8));
        let (xy, xx) =
            (program.product(x, y, r.slice(0, 4), r2.slice(0, 4)), program.square(x, squared.slice(0, 4)));
        [x, y, program.combine(xy, Fp::ONE, xx, Fp::ONE)]
    });
    world.open_with(change);
    let [x, y, z] = made[0].map(|wires| world.values(wires));
    ((0..4).all(|i| z[i] == x[i] * y[i] + x[i] * x[i]), world.openings_hold())
}

#[test]
fn products_are_exact_and_a_false_opening_fails_the_final_check() {
    assert_eq!(run(|_| ()), (true, true));
    assert_eq!(run(|sums| sums[3] = sums[3] + Fp::ONE), (false, false));
}

fn mask_twice(second: usize) {
    let placement = Placement::reshare();
    let mut program = Program::public(placement.layout());
    let values = placement.mac_masks(&mut program);
    program.open_masked(values.slice(0, 1), values.slice(1, 2));
    program.open_masked(values.slice(0, 1), values.slice(second, second + 1));
}

#[test]
fn two_masks_serve_two_openings() {
    mask_twice(2);
}

#[test]
#[should_panic = "a mask serves once"]
fn a_mask_serves_once() {
    mask_twice(1);
}

#[test]
#[should_panic = "a mask serves once"]
fn a_placement_that_reuses_a_mask_is_found() {
    let mut placement = Placement::keygen(KeyDist::Wide);
    let first = placement.reuse_free(0, 0)[3];
    placement.reuse_free(first, first + 1);
    let mut program = Program::public(placement.layout());
    let (values, masks) = (placement.dealt_masks(&mut program), placement.test_masks(&mut program));
    program.open_masked(values.slice(0, 2), masks.slice(0, 2));
}

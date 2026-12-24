use super::*;

#[test]
fn the_cube_root_has_the_specified_exponent() {
    assert_eq!((CUBE_ROOT, 3 * CUBE_ROOT % CUBES), (3_661_460_056_747, 1));
}

#[test]
fn opened_bits_must_be_bits() {
    let [o, i, two] = [0, 1, 2].map(Fp::from_i64);
    let mut sound = true;
    let found = [
        first_one(&[o, i, i], 0, &mut sound),
        first_one(&[o, i, i], 2, &mut sound),
        first_one(&[o, o], 0, &mut sound),
    ];
    assert!(found == [1, 2, 2] && sound);
    first_one(&[i, two], 0, &mut sound);
    assert!(!sound);
}

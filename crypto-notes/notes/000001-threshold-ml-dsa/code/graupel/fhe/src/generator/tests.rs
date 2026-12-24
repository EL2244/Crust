use super::*;

fn at(c: &[u64], x: u64, m: u64) -> u64 {
    c.iter().rev().fold(0, |sum, &k| (mulm(sum, x, m) + k) % m)
}

fn distinct<T: Ord>(mut all: Vec<T>) -> bool {
    let count = all.len();
    all.sort();
    all.dedup();
    all.len() == count
}

#[test]
fn the_polynomials_give_the_step_maps_whatever_the_upper_digits_are() {
    for map in &STEP_MAPS {
        assert_eq!(16 + map.widths.iter().sum::<i64>(), 384);
        let (cells, lifts) = (map.cell_polynomial(), map.lift_polynomials());
        let lifted = |y: u64| {
            let z = mul_p4(y, y);
            let w = (1..=CELLS as u64).fold(y, |w, s| mul_p4(w, (z + P4 - s * s) % P4));
            let pair =
                |i: usize| (mul_p4(y, at(&lifts[i], z, P4)) + mul_p4(w, at(&lifts[i + 1], z, P4))) % P4;
            ((pair(0) + mul_p4(mul_p4(w, w), pair(2))) % P4) as i64
        };
        for x in 0..P {
            let y = (at(&cells, x, P) + P * (x * x * x + 5)) % P4;
            assert_eq!(lifted(y), map.value(x).rem_euclid(P4 as i64));
        }
        assert_ne!(lifted(16), lifted(16 + P), "control: outside the cells the upper digits show");
    }
    assert_eq!([16, 17, P - 17].map(|x| STEP_MAPS[0].value(x)), [0, 14, -14]);
}

#[test]
fn the_signs_follow_from_the_power_of_iota() {
    let (polynomial, half) = (quarter_polynomial(), P.div_ceil(2));
    for x in 0..P {
        let u = at(&polynomial, x * x % P, P);
        let high = ((1 + IOTA) * powm(u, 3, P) + (1 + P - IOTA) * u) % P * half % P;
        assert_eq!(signs(x), [centred(high, P), centred(u * u % P, P)]);
    }
    assert_eq!([0, 96, 97, 193, 384].map(signs), [[1, 1], [1, 1], [1, -1], [-1, 1], [-1, -1]]);
}

#[test]
fn the_golay_pair_is_complementary() {
    let sums = |pair: [[i64; 10]; 2]| -> Vec<i64> {
        let one = |g: &[i64; 10], d: usize| (0..10).map(|z| g[z] * g[(z + d) % 10]).sum::<i64>();
        (0..10).map(|d| pair.iter().map(|g| one(g, d)).sum()).collect()
    };
    assert_eq!(sums(GOLAY_PAIR), [20, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    let mut other = GOLAY_PAIR;
    other[0][3] *= -1;
    assert_ne!(sums(other), sums(GOLAY_PAIR), "control: one changed sign breaks the pair");
}

#[test]
fn no_place_serves_twice() {
    let each = |count: usize| (0..ATTEMPTS).flat_map(move |k| (0..count).map(move |i| (k, i)));
    let place = |(k, j)| {
        let NoncePlace { ciphertext, place, coordinate } = nonce_place(k, j);
        (ciphertext, place, coordinate)
    };
    let masks = [5, 11, 17].map(|place| (1, place, 1));
    assert!(distinct(each(POLYS).map(place).chain(masks).collect()));
    let signs = |(k, i)| [0, 1].map(|step| (mask_place(k), on_cycle(mask_bit(k, i), step)));
    assert!(distinct(each(MASK_BITS).flat_map(signs).collect()));
    assert!(distinct(each(SMOOTHING_TERMS).map(|(k, i)| smoothing_slot(k, i)).collect()));
    let smoothing = (0..6).map(|row| smoothing_slot(0, 256 * row).0);
    assert!(distinct(SQUARE_PLACES.iter().flat_map(|&c| [c, c + 10]).chain(smoothing).collect()));
    assert!(!distinct(vec![place((0, 0)), place((0, 0))]), "control");
}

#[test]
fn the_offset_is_half_the_weights_of_the_mask() {
    assert_eq!(SMOOTHING.iter().map(|group| group.0).sum::<usize>(), SMOOTHING_TERMS);
    assert_eq!(MASK_OFFSET, mul_p4((0..MASK_BITS).map(bit_weight).sum::<u64>() % P4, P4.div_ceil(2)));
}

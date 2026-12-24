//! Tests of the error lines that the opening charges for its outside points (moraine-flat.md, section 6).
use super::*;

/// Checks that each level's outside-point line charges the squared list times 2^(size - 1), at the size before the fold.
#[cfg(not(feature = "gf192"))]
#[test]
fn each_outside_point_has_its_line() {
    for pin in &flat_verify::pins::PINS {
        let (lines, mut size) = (errors(pin).lines, pin.log_rows());
        for (l, v) in pin.opening.levels.iter().enumerate() {
            let shape = (size - v.fold, v.log_inv_rate);
            let list = analysed(shape, v.queries, pin.opening.grinding[l + 1], 2f64.powi(size as i32)).list;
            let line = lines.iter().find(|x| x.0 == format!("level {l}: outside point")).unwrap().1;
            let want = |size: usize| FIELD_BITS - (list * list).log2() - (size - 1) as f64;
            assert!((line - want(size)).abs() < 1e-9 && (line - want(size + 1)).abs() > 0.5);
            size -= v.fold
        }
    }
}
#[test]
fn outside_points_take_the_square_of_the_list() {
    for (list, size) in [(2500.0f64, 13), (40.0, 16)] {
        let line = |charge: f64| 256.0 - charge.log2();
        let ours = line(outside_charge(list, 2f64.powi(size)));
        assert_eq!(ours, line(list * list * 2f64.powi(size - 1)));
        assert!(ours < line(list * (list - 1.0) / 2.0 * 2f64.powi(size)));
    }
}

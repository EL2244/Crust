//! Each class has the parameters that the specifications print.
include!("kit/name.rs");

use flat_verify::pins::*;

const TEXT: &str = include_str!("../../../../specs/moraine-flat.md");

#[cfg(not(feature = "gf128"))]
fn steps(s: &Schedule) -> String {
    let levels: Vec<_> =
        s.levels.iter().map(|l| format!("({}, {}, {})", l.fold, l.log_inv_rate, l.queries)).collect();
    let grinding: Vec<_> = s.grinding.iter().map(u32::to_string).collect();
    format!("{} | {}", if levels.is_empty() { "none".into() } else { levels.join(" ") }, grinding.join(", "))
}
/// The script that counts the round errors at category 1 takes the same levels.
#[cfg(feature = "gf128")]
#[test]
fn the_count_of_errors_takes_these_levels() {
    let script = include_str!("../../../calc/aggregate/flat-small.py");
    for p in PINS {
        let levels = p.shapes().into_iter().map(|[k, rate, gq, t]| format!("({k}, {rate}, {gq}, {t})"));
        let (aim, levels) = (["fast", "small"][p.byte as usize % 2], levels.collect::<Vec<_>>().join(", "));
        let line = format!("    ({}, \"{aim}\"): [{levels}],\n", p.n);
        assert!(script.contains(&line), "{line}")
    }
}
/// Section 7: the table of levels, the widths of the nonce blocks and the named nonces.
#[cfg(feature = "gf128")]
#[test]
fn the_whole_forms_at_category_1() {
    let class = |byte: u8| PINS.iter().find(|p| p.byte == byte).unwrap();
    let levels = |p: &Pin| {
        let shape = |[k, rate, gq, t]: [usize; 4]| format!("({k},{rate},{gq},{t})");
        p.shapes().into_iter().map(shape).collect::<Vec<_>>().join(" ")
    };
    for (bytes, column, rows) in [
        (&[198, 230][..], "198, none, 230", "5"),
        (&[200, 232], "200, none, 232", "6"),
        (&[202, 218, 234], "202, 218, 234", "7; 6 at byte 235"),
    ] {
        for byte in bytes {
            let (fast, small) = (class(*byte), class(byte + 1));
            let row = format!("| {} | {column} | {rows} | {} | {} |", fast.n, levels(fast), levels(small));
            assert!(TEXT.contains(&row), "{row}");
            let r = rows[..1].parse().unwrap();
            assert_eq!(
                (fast.row_bits, small.row_bits, small.n),
                (r, if *byte == 234 { 6 } else { r }, fast.n)
            )
        }
    }
    let width =
        |byte: u8| format!("{},{:03}", class(byte).nonce_bits() / 1000, class(byte).nonce_bits() % 1000);
    let widths = |bytes: [u8; 3]| bytes.map(|b| format!("{}, {}", width(b), width(b + 1))).join("; ");
    let line =
        format!("is {} with a digest, and {} with none", widths([198, 200, 202]), widths([230, 232, 234]));
    assert!(TEXT.contains(&line), "{line}");
    assert_eq!([width(218), width(219)], [width(202), width(203)]);
    assert!(PINS.iter().all(|p| (p.grind_first, p.grind_roots) == (8, 18)));
    assert_eq!([GRIND_ROUNDS, GRIND_EACH, GRIND_MU, GRIND_ZEROCHECK, GRIND_SKIP], [6, 16, 18, 19, 21]);
}
/// Section 9.
#[cfg(feature = "gf256")]
#[test]
fn the_whole_and_half_forms_at_category_3() {
    for p in &PINS {
        let (form, s) = (if p.form == Form::Whole { "whole" } else { "half" }, &p.opening);
        let shape = format!("{}, {}, {}", s.row_slot_bits, s.column_word_bits, s.word_blocks);
        let row = format!("| {form}, {} | {shape} | {}, {} | {} |", p.n, s.log_inv_rate, s.queries, steps(s));
        assert!(TEXT.contains(&row), "{row}");
        assert_eq!((p.row_bits, p.grind_first, p.grind_roots), (2 + p.n / 2, 11, 12))
    }
    assert_eq!(PINS.map(|p| p.byte), [134, 136, 138, 170, 150, 152, 154, 186]);
    assert!(TEXT.contains("Category 3 grinds `g2 = 11` and `g6 = 12`") && GRIND_ROUNDS == 0);
}
/// The appendix, section 4.
#[cfg(not(feature = "gf128"))]
#[test]
fn the_registered_form() {
    let (low, high) =
        include_str!("../../../../specs/moraine-flat-registered.md").split_once("`n`, category 3").unwrap();
    let (text, first, slack, byte) =
        if cfg!(feature = "gf192") { (low, 0, 49, 134) } else { (high, 11, 52, 208) };
    for p in &REGISTERED {
        let (b, s, f) = (&p.base, &p.base.opening, &p.folds);
        let link = format!("{}; {}; {}", b.row_bits, p.entry_low_bits(), p.top);
        let c1 = format!("{}, {}, {}", s.row_slot_bits, s.log_inv_rate, s.queries);
        let c2 = format!("{}, {}, {}", f.log_rows, f.log_inv_rate, f.queries);
        let tree = format!("{}, {}", p.queries, p.grind_queries);
        let row = format!("| {} | {link} | {tree} | {c1} | {c2} | {} |", b.n, steps(s));
        assert!(text.contains(&row), "{row}");
        assert_eq!((b.grind_first, b.grind_roots as usize + slack), (first, p.top));
        assert_eq!((s.column_word_bits, s.word_blocks), (0, 1));
        assert_eq!(b.byte as usize, byte + b.n + if b.digest == Rounding::Rounded { 0 } else { 32 })
    }
    assert!(TEXT.contains("grinds `g2 = 0` at category 1 and `g2 = 11` at category 3"));
}

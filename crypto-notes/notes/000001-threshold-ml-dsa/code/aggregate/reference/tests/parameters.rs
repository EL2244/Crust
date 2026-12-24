//! The parameters of the inner proof are those that section 1 of its specification prints.
use aggregate_reference::constants::inner;

#[test]
fn each_class_has_its_column_of_the_table() {
    let text = include_str!("../../../../specs/aggregate-inner-proof.md");
    let rows =
        text.lines().skip_while(|line| !line.starts_with("| `par`")).take_while(|line| !line.is_empty());
    for (column, nu) in [(2, 8), (3, 10), (4, 12)] {
        let cells = rows.clone().map(|row| row.split('|').nth(column).unwrap());
        let printed = cells.collect::<String>().replace(|c: char| !c.is_ascii_digit(), "");
        let p = inner(nu).unwrap();
        let held = format!(
            "{:?}",
            (
                (&p.par[2..5], p.lr, p.le, p.lc, p.mult, p.lm, p.we, p.wec, p.wk, p.wkc, p.ck, p.mc),
                (p.nclear, p.lv, p.hc, p.kb, p.g0, p.group0_rows, p.group1_rows, p.o2_columns),
                (p.levels, p.pow, p.words)
            )
        );
        assert_eq!(held.replace(|c: char| !c.is_ascii_digit(), ""), printed, "nu = {nu}");
    }
}

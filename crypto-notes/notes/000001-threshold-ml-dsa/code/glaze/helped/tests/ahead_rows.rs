//! The rows that serve helpers ahead only are those of the specification, and they sign.
#[allow(dead_code)]
mod common;
use common::{Source, ahead, keys};
use glaze_helped::ahead::Shape;
use glaze_helped::rows::{Kind, LATER, Row, find};
use harness::Meter;
use harness::seed::Seeds;
use pingo::params::derive;

/// The cells of the lines of a table.
fn table(from: &str, to: &str) -> Vec<Vec<&'static str>> {
    let text = include_str!("../../../../specs/glaze-helped-ahead.md");
    let lines = text.split(from).nth(1).unwrap().split(to).next().unwrap().lines();
    lines.filter(|l| l.starts_with('|')).skip(2).map(|l| l.trim_matches('|').split('|').collect()).collect()
}

fn numbers(cell: &str) -> Vec<i64> {
    let plain = cell.replace(',', "");
    plain.split(|c: char| !c.is_ascii_digit()).filter_map(|x| x.parse().ok()).collect()
}

#[test]
fn rows_and_keys_are_those_of_the_specification() {
    let (rows, ramps) = (table("**Table 1.**", "**Table 2.**"), table("**Table 2.**", "## 3."));
    assert_eq!((rows.len(), ramps.len()), (LATER.len(), 3));
    for (cells, r) in rows.iter().zip(&LATER) {
        let printed: Vec<i64> = cells[1..].iter().map(|c| numbers(&c.replace('.', ""))[0]).collect();
        let name = [["ramp", "teams", "triangle"][r.kind as usize], "stock triangle"][r.stock as usize];
        let (b, d) = (r.base, derive(&r.base));
        let row = [b.n as i64, b.f as i64, b.dev1, b.dev2, b.b, b.level, b.chain as i64];
        let derived = [d.b, d.low as i64, d.high as i64, d.far as i64, d.extra as i64];
        assert_eq!((cells[0].trim(), &printed[..7], &printed[7..]), (name, &row[..], &derived[..]));
        assert_eq!((b.t, b.active, ahead::plan(r).level()), (2 * b.f + 1, b.f + 1, b.n - b.f));
    }
    for (cells, r) in ramps.iter().zip(&LATER) {
        let mut built = vec![r.base.n as i64, r.base.active as i64, ahead::plan(r).widest() as i64, r.lcm()];
        built.extend(r.piece.map(|x| x as i64));
        for e in r.estimates.iter().filter(|e| e.size > 0) {
            built.extend([e.size as i64, e.noise[0] as i64, e.noise[1] as i64]);
            built.extend(&e.beta[..e.size]);
            assert!(e.beta[e.size..].iter().all(|&x| x == 0));
        }
        assert_eq!(numbers(&cells.join("|")), built);
    }
    for r in &LATER[3..] {
        let small = find(Kind::Triangle, r.stock, 5, 3).unwrap();
        assert_eq!((r.piece, r.estimates), (small.piece, small.estimates));
    }
}

/// On dealt keys and in both forms.
fn sign(rows: &[Row]) {
    for row in rows {
        let (plan, seeds, mut m) = (ahead::plan(row), Seeds::Fixed("later"), Meter::new(row.base.n));
        let (set, signers) = ahead::sets(&plan, 3);
        let own = keys::keys(&keys::deal(&plan, &seeds.get("deal", 0, 0)).unwrap().0, &set, &signers);
        for coin in [false, true] {
            let shape = Shape { coin, series: 3, blocks: 1, attempts: 1 };
            let run = ahead::pool(&mut m, &own, shape, Source::Middle(0), seeds, coin as u64, &|_, _| {});
            run.unwrap().sign(&mut m, b"", b"a message").unwrap();
        }
    }
}

/// Five to seven signers, and spare holders who take no part.
#[test]
fn the_ramps_sign() {
    sign(&LATER[..3]);
}

#[test]
#[ignore = "takes minutes"]
fn nine_of_17_sign_on_triangles() {
    sign(&LATER[3..]);
}

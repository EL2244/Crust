//! Calls, free words and rows of the gadgets and of the seven circuits.
use list_proof::{circuit::*, gadgets::*, proofs::*};
use prover::{cx::*, shape::Shape};
fn main() {
    let count = |tiles, pairs, wides, walks| {
        let mut c = Cx::new(Mode::Setup, &Shape::mid());
        let s = (0..=WORDS).map(|_| c.word(0)).collect();
        section(&mut G { c: &mut c, f: &mut Faults::default() }, Sizes { tiles, pairs, wides, walks }, s, &Section::default());
        let r = c.rows();
        [c.n.hash, c.n.aux, r[0] + r[2], r[1]].map(|x| x as f64)
    };
    let none = count(0, 0, 0, 0);
    println!("{:<26}{:>9}{:>12}{:>14}{:>13}", "", "calls", "free words", "product rows", "linear rows");
    for (name, c, n) in [
        ("opening and closing", none.map(|x| 2. * x), 1.),
        ("slot, with its tile's share", count(3, 0, 0, 0), 48.),
        ("pair", count(0, 6, 0, 0), 6.),
        ("wide step (8 groups)", count(0, 0, 3, 0), 3.),
        ("step of the walk", count(0, 0, 0, 12), 12.),
    ] {
        let [a, b, c, d] = std::array::from_fn(|i| (c[i] - none[i]) / n);
        println!("{name:<26}{a:>9.1}{b:>12.1}{c:>14.1}{d:>13.1}");
    }
    let f = frames();
    println!(
        "\n{:<8}{:>9}{:>9}{:>12}{:>10}{:>10}{:>10}{:>10}",
        "circuit", "blocks", "calls", "free words", "products", "sums", "linear", "entries"
    );
    for (l, (c, n)) in f.specs.iter().zip(&circuits(&f)) {
        let entries: usize = c.rep.iter().chain(&c.top).map(|m| (0..m.rows()).map(|r| m.row(r).len()).sum::<usize>()).sum();
        println!(
            "{:<8}{:>9}{:>9}{:>12}{:>10}{:>10}{:>10}{:>10}",
            l.name,
            c.sh.cap() - c.sh.zb(),
            n.hash,
            n.aux,
            n.mul,
            n.dot,
            n.lin,
            entries
        );
    }
    [COMMON, WIDE].iter().for_each(|&i| println!("{SECTIONS} sections of {:?}", sizes(i)));
}

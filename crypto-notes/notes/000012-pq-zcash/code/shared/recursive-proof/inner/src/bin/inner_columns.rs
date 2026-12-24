//! inner_columns h|s|l|hc|sc|hu|su N DIR: makes N proofs, in turn honest, with a flipped bit, and for a table with a flipped bit.
//! Writes the verifier's columns to DIR/0, DIR/1, ... for lean/systems/recursive-machine-checks/tools/InnerColumns.lean,
//! and prints what that program should print: the start string, the record of a toy chain, and the verdicts.
use inner::toy::{deep_table, quads};
use inner::{columns, prove, verify, EpochTree, Format};

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let pk = [11, 12, 13, 14];
    let f = match &a[1][..] {
        "h" => Format::history(pk),
        "s" => Format::service(pk),
        "l" => Format::list(pk),
        "hc" => Format::history_cube(pk),
        "sc" => Format::service_cube(pk),
        "hu" => Format::history_unique(pk),
        _ => Format::service_unique(pk),
    };
    println!("FD {:?}", f.fd);
    let value = |e: u64, i: u64| [e, i, 0, (e + 1).wrapping_mul(i + 1).wrapping_mul(0x9e3779b97f4a7c15)];
    let record = (0..6).fold([0; 4], |p, e| EpochTree::new(&pk, e, (0..e * e * e).map(|i| value(e, i)).collect(), p).record);
    println!("record {record:?}");
    for n in 0..a[2].parse::<u64>().unwrap() {
        let [x, y, z, _] = quads(n, 1)[0];
        let mut t = deep_table(&f, 1 + x as usize % 4, y % 40, 1 + (x >> 8) as usize % 13);
        if n % 3 == 2 && t.lines() > 0 {
            let i = z as usize % t.words.len();
            t.words[i] ^= 1 << (z >> 58);
        }
        let mut p = prove(&f, &t).unwrap();
        if n % 3 == 1 {
            let i = z as usize % p.len();
            p[i] ^= 1 << (z >> 58);
        }
        let c = columns(&f, &t.statement, &p);
        let blocks = (0..=c.calls.len()).chain(1 << 20..(1 << 20) + c.names.len());
        let mut o = vec![];
        for x in blocks.flat_map(|b| 256 * b + 166..256 * b + 256).filter(|x| c.get(*x) != 0) {
            o.extend([x as u64, c.get(x)]);
        }
        std::fs::write(format!("{}/{n}", a[3]), prover::hash::bytes_of(&o)).unwrap();
        println!("{n} {}", verify(&f, &t.statement, &p));
    }
}

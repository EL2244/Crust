//! search NB ROWS K0 BLOCKS LEAVES GRIND MODE [unseeded]: the shortest two-level shapes with 132 bits a round by the
//! base's formula, room for BLOCKS blocks, at most LEAVES leaves in the first tree and GRIND bits of grinding.
//! MODE is 1 for BLAKE3 as the oracle and 3 for SHAKE256. Each line is longer than the last and hashes fewer words.
use prover::circuit::*;

fn words(s: &Shape) -> usize {
    let mut c = Cx::native();
    prover::verify::verify_in(&mut c, &Circuit::empty(&Shape { block: &ladder::block::KECCAK, ..s.clone() }), Default::default(), &Default::default(), &[]);
    c.n.read
}
/// The least t for which the shape has 132 bits, if any.
fn least(mut set: impl FnMut(usize) -> Shape, range: std::ops::Range<usize>) -> Option<Shape> {
    range.map(|t| set(t)).find(|s| s.bits() >= 132.)
}
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    if a.len() < 7 {
        eprintln!("usage: search NB ROWS K0 BLOCKS LEAVES GRIND MODE [unseeded]");
        std::process::exit(2)
    }
    let n: Vec<usize> = a[..7].iter().map(|x| x.parse().unwrap()).collect();
    let (nb, rows, k0, blocks, leaves, g) = (n[0], n[1], n[2], n[3], n[4], n[5] as u32);
    let mode = n[6];
    let mut best = vec![];
    for k in 3..=5 {
        for mm in if a.len() > 7 { 0..1 } else { 2..5 } {
            let nfin = (blocks << (8 - k0)).div_ceil(1 << k).next_multiple_of(1 << mm);
            if nfin > 1 << (nb + 8 - k0 - k) {
                continue;
            }
            let head = format!("{nb},{rows},1,1,8,{mode},{nfin}");
            for d0 in 10..=15 {
                // the first level alone: the same code with one level
                let one = |t: usize| Shape::parse(&format!("{nb},{rows},1,1,8,{mode},{},{k0},{d0},{t},{g}", nfin << k));
                let Some(t0) = least(one, 2..65).map(|s| s.lv[0].t).filter(|t| t << d0 <= leaves) else { continue };
                for d1 in 9..=14 {
                    let level = |t: usize| format!("{head},{k0},{d0},{t0},{g},{k},{d1},{t},{g}");
                    if a.len() > 7 {
                        best.extend(least(|t| Shape::parse(&level(t)), 2..65));
                        continue;
                    }
                    for t in 12..26 {
                        // the largest threshold that the queries allow, then the fewest seeds
                        let thr = (((g as f64 - 132.) / t as f64).exp2() * (t << d1) as f64) as usize + 1;
                        let top = (thr + 2).saturating_sub(nfin) / 3;
                        best.extend(least(|r| Shape::parse(&format!("{}/{r},{thr},{mm}", level(t))), 2..top + 1)
                            .filter(|s| s.mp() <= s.m(1) + 1 && mm < s.m(1)));
                    }
                }
            }
        }
    }
    let mut best: Vec<(usize, Shape)> = best.into_iter().map(|s| (8 * words(&s), s)).collect();
    best.sort_by_key(|x| x.0);
    let mut cheapest = usize::MAX;
    for (b, s) in &best {
        let lv: Vec<String> = s.lv.iter().map(|l| format!("{},{},{},{}", l.k, l.d, l.t, l.g)).collect();
        let pin = s.pin.map_or(String::new(), |p| format!("/{},{},{}", p.rho, p.a, p.mm));
        let cells: usize = s.lv.iter().enumerate().map(|(l, v)| (v.t << v.d) * prover::verify::fmt(s, l).total()).sum();
        if cells >= cheapest {
            continue;
        }
        cheapest = cells;
        println!("{nb},{rows},1,1,8,{mode},{},{}{pin}  {b} B  {:.2} bits  {} words hashed", s.nfin, lv.join(","), s.bits(), cells);
    }
}

//! search OPTIONS WORDS HIDING BINARY CALLS PIN: shapes with round error at most 2^-132 for a circuit of CALLS calls, with one or two levels.
//! Prints those that no other beats in both length and a rough cost of committing, opening and grinding, in milliseconds.
use pinned::shape::*;

const TARGET: f64 = 132.;
fn cost(s: &Shape) -> f64 {
    let level = |l: usize| {
        let (v, w, m) = (s.lv[l], s.leaf_words(l) as f64, s.m(l) as f64);
        let hide = if l > 0 || !s.zk {
            0.
        } else if s.opt.sealed {
            40.
        } else {
            3.5 * w
        };
        (v.t << v.d) as f64 * (w * (1.6 + 0.4 * m) + hide + 15.) + 0.6 * w * (v.t * s.dim(l)) as f64 + 12. * 2f64.powi(v.g as i32)
    };
    (0..s.lv.len()).map(level).sum::<f64>() * 1e-6
}
fn valid(s: &Shape) -> bool {
    std::panic::catch_unwind(|| s.check()).is_ok()
}
/// the least number of queries at level l, with the best seeds and threshold if it is pinned
fn fit(s: &mut Shape, l: usize) -> bool {
    for t in 2..=200 {
        s.lv[l].t = t;
        let (n, k) = (t << s.lv[l].d, s.dim(l));
        if n < 2 * k {
            continue;
        }
        let Some(p) = s.pinned(l) else {
            if s.johnson_bits(l) >= TARGET {
                return true;
            }
            continue;
        };
        // the largest threshold that the queries allow, then the fewest seeds
        let a = (n as f64 * 2f64.powf((s.lv[l].g as f64 - TARGET - 0.01) / t as f64)) as usize + 1;
        for rho in 4..=a.saturating_sub(k) / 3 {
            s.pin = Some(Pin { rho, a, mm: p.mm });
            let b = s.pin_bits().unwrap();
            if b[2] < TARGET || rho > 160 {
                break;
            }
            if b[0] >= TARGET {
                return true;
            }
        }
    }
    false
}
fn main() {
    std::panic::set_hook(Box::new(|_| ()));
    let a: Vec<String> = std::env::args().skip(1).collect();
    if a.len() != 6 || a[1..].iter().any(|x| x.parse::<usize>().is_err()) {
        eprintln!("usage: search OPTIONS WORDS HIDING BINARY CALLS PIN");
        std::process::exit(2)
    }
    let n = |i: usize| a[i].parse::<usize>().unwrap();
    let (words, zk, bin, calls, pin, layered) = (n(1), n(2), n(3), n(4), n(5) == 1, a[0] == "L");
    let mut found: Vec<(f64, f64, usize, String)> = vec![];
    for k0 in if layered { 5..=9 } else { 6..=6 } {
        for k1 in 0..=6 {
            for mm in if pin { 2..=5 } else { 0..=0 } {
                let levels = if k1 == 0 { format!("{k0},9,9,9") } else { format!("{k0},9,9,9,{k1},9,9,9") };
                let first = if layered { words.next_multiple_of(1 << 7usize.saturating_sub(k0)) } else { words / 4 };
                let mut s = Shape::parse(&format!(
                    "{}:12,{first},1,{zk},{},{bin},1,{levels}{}",
                    a[0],
                    8 * zk,
                    if pin { format!("/9,9,{mm}") } else { String::new() }
                ));
                let blocks = calls + 1 + s.zb();
                s.nb = lg(blocks);
                if k0 + k1 + mm >= s.nb + s.wb() || k1 == 0 && !(pin && layered) {
                    continue;
                }
                s.nfin = (blocks << s.lo() >> s.xb()).div_ceil(1 << k1).next_multiple_of((1 << mm).max(1 << s.lo() >> k1));
                s.nfin += (1 << mm) * (s.cap() < blocks) as usize;
                let options = |s: &Shape, l: usize| -> Vec<(Level, Option<Pin>)> {
                    let grid = (8..=18).flat_map(|d| (12..=if zk == 1 { 24 } else { 27 }).map(move |g| (d, g)));
                    grid.filter_map(|(d, g)| {
                        let mut s = s.clone();
                        (s.lv[l].d, s.lv[l].g) = (d, g);
                        fit(&mut s, l).then(|| (s.lv[l], s.pin))
                    })
                    .collect()
                };
                let (first_level, last_level) = (options(&s, 0), options(&s, s.last()));
                for (u, _) in first_level.iter().take(if k1 == 0 { 1 } else { 999 }) {
                    for (v, p) in &last_level {
                        let last = s.last();
                        (s.lv[0], s.pin) = (*u, *p);
                        s.lv[last] = *v;
                        let (c, b) = (cost(&s), s.mean_bytes());
                        if found.iter().all(|f| f.0 > c || f.1 > b) && valid(&s) {
                            found.retain(|f| f.0 < c || f.1 < b);
                            let lv: Vec<String> = s.lv.iter().map(|v| format!("{},{},{},{}", v.k, v.d, v.t, v.g)).collect();
                            let p = s.pin.map_or(String::new(), |p| format!("/{},{},{}", p.rho, p.a, p.mm));
                            found.push((
                                c,
                                b,
                                s.verifier_calls(),
                                format!("{}:{},{first},1,{zk},{},{bin},{},{}{p}", a[0], s.nb, 8 * zk, s.nfin, lv.join(",")),
                            ));
                        }
                    }
                }
            }
        }
    }
    found.sort_by(|x, y| x.0.total_cmp(&y.0));
    let mut shown = 0.;
    for f in found.iter().filter(|f| f.0 > 40.) {
        if f.0 > 1.08 * shown {
            println!("cost {:.0}, {:.0} B, {} calls: {}", f.0, f.1, f.2, f.3);
            shown = f.0;
        }
    }
}

//! unpinned SHAPE.. : for each pinned shape, the shortest proof of the same circuit size without the pin.
//! The first level is kept. The pinned level is replaced by one or two ordinary levels, each at 132 bits or more
//! and with no more grinding than the shape's largest. Their trees are no deeper than the pinned level's, or up to four levels deeper,
//! which makes the code longer and the prover slower.
use prover::circuit::{Circuit, Cx, Level, Shape};

/// (proof bytes, hash calls of the verifier)
fn cost(s: &Shape) -> (usize, usize) {
    let mut c = Cx::native();
    prover::verify::verify_in(&mut c, &Circuit::empty(s), Default::default(), &Default::default(), &[]);
    (8 * c.n.read, c.n.hash)
}

/// The shape with these (k, d) after the kept levels, and the fewest queries that reach 132 bits.
fn with_levels(pinned: &Shape, tail: &[(usize, usize)]) -> Option<Shape> {
    let kept = pinned.lv.len() - 1;
    let g = pinned.lv.iter().map(|l| l.g).max().unwrap();
    let (dim, folded) = (pinned.dim(kept - 1), tail.iter().map(|x| x.0).sum::<usize>());
    if dim % (1 << folded) != 0 {
        return None;
    }
    let mut s = Shape { pin: None, nfin: dim >> folded, lv: pinned.lv[..kept].to_vec(), ..pinned.clone() };
    s.lv.extend(tail.iter().map(|&(k, d)| Level { k, d, t: 128, g }));
    if s.bits() < 132. {
        return None;
    }
    for l in kept..s.lv.len() {
        while s.lv[l].t > 2 {
            s.lv[l].t -= 1;
            if s.lv[l].t << s.lv[l].d < s.dim(l) + 2 || s.bits() < 132. {
                s.lv[l].t += 1;
                break;
            }
        }
    }
    Some(s)
}

fn main() {
    for a in std::env::args().skip(1) {
        let pinned = Shape::parse(&a);
        let (bytes, calls) = cost(&pinned);
        println!("{a}: {bytes} B, {calls} calls to verify");
        for deeper in [0, 2, 4] {
            let depth = pinned.lv.last().unwrap().d + deeper;
            let level = || (1..=5).flat_map(move |k| (4..=depth).map(move |d| (k, d)));
            let tails = level().map(|x| vec![x]).chain(level().flat_map(|x| level().map(move |y| vec![x, y])));
            let best = tails.filter_map(|t| with_levels(&pinned, &t)).min_by_key(|s| cost(s).0).unwrap();
            best.check();
            let (b, c) = cost(&best);
            let tail: Vec<_> = best.lv[pinned.lv.len() - 1..].iter().map(|l| (l.k, l.d, l.t, l.g)).collect();
            let more = |x: usize, y: usize| 100. * (x as f64 / y as f64 - 1.);
            println!("  no pin, depth + {deeper}: {b} B (+{:.0}%), {c} calls (+{:.0}%), {:.2} bits, final length {}, levels {tail:?}",
                more(b, bytes), more(c, calls), best.bits(), best.nfin);
        }
    }
}

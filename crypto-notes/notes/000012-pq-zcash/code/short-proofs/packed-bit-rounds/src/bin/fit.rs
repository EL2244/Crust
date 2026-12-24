//! For each system and merge shape, the n_r and n_f that give the shortest proof into which the circuit fits.
use prover::circuit::*;
use rayon::prelude::*;
use skew::demo::*;

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let lines: Vec<String> = (0..3)
        .into_par_iter()
        .map(|s| {
            let (mut wide, mut out) = (vec![], NAMES[s].to_string());
            for m in 0..4 {
                let fits = |p| {
                    std::panic::catch_unwind(|| {
                        let sh = shape(m, p);
                        Any::new(
                            s,
                            Circuit::empty(&wallet_shape()),
                            if m == 0 { binary_tree(&sh) } else { wide_tree(&[&wide[..], &[sh]].concat()) },
                        );
                    })
                    .is_ok()
                };
                let best = (49..=52)
                    .into_par_iter()
                    .filter(|r| fits((*r, 512)))
                    .map(|r| {
                        let (mut lo, mut hi) = (256, 512);
                        while lo + 1 < hi {
                            let mid = (lo + hi) / 2;
                            if fits((r, mid)) { hi = mid } else { lo = mid }
                        }
                        (r, hi)
                    })
                    .min_by_key(|p| size(s, &shape(m, *p)).0)
                    .unwrap();
                if m > 0 {
                    wide.push(shape(m, best));
                }
                out += &format!(" {:?}", best);
            }
            out
        })
        .collect();
    println!("(n_r, n_f) for the 2-to-1 merge, the 16-to-1 and 8-to-1 merges, the first wrap and the block proof");
    for l in lines {
        println!("{l}");
    }
}

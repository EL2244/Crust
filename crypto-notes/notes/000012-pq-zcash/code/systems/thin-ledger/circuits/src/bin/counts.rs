//! Hash calls of each circuit, part by part, and the smallest proof shape that holds it.
use circuits::{relation::*, sample, seal, shapes::*, *};
use prover::circuit::*;

fn show(name: &str, n: &Count, parts: &[(&str, usize)], fit: Option<usize>) {
    println!("{name}: {} calls, {} adders, fits {}", n.hash, n.alu, fit.map_or("no shape".into(), |c| c.to_string()));
    for (part, calls) in parts {
        println!("    {part}: {calls}");
    }
}
fn main() {
    for p in [LOW, HIGH, LOW.with_swap(), HIGH.with_swap()] {
        let tag = format!("{}{}", p.name, if p.swap { ", with the swap" } else { "" });
        println!("== {tag}; forest path {}", p.forest());
        let steps = work_steps(&p);
        let mut list = vec![Proof::Pay { outputs: 1 }, Proof::Pay { outputs: 2 }];
        if !p.swap {
            list.extend([
                Proof::Pay { outputs: 8 },
                Proof::Pay { outputs: 32 },
                Proof::Fund { outputs: 2 },
                Proof::Work { steps },
            ]);
        }
        for (i, s) in list.into_iter().enumerate() {
            let mut c = Cx::native();
            let parts = relation(&mut c, &p, s, &Wit::default());
            show(
                &format!("{s:?}"),
                &c.n,
                if i == 0 || i == 5 { &parts } else { &[] },
                smallest(|c| {
                    relation(c, &p, s, &Wit::default());
                })
                .map(|x| x.0),
            );
        }
        if p.swap {
            continue;
        }
        // the nine wallet circuits, in the two geometries of the tower
        let small = SHAPES[if p.block == LOW.block { 2 } else { 4 }];
        let all = [1, 2, 8, 32]
            .into_iter()
            .flat_map(|outputs| [Proof::Pay { outputs }, Proof::Fund { outputs }])
            .chain([Proof::Work { steps }]);
        for s in all {
            println!(
                "geometry of {s:?}: room for {}",
                [small, SHAPES[7]]
                    .iter()
                    .find(|g| setup(g.1, |c| {
                        relation(c, &p, s, &Wit::default());
                    })
                    .is_some())
                    .unwrap()
                    .0
            );
        }
    }
    let w = sample::sealing(&[vec![0; 48]]);
    let mut c = Cx::native();
    let parts = seal::seal(&mut c, &w).meter;
    println!("== seal");
    show(
        "54 seal slots",
        &c.n,
        &parts,
        smallest(|c| {
            seal::seal(c, &w);
        })
        .map(|x| x.0),
    );
}

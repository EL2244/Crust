//! plain-calls sizes | times 81|128
use plain_calls::*;
use prover::{cx::*, node::*, shape::*, verify::*};
use std::time::Instant;

/// Hash calls that the verifier makes.
fn calls(sh: &Shape) -> usize {
    let mut c = Cx::native();
    verify(&mut c, sh, &Default::default(), &Default::default(), &[], &mut Given(Default::default(), Default::default()));
    c.n.hash
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let w: Vec<&str> = a[1..].iter().map(|x| &x[..]).collect();
    assert!(matches!(w[..], ["sizes"] | ["times", "81" | "128"]), "usage: plain-calls sizes | times 81|128");
    if a[1] == "sizes" {
        for (v, name) in [
            (Variant::Seeded, "seeded"),
            (Variant::Johnson, "Johnson"),
            (Variant::CubeRoot, "cube root"),
            (Variant::Unique, "unique"),
        ] {
            for (sh, n) in Shape::variant(v).iter().zip(["Pool", "Seal", "Big", "Mid"]) {
                println!(
                    "{name} {n}: {} bytes of proof, {} keyed calls, {} plain calls",
                    8 * Frames::proof_words(sh),
                    calls(sh),
                    calls(&sh.on_plain_calls())
                );
            }
            for id in [6, 7, 65, 16, 17, 18, 19] {
                let [k, p] = [false, true].map(|p| frames(v, p).setup(id).0.n.hash);
                let f = frames(v, false);
                let sh = &f.spec(id).shape;
                println!("{name} frame {}: {k} keyed calls, {p} plain calls, of {}", f.spec(id).name, sh.cap() - sh.zb() - 1);
            }
        }
        return;
    }
    let v = if a[2] == "81" { Variant::Seeded } else { Variant::CubeRoot };
    let sys = [false, true].map(|plain| system(v, plain));
    let median = |mut t: Vec<f64>| {
        t.sort_by(f64::total_cmp);
        t[t.len() / 2]
    };
    // n runs in each mode, in turn; every slot takes the same child
    let step = |id: u64, kid: Option<&[Object; 2]>, n: usize| {
        let (s, mut t, mut out) = (sys[0].frames.spec(id), vec![], [Object::default(), Object::default()]);
        for i in 0..n {
            t.push([0, 1].map(|m| {
                let (app, kids) = (Gadget { code: &code, data: &[i as u64] }, vec![kid.map(|k| &k[m]); s.slots.len()]);
                let (strings, now) = (strings(), Instant::now());
                out[m] = sys[m]
                    .step(id, &kids.into_iter().flatten().collect::<Vec<_>>(), if s.passes { &Pass } else { &app }, &strings)
                    .unwrap();
                let (proved, now) = (now.elapsed().as_secs_f64(), Instant::now());
                assert!(sys[m].check(&out[m]));
                [proved, now.elapsed().as_secs_f64()]
            }));
        }
        let [p, c] =
            [0, 1].map(|k| [median(t.iter().map(|x| x[0][k]).collect()), median(t.iter().map(|x| x[1][k] / x[0][k]).collect())]);
        println!(
            "{} {}: keyed step {:.2} s, plain {:+.1}%; keyed check {:.1} ms, plain {:+.1}%",
            a[2],
            s.name,
            p[0],
            100. * p[1] - 100.,
            1e3 * c[0],
            100. * c[1] - 100.
        );
        out
    };
    let m = step(6, Some(&step(5, None, 61)), 61);
    step(65, Some(&step(11, Some(&m), 61)), 61);
    let w = step(17, Some(&step(16, Some(&m), 21)), 21);
    step(19, Some(&step(18, Some(&w), 21)), 21);
}

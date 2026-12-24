//! seal_shapes WORLD WEIGHT [u]G,A0,A1[,X] ..: shapes for these formats. WORLD is r1 to r4, Au or a flat shape.
//! seal_shapes WORLD listed: the programs, and the parameters of each level of the listed formats.
use prover::field::F;
use sc_seal::{accumulate::bracket, format::*, layout::Layout, sample::*};
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let l = World::named(&a[1]).lanes();
    let layout = |g: usize, a: [usize; 2]| Layout {
        g,
        a,
        c: l.each_ref().map(|l| l.program.tiles()),
        h: l.each_ref().map(|l| l.program.quarters()),
    };
    if a[2] == "listed" {
        for x in &l {
            let (p, z) = (&x.program, vec![F::ZERO; 64]);
            let b = bracket(
                &p.reads,
                &x.matrices,
                &z[..x.matrices.vars()],
                F::ONE,
                F::ONE,
                F::ONE,
                x.matrices.circuit().reg.as_ref().map(|q| (&z[..prover::second::vars(q)], F::ONE)),
            );
            println!("program: calls {} tiles {} auxiliary words {} quarters {} constraints {} halvings {} degree {} factors {}", p.calls.len(), p.tiles(), p.aux, p.quarters(), p.linear.len(), x.plan.halvings(), b.degree(), b.factors.len());
        }
        for f in listed() {
            let (lay, p) = (layout(f.g, f.a), levels(&f, &layout(f.g, f.a)).unwrap());
            println!(
                "format {} slots {} {} blocks {} NE {} tail {}",
                f.text(),
                f.slots(0),
                f.slots(1),
                lay.blocks(),
                lay.nh() + 4,
                p.tail
            );
            for v in &p.lv {
                println!(
                    "  level R {} columns 2^{} k {} n {} a0 {} d {} D {} queries {} pins {} grinding {} {}",
                    v.rounds,
                    v.log + 4,
                    v.dim,
                    v.len(),
                    v.a0,
                    v.d,
                    v.big_d,
                    v.queries,
                    v.pins,
                    v.grind_q,
                    v.grind_f + f.x
                );
            }
        }
        return;
    }
    for s in &a[3..] {
        let v: Vec<usize> = s.trim_start_matches('u').split(',').map(|x| x.parse().unwrap()).collect();
        let lay = layout(v[0], [v[1], v[2]]);
        println!(
            "{}",
            search(v[0], lay.a, *v.get(3).unwrap_or(&4) as u32, s.starts_with('u'), &lay, a[2].parse().unwrap()).text()
        );
    }
}

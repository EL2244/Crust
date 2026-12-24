//! Prints the sizes of the regions, of the ring proofs, and of the frames that fold their claims.
use prover::{cx::*, field::F, node::*, verify::*};
use ring_proofs::demo::*;
fn main() {
    let (d, split, base) = (Demo::new(true, false), Demo::new(true, true), baseline());
    for (name, g) in [("link", &d.link.g), ("row", &d.row.g)] {
        let (r, x) = (&g.r, g.r.x.as_ref().unwrap());
        let (blocks, words, rows, eqs, bits) = (r.nblk, r.io.len(), r.rows.len(), 64 * x.rows.len(), r.ring(0, 0).bits());
        let [f, k] = g.largest.map(|x| 128 - x.leading_zeros());
        println!("{name}: {blocks} blocks, {words} words, {rows} bit rows, {eqs} product equations, table of {bits} index bits, exponents below 2^{f} a limb over F and 2^{k} over K");
    }
    for s in d.sys.frames.specs.iter().filter(|s| s.shape.ring.is_some()) {
        let (mut c, g) = (Cx::native(), s.shape.ring.unwrap());
        let n = verify(&mut c, &s.shape, &Default::default(), &Default::default(), &[], &mut Given(F::ZERO, F::ZERO)).read;
        println!(
            "{} {}: room for {} blocks, proof {} bytes, verifier {} calls",
            1 << g.kc,
            ["links", "rows"][g.table],
            s.shape.cap(),
            8 * n,
            c.n.hash
        );
    }
    let frame = |f: &Frames, id: u64| f.setup(id).0.n.hash;
    for s in d.sys.frames.specs.iter().filter(|s| s.shape.ring.is_none()) {
        let old = base.frames.specs.iter().find(|x| x.id == s.id).map_or("-".into(), |s| frame(&base.frames, s.id).to_string());
        let bytes = 8 * (d.sys.frames.acc_words(s.id) + Frames::proof_words(&s.shape));
        println!(
            "frame {} {}: calls {old} without ring tables, {} with, {} split; object {bytes} bytes",
            s.id,
            s.name,
            frame(&d.sys.frames, s.id),
            frame(&split.sys.frames, s.id)
        );
    }
}

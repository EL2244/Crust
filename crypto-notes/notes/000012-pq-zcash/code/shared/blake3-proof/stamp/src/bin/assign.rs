//! assign DIR: writes an honest assignment for the merge circuit node2 of `export`, as node2.w0: a count, then 256 words a block.
//! Its children are two proofs for the empty circuit.
use prover::{block::*, circuit::*, prove::prove, recursion::*};

fn main() {
    let (leaf, pair) = ("11,49,1,1,8,0,512,6,12,48,18,4,12,28,19", "12,52,1,0,0,0,400,6,14,39,19,5,13,24,21");
    let node = |child, two, k, sh| Node { child, two, ib: 2, k, sh: Shape::parse(sh) };
    let list = vec![(2, node(1, false, 2, pair)), (3, node(2, true, 2, pair)), (4, node(2, true, 1, "11,52,1,0,0,1,400,6,16,26,24,4,15,20,22"))];
    let r = registry(vec![(1, Cx::new(Mode::Setup, &Shape::parse(leaf)).finish().1.unwrap())], list);
    let ci = r.c[1].as_ref().unwrap();
    let child = |s: u64| (0..).find_map(|i| {
        let w = Cx::new(Mode::Witness, &ci.sh).finish().0;
        Some(Agg { proof: prove(ci, &ci.vk, w, &[s, i, 0, 0], false)?, stmt: [0; 4], acc: vec![], id: 1, height: 0 })
    }).unwrap();
    let sh = Shape::parse(pair);
    let mut c = Cx::new(Mode::Witness, &sh);
    build(&mut c, &r, true, 2, &[&child(1), &child(2)]);
    let mut w = c.finish().0;
    assert!(w.ok);
    let mut out = vec![256 * sh.cap() as u64];
    for z in w.w.chunks_mut(sh.stride()).take(sh.cap()) {
        trace(z, &mut [0; RW], &mut [0; RW]);
        out.extend(z.iter().copied().chain([0; 256]).take(256));
    }
    std::fs::write(std::env::args().nth(1).unwrap() + "/node2.w0", base::bytes(&out)).unwrap();
}

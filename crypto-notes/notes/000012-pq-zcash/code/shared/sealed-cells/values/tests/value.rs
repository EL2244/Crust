use base::Rng;
use sc_values::value::*;
use sc_values::*;

#[test]
fn counts_sizes_and_proofs() {
    for (p, shape, calls, size) in [
        (Params::sealed(15), SHAPE_15, 158, 42_880),
        (Params::sealed(19), SHAPE_15, 166, 42_880),
        (Params::sealed(24), SHAPE_24, 176, 44_408),
        (Params::standard(15), SHAPE_UNPINNED, 157, 49_168),
    ] {
        let (ci, n) = setup(&p, shape);
        assert_eq!(n.hash, calls);
        let mut r = Rng::new(1);
        let pols = [[r.dg(), r.dg()], [r.dg(), r.dg()], [r.dg(), r.dg()]];
        for w in sample::cells(&p, &mut r, &pols, 9) {
            assert_eq!(check(&p, &w), Ok(w.fact.digest()));
            let reg = r.dg();
            let mut c = prover::circuit::Cx::new(prover::circuit::Mode::Witness, &ci.sh);
            c.id = ID;
            let root = circuit(&mut c, &p, &reg, &w);
            let proof = prover::prove::prove(&ci, &ci.vk, c.finish().0, &r.dg(), false).unwrap();
            assert_eq!(8 * proof.len(), size);
            assert!(prover::verify::verify(&ci, &public(ID, &reg, &root), &proof).0);
            assert!(!prover::verify::verify(&ci, &public(ID, &reg, &Z), &proof).0);
        }
    }
}

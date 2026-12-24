//! child_costs: what it takes to verify a mergeable proof inside the block proof's circuit, alone and with the frame.
use prover::shape::Variant;
use prover::{cx::*, field::F, node::*, shorter, verify::*};
fn main() {
    println!("calls, rows of products, linear rows, rows of sums, free words: the verifier alone; the whole circuit");
    let original = [("seeded", Variant::Seeded), ("cube-root", Variant::CubeRoot)].map(|(n, v)| (n, sixteen_at(v)));
    for (name, specs) in original.into_iter().chain(shorter::SHAPES.map(|s| (s.0, shorter::system(s.0).specs))) {
        let f = Frames { specs, consts: Constants::new(&TEST_TAG_CV) };
        let show = |c: &Cx| [c.n.hash, c.rows()[0], c.rows()[1], c.rows()[2], c.n.aux];
        let mut c = Cx::new(Mode::Setup, &f.spec(65).shape);
        let (key, x) = (c.digest(&[0; 4]), [0; 8].map(|w| c.word(w)));
        verify(&mut c, &f.spec(11).shape, &key, &x, &[], &mut Given(F::ZERO, F::ZERO));
        println!("{name}: {:?}; {:?}", show(&c), show(&f.setup(65).0));
    }
}

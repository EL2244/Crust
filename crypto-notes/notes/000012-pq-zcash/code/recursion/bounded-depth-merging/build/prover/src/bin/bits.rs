//! bits SHAPE.. : round-by-round bits, blocks and proof bytes of a parameter set
fn main() {
    for a in std::env::args().skip(1) {
        let s = prover::circuit::Shape::parse(&a);
        let mut c = prover::circuit::Cx::native();
        prover::verify::verify_in(&mut c, &prover::circuit::Circuit::empty(&s), Default::default(), &Default::default(), &[]);
        println!("{} {:.2} bits, {} blocks, {} B {:?}", a, s.bits(), s.cap(), 8 * c.n.read, c.n);
    }
}

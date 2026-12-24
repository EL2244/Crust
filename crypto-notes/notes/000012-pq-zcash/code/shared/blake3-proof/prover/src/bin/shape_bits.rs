fn main() { for a in std::env::args().skip(1) { let s = prover::circuit::Shape::parse(&a); println!("{} {:.2} bits, {} blocks", a, s.bits(), s.cap()); } }

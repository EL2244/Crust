//! zero_weight DIR: forges a block proof for an arbitrary output on the circuit files in DIR.
//! The forger proves a child of id 7 against a circuit with no constraints, so the child's claim about the matrices of
//! circuit 7 is false. It then runs the circuit seal on that child. The attempt fails unless the fold in seal gives that
//! claim the weight zero.
use prover::{field::F, fold::Folder, hash::*, matrix::*, node::*, prove::*, registry::Registry};

struct Forger<'a> {
    real: &'a System,
    empty: &'a Registry,
}
/// Answers claims on circuit 7 from the empty circuit, and folds on the real registry.
struct Lying<'a>(Folder<'a>, Folder<'a>);
impl Oracle for Lying<'_> {
    fn value(&mut self, claim: &Claim) -> F {
        let v = self.0.value(claim);
        if matches!(claim, Claim::Glue { id: 7, .. }) {
            self.1.value(claim)
        } else {
            v
        }
    }
    fn fold(&mut self, d: Dims, claims: &[Claim], mu: &[F], round: &mut dyn FnMut([F; 2]) -> F) -> F {
        self.0.fold(d, claims, mu, round)
    }
}
impl Provers for Forger<'_> {
    fn key(&self) -> Dg {
        self.real.key
    }
    fn oracle(&self) -> Box<dyn Oracle + '_> {
        Box::new(Lying(Folder::new(&self.real.registry), Folder::new(self.empty)))
    }
    fn prove(&self, id: u64, table: Table, coins: Option<Coins>, attempt: u64) -> Result<Vec<u64>, Stop> {
        self.real.prove(id, table, coins, attempt)
    }
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let frames = Frames { specs: sixteen(), consts: Constants::new(&TEST_TAG_CV) };
    let circuits = frames.specs.iter().map(|s| Circuit::load(&s.shape, &format!("{}/c.{}", a[1], s.id)).unwrap()).collect();
    let sys = System::new(frames, circuits);
    let s = sys.frames.spec(7);
    // a true accumulator: the point 0 and the registry's value there
    let d = sys.frames.dims(s.iota);
    let v = sys.oracle().value(&Claim::Point(d, vec![F::ZERO; d.point()]));
    let acc = [vec![0; 3 * d.point()], v.0.to_vec()].concat();
    let mut child = Object { id: 7, rank: s.rank, out: [1, 2, 3, 4], acc, proof: vec![] };
    let empty = Prover::new(Circuit::empty(7, &s.shape));
    child.proof = (0..8)
        .find_map(|i| {
            let mut t = Table::new(&s.shape);
            for (j, w) in sys.frames.statement(&sys.key, &child).into_iter().enumerate() {
                t.set(s.shape.one() + j as u32, w);
            }
            prove(&empty, &sys.key, t, Some(Coins::from_key(&s.shape, &[i; 8])), i).ok()
        })
        .expect("a proof for the empty circuit");
    println!("the child passes Check: {}", sys.check(&child));
    let forger = Forger { real: &sys, empty: &Registry::new(&[&empty.circuit]) };
    match sys.frames.step(&forger, 65, &[&child], &Pass, &Strings::default(), None) {
        Ok(x) => println!("a block proof over it, for the output {:?}, passes Check: {}", x.out, sys.check(&x)),
        Err(e) => println!("no block proof over it: {e:?}"),
    }
}

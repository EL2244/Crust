//! A cheating prover, for tests. It proves false statements by lying in one hint, and hides the lie in a value on a ring table,
//! where only the evaluation of that table can find it.
use prover::cx::*;
use prover::field::F;
use prover::hash::Dg;
use prover::matrix::Table;
use prover::node::*;
use prover::prove::{Coins, Stop};
use prover::verify::{verify, RingClaim};
use std::cell::RefCell;

/// Which hint the lie goes into: that on the glue, or one of the two on the region's table.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Hint {
    Glue,
    Bits,
    Lane,
}
pub struct Cheat<'a> {
    pub sys: &'a System,
    /// the false values, by the column point of their claims
    lies: RefCell<Vec<(Hint, Vec<F>, F)>>,
    /// the false values on ring tables that folds have left
    left: RefCell<Vec<F>>,
}
struct Liar<'a>(&'a Cheat<'a>, Box<dyn Oracle + 'a>);
impl Cheat<'_> {
    pub fn new(sys: &System) -> Cheat<'_> {
        Cheat { sys, lies: RefCell::default(), left: RefCell::default() }
    }
    fn lie(&self, h: Hint, cols: &[F]) -> F {
        self.lies.borrow().iter().filter(|l| l.0 == h && l.1 == cols).fold(F::ZERO, |s, l| s + l.2)
    }
    /// Finds the lie under which the verifier accepts the forced proof of a.
    pub fn cover(&self, a: &Object, h: Hint) {
        let run = || {
            let mut c = Cx::native();
            let (k, x) = (c.cd(&self.sys.key), self.sys.frames.statement(&self.sys.key, a).map(|w| c.ck(w)));
            let mut ask = Asking { oracle: &mut *self.oracle(), id: a.id, claims: vec![], rings: vec![] };
            let k = verify(&mut c, &self.sys.frames.spec(a.id).shape, &k, &x, &a.proof, &mut ask);
            (k.gap, if h == Hint::Glue { prover::verify::values(&k.cols) } else { ask.rings[0].cols.clone() })
        };
        let (g0, cols) = run();
        self.lies.borrow_mut().push((h, cols, F::ONE));
        let g1 = run().0;
        self.lies.borrow_mut().last_mut().unwrap().2 = g0 * (g0 + g1).inv();
    }
    pub fn step(&self, id: u64, kids: &[&Object], app: &dyn App) -> Result<Object, Failure> {
        self.sys.frames.step(self, id, kids, app, &Strings::new(&[1; 4], None, [2; 4]), None)
    }
}
impl Oracle for Liar<'_> {
    fn value(&mut self, claim: &Claim) -> F {
        self.1.value(claim) + if let Claim::Glue { cols, .. } = claim { self.0.lie(Hint::Glue, cols) } else { F::ZERO }
    }
    fn fold(&mut self, d: Dims, claims: &[Claim], mu: &[F], round: &mut dyn FnMut([F; 2]) -> F) -> F {
        self.1.fold(d, claims, mu, round)
    }
    fn ring(&mut self, c: &RingClaim) -> F {
        let point = !c.coef[0].is_zero() && !c.coef[3].is_zero();
        match self.0.left.borrow().get(c.table) {
            Some(v) if point => *v, // the step's own check
            _ => self.1.ring(c) + self.0.lie(if c.coef[3].is_zero() { Hint::Bits } else { Hint::Lane }, &c.cols),
        }
    }
    fn fold_with(
        &mut self,
        d: Dims,
        claims: (&[Claim], &[F], usize),
        rings: &[(RingClaim, F)],
        tables: usize,
        round: &mut dyn FnMut([F; 2], [F; 2]) -> F,
    ) -> Vec<F> {
        self.1.fold_with(d, claims, rings, tables, round)
    }
    /// Leaves the value on the master table true, and solves the last equation for the value on a ring table.
    fn settle(&mut self, s: &[F], last: F, v: &mut [F]) {
        let gap = s.iter().zip(&*v).fold(last, |t, (s, v)| t + *s * *v);
        let i = 1 + s[1].is_zero() as usize;
        v[i] += gap * s[i].inv();
        *self.0.left.borrow_mut() = v[1..].to_vec();
    }
}
impl Provers for Cheat<'_> {
    fn key(&self) -> Dg {
        self.sys.key
    }
    fn oracle(&self) -> Box<dyn Oracle + '_> {
        Box::new(Liar(self, self.sys.oracle()))
    }
    fn prove(&self, id: u64, table: Table, coins: Option<Coins>, attempt: u64) -> Result<Vec<u64>, Stop> {
        self.sys.prove(id, table, coins, attempt)
    }
}
/// Makes the system's provers prove whatever they are given.
pub fn force(sys: &mut System, on: bool) {
    sys.narrow.iter_mut().for_each(|p| p.force = on);
}

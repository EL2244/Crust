//! Running the circuit: natively, as setup and as a proof.
use crate::relation::*;
use base::*;
use prover::{circuit::*, prove::*};

pub fn native(w: &Wit) -> (bool, Vec<u64>, Parts, Count) {
    let mut c = Cx::native();
    let (x, p) = segment(&mut c, w);
    (c.ok, x, p, c.n)
}
pub fn setup(sh: &Shape, w: &Wit) -> Circuit {
    let mut c = Cx::new(Mode::Setup, sh);
    segment(&mut c, w);
    c.finish().1.unwrap()
}
pub fn witness(ci: &Circuit, w: &Wit) -> Witness {
    let mut c = Cx::new(Mode::Witness, &ci.sh);
    segment(&mut c, w);
    c.finish().0
}
/// The public words and the proof.
pub fn proof(ci: &Circuit, w: &Wit, seed: u64) -> Option<([u64; 8], Vec<u64>)> {
    (0..8).find_map(|i| {
        let t = witness(ci, w);
        let x = t.x;
        prove(ci, &ci.vk, t, &[seed, i, 0, 0], false).map(|p| (x, p))
    })
}
/// The statement that a validator computes from x.
pub fn statement(x: &[u64]) -> Dg {
    chain(crate::dom::STMT, x)
}
/// The smallest hiding shape of one family that holds the circuit, with round error at most 2^-128.
pub fn fit(w: &Wit) -> String {
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| ()));
    let mut nf = (native(w).3.hash + 65).div_ceil(16) * 4;
    let s = loop {
        let nb = if nf <= 256 { 10 } else { 11 };
        let f = |rows, t0, t1| format!("{nb},{rows},1,1,8,0,{nf},6,12,{t0},18,4,12,{t1},18");
        let t0 = (20..64).find(|&t| Shape::parse(&f(49, t, 60)).bits() >= 128.).unwrap();
        let t1 = (15..60).find(|&t| Shape::parse(&f(49, t0, t)).bits() >= 128.).unwrap();
        if let Some(s) = [49, 50].map(|r| f(r, t0, t1)).into_iter().find(|s| {
            std::panic::catch_unwind(|| {
                setup(&Shape::parse(s), w);
            })
            .is_ok()
        }) {
            break s;
        }
        nf += 4;
    };
    std::panic::set_hook(hook);
    s
}

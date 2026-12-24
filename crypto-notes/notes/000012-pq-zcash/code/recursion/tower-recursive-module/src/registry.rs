//! The circuits' ids, ranks, shapes and children, as in lean/Module.lean.
use prover::node::{Constants, Frames, Spec};
use prover::shape::Shape;
use trees::net::{tag, Net};

pub const NULL: u64 = 1;
pub const SGX: u64 = 2;
pub const SGT: u64 = 3;
pub const SIG: u64 = 4;
pub const PAY: u64 = 5;
pub const MG: u64 = 6;
pub const MV: u64 = 7;
pub const SEAL: u64 = 17;

/// Steps of `mv`.
pub const MV_STEPS: usize = 912;
/// The two verifiers of `mg` are stored once, from this block on.
const FIRST_COPIED: usize = 320;

fn line(id: u64, name: &'static str, rank: u64, slots: Vec<Vec<u64>>) -> Spec {
    let seal = id == SEAL;
    let shape = if seal { Shape::seal() } else { Shape::pool() };
    Spec { id, name, shape, rank, iota: 3, slots, trap: !seal, passes: seal, copies: (id == MG).then_some((FIRST_COPIED, 2)) }
}

/// The eight circuits, in the order of the registry key.
pub fn eight() -> Vec<Spec> {
    let (counts, stamps) = (vec![NULL, SGX], vec![PAY, MG, MV, SIG, SGT]);
    vec![
        line(NULL, "null", 0, vec![]),
        line(SGX, "sgx", 0, vec![counts.clone()]),
        line(SGT, "sgt", 1, vec![counts]),
        line(SIG, "sig", 1, vec![]),
        line(PAY, "pay", 1, vec![]),
        line(MG, "mg", 2, vec![stamps.clone(); 2]),
        line(MV, "mv", 2, vec![stamps]),
        line(SEAL, "seal", 3, vec![vec![MG, MV]]),
    ]
}

/// The variant without null, sgx and sgt, whose ranks start one lower.
pub fn five() -> Vec<Spec> {
    let stamps = vec![PAY, MG, MV, SIG];
    vec![
        line(SIG, "sig", 0, vec![]),
        line(PAY, "pay", 0, vec![]),
        line(MG, "mg", 1, vec![stamps.clone(); 2]),
        line(MV, "mv", 1, vec![stamps]),
        line(SEAL, "seal", 2, vec![vec![MG, MV]]),
    ]
}

/// The frames of the registry named five or eight.
pub fn frames(net: &Net, name: &str) -> Frames {
    let specs = match name {
        "five" => five(),
        "eight" => eight(),
        _ => panic!("five or eight"),
    };
    Frames { specs, consts: Constants::new(&net.cv(tag::TRAP)) }
}

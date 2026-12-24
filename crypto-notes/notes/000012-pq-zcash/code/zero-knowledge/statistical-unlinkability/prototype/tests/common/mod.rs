#![allow(dead_code)]
use reproof::{hash::*, reprove::*};
pub const TWO_SLOT: &[&str] = &["1:2:1:0:4:11,54,2,1,9,0,64,6,11,8,2,4,8,6,2,3,5,6,0"]; // small, not sound
pub const ONE_SLOT: &[&str] = &["1:1:1:0:20:11,51,1,1,9,0,512,6,12,48,18,4,12,28,19"]; // P1
pub const TYPES: &[&str] = &[
    "1:2:2:1:0:11,54,2,0,0,0,64,6,11,8,2,4,8,6,2,3,5,6,0",
    "2:1:2:1:4:10,54,2,1,9,0,32,6,10,8,2,4,7,6,2,3,5,6,0",
    "3:1:1:0:0:10,54,2,1,9,0,32,6,10,8,2,4,7,6,2,3,5,6,0",
];
pub const TAU: [u64; 12] = [3; 12];
pub fn planted() -> Par {
    Par { d0: g(&TAU), ..Par::real() }
}
pub fn sys(a: &[&str], p: Par) -> Sys {
    setup(parse(a), p)
}
pub fn app(s: u64) -> App {
    App { sk: [s; 12], ..Default::default() }
}
pub fn leaf(a: &App) -> Dg {
    h(T_BASE, &a.sk[..4].try_into().unwrap(), &a.sk[4..].try_into().unwrap())
}
pub type Path = Vec<(usize, [Dg; 2])>;
/// A root with a at position 0 and b at position 2 of the bottom node.
pub fn tree(s: &Sys, id: usize, a: Dg, b: Dg) -> (Dg, Path, Path) {
    let m = [5; 4];
    let mut r = h3(t_path(0), &a, &m, &b);
    let (mut p, mut q) = (vec![(0, [m, b])], vec![(2, [a, m])]);
    for i in 1..s.ty[id].as_ref().unwrap().depth {
        let e = [i as u64; 4];
        r = h3(t_path(i), &m, &r, &e);
        p.push((1, [m, e]));
        q.push((1, [m, e]));
    }
    (r, p, q)
}

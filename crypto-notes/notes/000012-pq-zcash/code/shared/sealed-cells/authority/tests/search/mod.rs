//! The search for unconstrained words. Static: no key, counter, flag, selector or adder output is free.
//! Dynamic: change each free word of an honest witness, recompute all the others, and sort the results.
use prover::circuit::*;
use rayon::prelude::*;
use wirecheck::{analyse, Def, Lc, Row};

fn rows(c: &Circuit, s: usize) -> Vec<Lc> {
    let row = |m: &Csr, n, k: u32| m.row(n).iter().map(|e| (e.0 + 256 * k * (e.0 as usize >> 8 >= c.tb) as u32, e.1 .0)).collect();
    let copies = (0..c.rep[s].ptr.len()).flat_map(|n| (0..1 << c.kb).map(move |k| row(&c.rep[s], n, k)));
    copies.chain((0..c.top[s].ptr.len()).map(|n| row(&c.top[s], n, 0))).collect()
}
/// The free words whose change is accepted, as (bits, other words): with the same public words, and with others.
/// Without dynamic, only the static part runs.
pub fn search(sh: &Shape, dynamic: bool, write: &dyn Fn(&mut Cx)) -> [(usize, usize); 2] {
    ORDER.set(Some(vec![]));
    let mut c = Cx::new(Mode::Setup, sh);
    write(&mut c);
    let (ci, ord) = (c.finish().1.unwrap(), ORDER.take().unwrap());
    let m: Vec<Vec<Lc>> = (0..NS).map(|s| rows(&ci, s)).collect();
    let mut v: Vec<Row> = (0..m[0].len()).map(|i| Row { p: vec![(m[0][i].clone(), m[1][i].clone())], c: m[2][i].clone() }).collect();
    v.extend(m[3].iter().map(|l| Row { p: vec![], c: l.clone() }));
    let dot = |i: usize| (0..8).map(|k| (m[S_DA + k][i].clone(), m[S_DB + k][i].clone())).collect();
    v.extend((0..m[S_DC].len()).map(|i| Row { p: dot(i), c: m[S_DC][i].clone() }));
    let g = analyse(v, &ord, sh.one(), sh.zb() as u32, sh.cap() as u32, 256);
    let free: Vec<u32> = ord.iter().copied().filter(|c| g.def[*c as usize] == Def::Free).collect();
    assert!(g.err.is_empty() && free.iter().all(|c| !matches!(c & 255, 166..168 | 176..180)), "{:?}", g.err);
    let mut n = [(0, 0); 2];
    if !dynamic {
        return n;
    }
    let mut c = Cx::new(Mode::Witness, sh);
    write(&mut c);
    let t = c.finish().0;
    let at = |c: u32| t.w[(c >> 8) as usize * sh.stride() + (c & 255) as usize];
    let (honest, r) = g.run(at);
    assert!(t.ok && r.iter().all(|x| *x == 0) && ord.iter().all(|c| honest[*c as usize] == at(*c)));
    let public = g.one as usize..g.one as usize + 8;
    let accepted = |f: &u32| [1, 1 << 63][..2 - g.boo[*f as usize] as usize].iter().filter_map(|x| {
        let (u, r) = g.run(|c| at(c) ^ if c == *f { *x } else { 0 });
        r.iter().all(|y| *y == 0).then(|| (u[public.clone()] != honest[public.clone()]) as usize)
    }).max();
    for (f, k) in free.par_iter().filter_map(|f| Some((*f, accepted(f)?))).collect::<Vec<_>>() {
        *if g.boo[f as usize] { &mut n[k].0 } else { &mut n[k].1 } += 1;
    }
    n
}
/// An application on constant roots, with its output public.
pub fn application(shape: &str, roots: &[base::Dg], f: &dyn Fn(&mut Cx, &[Dv]) -> Dv) -> [(usize, usize); 2] {
    search(&Shape::parse(shape), true, &|c| {
        let r: Vec<Dv> = roots.iter().map(|x| c.cd(x)).collect();
        let o = f(c, &r);
        (0..4).for_each(|i| c.public(1 + i, &o[i]));
    })
}

//! export DIR [mutants]: writes the circuits that the Lean checkers of the cell design read (format: prover/export.rs).
//! With a second argument (e.g. "mutants") it also writes, as NAME.CHECK, copies of circuits with one named check deleted, for the checks with the prefixes listed for each; copies equal to the circuit are skipped, the large cell gets none, and only the two small merges and a small update circuit are written, not the other merges or the full-size updates.
use base::*;
use cell::{kit::{SHAPE_LARGE, SHAPE_SMALL}, objects::*, relation::*, signature::Sigs};
use exclusion::gadget::UClass;
use prover::{circuit::*, export::*};
use stamp::{recursion::*, *};

const CELL: [&str; 2] = [SHAPE_SMALL, SHAPE_LARGE];
/// digits that name a shard
const SHARD: usize = 5;

fn setup_with(sh: &Shape, id: u64, f: impl FnOnce(&mut Cx)) -> (Circuit, Trace) {
    record(|| { let mut c = Cx::new(Mode::Setup, sh); c.id = id; f(&mut c); c.mark(); c.finish().1.unwrap() })
}

/// Writes a circuit and, if asked, its mutants for the checks whose names start as listed.
fn emit(dir: &str, name: &str, view: View, params: &[u64], prefixes: &[&str], build: impl Fn() -> (Circuit, Trace)) {
    let (c, t) = build();
    write(&format!("{dir}/{name}"), &c, &t, view, params);
    for check in seen().into_iter().filter(|n| prefixes.iter().any(|p| n.starts_with(p))) {
        let (m, t) = without(&[check], &build);
        if (&m.rep, &m.top) != (&c.rep, &c.top) { write(&format!("{dir}/{name}.{check}"), &m, &t, view, params); }
    }
}

/// Id, children, band, kind of block, clearing, both formats, the ids of children with their bands, and the children's shape.
fn merge_params(r: &Registry, id: usize) -> Vec<u64> {
    let nd = &r.node[id].as_ref().unwrap().0;
    let format = |i: usize| r.node[i].as_ref().map_or([0; 4], |x| [x.1.ng, x.1.ib, x.1.nb, 0]);
    let band = |i: usize| r.node[i].as_ref().map_or((0, 0), |x| x.0.lv);
    let s = &r.c[nd.ch[0]].as_ref().unwrap().sh;
    let mut p = vec![id, nd.k, nd.lv.0 as usize, nd.lv.1 as usize, nd.sh.wide() as usize, nd.x.is_some() as usize, SHARD];
    p.extend(format(id).into_iter().chain(format(nd.ch[0])).chain([nd.ch.len()]));
    p.extend(nd.ch.iter().flat_map(|&i| [i, band(i).0 as usize, band(i).1 as usize]));
    p.extend([s.nb, s.rows, s.lanes, s.zk as usize, s.ns, s.bin, s.nfin, s.dom as usize]);
    p.extend(s.pin.map_or([0; 3], |x| [x.rho, x.a, x.mm]).into_iter().chain([0; 4]));
    p.extend(s.lv.iter().flat_map(|l| [l.k, l.d, l.t, l.g as usize]));
    p.into_iter().map(|x| x as u64).collect()
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let (dir, mutants) = (&a[1], a.len() > 2);
    let when = |p: &'static [&'static str]| if mutants { p } else { &[] };
    write_block(&format!("{dir}/block"));
    let sg = Sigs::new("ap");
    // one signature check on fresh words for the key and the message; the counts are hash calls and adders
    let sh = Shape::parse(CELL[0]);
    let row = |c: &mut Cx| { let (ak, m) = (c.digest(&Z), c.digest(&Z)); sg.verify_in(c, &Default::default(), &ak, &m); };
    let mut n = Cx::native();
    row(&mut n);
    emit(dir, "signature", View::Whole, &[n.n.hash as u64, n.n.alu as u64], when(&[""]), || setup_with(&sh, 1, row));
    for large in [false, true] {
        let (p, sh) = (Params::new(1, large), Shape::parse(CELL[large as usize]));
        let params = [&[KIND | p.alg << 8, p.alg, p.depth() as u64, 1][..], tmat()].concat();
        let all: &[&str] = if large { &[] } else { when(&[""]) };
        emit(dir, &format!("cell{}", p.depth()), View::Whole, &params, all, || setup_with(&sh, 1, |c| { cell(c, &p, &sg, &Wit::default()); }));
    }
    let t = Tower::new_x(vec![vec![setup(&Params::new(1, false), &sg, &sh).0]], Profile::Throughput, Some(SHARD));
    let node = |r: &Registry, id: usize| {
        let nd = &r.node[id].as_ref().unwrap().0;
        let first = *nd.ch.first().unwrap_or(&0);
        let child = Agg { id: first, acc: vec![0; r.node[first].as_ref().map_or(0, |x| 3 * x.1.len())], ..Default::default() };
        let n = if nd.u.is_some() { 0 } else { nd.k };
        setup_with(&nd.sh, 0, |c| { build(c, r, false, id, &vec![&child; n], &Hints::default()); })
    };
    let tb = t.r.c[t.ids.wl[0]].as_ref().unwrap().tb as u64;
    emit(dir, "clearing", View::FirstCopy, &[SHARD as u64, tb], when(&["x.", "q."]), || node(&t.r, t.ids.wl[0]));
    for id in (1..IDS).filter(|&i| t.r.node[i].as_ref().is_some_and(|n| n.0.u.is_none())) {
        let small = id == t.ids.pl[0] || id == t.ids.pm;
        if small || !mutants { emit(dir, &format!("merge{id}"), View::ByCopy, &merge_params(&t.r, id), when(&["agg.", "x.", "q."]), || node(&t.r, id)); }
    }
    let update = |r: &Registry, id: usize, name: &str, checks: &[&str]| {
        let ((nd, dm), ci) = (r.node[id].clone().unwrap(), r.c[id].as_ref().unwrap());
        let u = nd.u.unwrap();
        let acc = build(&mut Cx::native(), r, false, id, &[], &Hints::default()).acc;
        let head = [u.c, u.d, u.n / 2, u.k, u.r, u.items(), id, 3 * dm.len() - 3, ci.tb, copy_len(ci)];
        let params: Vec<u64> = head.iter().map(|x| *x as u64).chain(acc[acc.len() - 3..].iter().copied()).collect();
        emit(dir, &format!("{name}{}-{}", u.n, u.d), View::ByCopy, &params, checks, || node(r, id));
    };
    if !mutants { return t.ids.u.iter().for_each(|&id| update(&t.r, id, "update", &[])); }
    // the same code in a small circuit: three items of 64 keys
    let class = UClass { c: SHARD, n: 64, d: 9, k: 32, r: 3 };
    let small = Node { k: 1, ch: vec![], ib: 2, x: None, u: Some(class), ..t.r.node[t.ids.u[0]].clone().unwrap().0 };
    update(&registry(vec![], vec![(2, small)]), 2, "update-small", &[""]);
}

//! export DIR [mutants]: writes merge circuits for the Lean checker RowChecker (format: prover/src/export.rs).
//! node*: the merges of prover/src/recursion.rs; stamp*: those of this crate, at full size.
//! With "mutants" it also writes one stamp merge once for each named check, with that check deleted, as NAME.CHECK.
use prover::{circuit::*, export::{Trace, *}, recursion as plain};
use stamp::{recursion::*, *};

fn shape_words(s: &Shape) -> Vec<u64> {
    let head = [s.nb, s.rows, s.lanes, s.zk as usize, s.ns, s.bin, s.nfin, s.dom as usize];
    head.into_iter().chain(s.lv.iter().flat_map(|l| [l.k, l.d, l.t, l.g as usize])).map(|x| x as u64).collect()
}
fn setup(sh: &Shape, f: impl FnOnce(&mut Cx)) -> (Circuit, Trace) {
    record(|| { let mut c = Cx::new(Mode::Setup, sh); f(&mut c); c.finish().1.unwrap() })
}

/// The pair tree of short-proofs/blake3-leaf-proof/counts.sh: two leaves, two merges, and a last wrap.
fn nodes(dir: &str) {
    let (leaf, pair) = ("11,49,1,1,8,0,512,6,12,48,18,4,12,28,19", "12,52,1,0,0,0,400,6,14,39,19,5,13,24,21");
    let node = |child, two, k, sh| plain::Node { child, two, ib: 2, k, sh: Shape::parse(sh) };
    let list = vec![(2, node(1, false, 2, pair)), (3, node(2, true, 2, pair)), (4, node(2, true, 1, "11,52,1,0,0,1,400,6,16,26,24,4,15,20,22"))];
    let r = plain::registry(vec![(1, setup(&Shape::parse(leaf), |_| ()).0)], list.clone());
    for (id, nd) in list {
        let words = |d: Option<plain::Dims>| d.map_or([0; 3], |d| [d.ng as u64, d.ib as u64, d.nb as u64]);
        let (dm, cd) = (r.node[id].as_ref().map(|x| x.1), r.node[nd.child].as_ref().map(|x| x.1));
        let child = plain::Agg { proof: vec![], stmt: [0; 4], acc: vec![0; 3 * cd.map_or(0, |d| d.len())], id: nd.child, height: 0 };
        let (c, t) = setup(&nd.sh, |c| { plain::build(c, &r, false, id, &vec![&child; nd.k]); });
        let ch = r.c[nd.child].as_ref().unwrap();
        let head = [id as u64, nd.k as u64, nd.child as u64, nd.two as u64];
        write(&format!("{dir}/node{id}"), &c, &t, View::Whole, &[&head[..], &words(dm), &words(cd), &ch.vk, &ch.vk, &shape_words(&ch.sh)].concat());
    }
}

fn stamps(dir: &str, mutants: bool) {
    let leaf = |s, k| demo_circuit(s, k).0;
    let t = Tower::new(vec![vec![leaf(LEAF_799, 0), leaf(LEAF_799, 1)], vec![leaf(LEAF_1471, 2)]], Profile::Throughput);
    let r = &t.r;
    for id in (1..IDS).filter(|&i| r.node[i].is_some()) {
        let (nd, dm) = r.node[id].clone().unwrap();
        let words = |d: Option<Dims>| d.map_or([0; 3], |d| [d.ng as u64, d.ib as u64, d.nb as u64]);
        let cd = r.node[nd.ch[0]].as_ref().map(|x| x.1);
        let band = |i: usize| r.node[i].as_ref().map_or((0, 0), |x| x.0.lv);
        let children: Vec<u64> = nd.ch.iter().flat_map(|&i| [i as u64, band(i).0, band(i).1]).collect();
        let head = [id as u64, nd.k as u64, nd.lv.0, nd.lv.1];
        let params = [&head[..], &words(Some(dm)), &words(cd), &base::kdom("agg"), &base::kdom("sn"), &[nd.ch.len() as u64], &children,
            &shape_words(&r.c[nd.ch[0]].as_ref().unwrap().sh)].concat();
        let child = Agg { acc: vec![0; 3 * cd.map_or(0, |d| d.len())], id: nd.ch[0], ..Default::default() };
        let make = || setup(&nd.sh, |c| { build(c, r, false, id, &vec![&child; nd.k], &Hints::default()); });
        let (c, tr) = make();
        write(&format!("{dir}/stamp{id}"), &c, &tr, View::Whole, &params);
        if !(mutants && id == t.ids.pm) { continue; }
        for check in base::seen() {
            let (m, tr) = base::without(&[check], make);
            if (&m.rep, &m.top) != (&c.rep, &c.top) { write(&format!("{dir}/stamp{id}.{check}"), &m, &tr, View::Whole, &params); }
        }
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    write_block(&format!("{}/block-base", a[1]));
    nodes(&a[1]);
    stamps(&a[1], a.len() > 2);
}

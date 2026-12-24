//! export DIR DESIGN [mutants]: writes the circuits of a design for the Lean checkers (format: prover's export.rs).
//! DESIGN is sealed15, sealed24, standard15, standard24 or flat. With "mutants", each named check is also deleted in
//! the smallest circuit that has it, which is written as NAME.CHECK.
use authority::Wallet;
use base::{seen, without, Z};
use prover::{circuit::*, export::*};
use std::sync::Arc;
use step::{Entry, Registry, System};
use tower::{Kind::*, Layout};
use values::{signature::Scheme, value, Suite, ALG_AP};

fn setup(sh: &Shape, f: impl FnOnce(&mut Cx)) -> (Circuit, Trace) {
    record(|| { let mut c = Cx::new(Mode::Setup, sh); f(&mut c); c.mark(); c.finish().1.unwrap() })
}

/// The application's number in the Lean program, and two sizes.
fn application(l: &Layout, e: &Entry, flat: [u64; 2]) -> [u64; 3] {
    match (l.kind(e.id), e.name) {
        (Some(Wp), _) => [5, 0, 0],
        (Some(Wx | Ws | Dr), _) => [6, 0, 0],
        (Some(Wm), _) => [7, 0, 0],
        (Some(k @ (Wc | Wa | Da)), _) => [8, k.canon().0 as u64, k.canon().1 as u64],
        (Some(_), _) => [9, 0, 0],
        (None, "A") => [10, flat[0], flat[1]],
        (None, name) => [["P", "Au0", "Au", "Arr", "J"].iter().position(|n| *n == name).unwrap() as u64, 0, 0],
    }
}

/// The shape, its pin and its region (zeros if there is none), then the levels.
fn shape_words(e: &Entry) -> Vec<u64> {
    let s = &e.shape;
    let pin = s.pin.map_or([0; 3], |p| [p.rho, p.a, p.mm]);
    let region = e.region.as_ref().map_or([0; 4], |q| [q.base, q.nblk, q.s, q.x.as_ref().map_or(0, |x| x.e())]);
    let head = [s.nb, s.rows, s.lanes, s.zk as usize, s.ns, s.bin, s.nfin, s.dom as usize].into_iter().chain(pin).chain(region);
    head.chain(s.lv.iter().flat_map(|l| [l.k, l.d, l.t, l.g as usize])).map(|x| x as u64).collect()
}

/// A design: its table, suite, depth of the note tree, algorithm number, the form of A, and the columns of its region's words.
struct Design { layout: Layout, r: Registry, suite: Suite, depth: usize, alg: u64, flat: [u64; 2], wired: Vec<u64> }

impl Design {
    fn params(&self, e: &Entry) -> Vec<u64> {
        let r = &self.r;
        let format = |id: usize| r.format[id].map_or([0; 4], |d| [d.ng, d.ib, d.nb, d.n2].map(|x| x as u64));
        let region = e.region.as_ref().map(|q| (q.base + q.nblk) as u64);
        let (zb, start) = region.map_or((e.shape.zb() as u64, e.shape.zb() as u64 + 1), |end| (end, end));
        // a step without children publishes the point 0 and the value of the tables there
        let fixed = if e.slots.is_empty() { r.initial(e.id) } else { vec![] };
        let mut p = application(&self.layout, e, self.flat).to_vec();
        p.extend([e.id as u64, e.band.0, e.band.1, e.copies as u64, e.trapdoor as u64, e.padded as u64, e.shape.wide() as u64]);
        p.extend([self.alg, self.depth as u64, zb, start]);
        p.extend(self.suite.alpha());
        p.push(fixed.len() as u64);
        p.extend(fixed);
        p.extend(format(e.id));
        p.push(e.slots.len() as u64);
        for s in &e.slots {
            p.extend([s.least, s.exact.map_or(0, |x| x + 1), s.bind as u64]);
            p.extend(format(s.ids[0]));
            let shape = shape_words(r.entry(s.ids[0]));
            p.extend([shape.len() as u64, s.ids.len() as u64]);
            p.extend(shape);
            p.extend(s.ids.iter().map(|i| *i as u64));
        }
        p.extend(&self.wired);
        p
    }
}

/// The columns of the words that each ML-DSA check shows to the glue: the key, the message and the context.
fn region_words(s: &mldsa::MlDsa) -> Vec<u64> {
    let g = s.ring.single();
    let one: Vec<u32> = g.hashed().into_iter().chain(g.msg..g.msg + 4).chain([g.usew()]).collect();
    let head = [&[one.len() as u64 - 5, mldsa::CX][..], &base::words(mldsa::TEXT), &[s.region.pos[0] as u64]].concat();
    head.into_iter().chain((0..s.r).flat_map(|j| one.iter().map(move |i| s.region.pos[*i as usize + j * g.span] as u64))).collect()
}

fn designs(name: &str) -> Vec<(String, Design)> {
    let d = if name.ends_with("24") { 24 } else { 15 };
    if name.starts_with("sealed") {
        let layout = Layout::sealed();
        let r = layout.registry(Wallet::new(d, Scheme::Ap).entries(), System::StandIn);
        return vec![("".into(), Design { layout, r, suite: Suite::Sealed, depth: d + 33, alg: ALG_AP, flat: [0; 2], wired: vec![] })];
    }
    if name.starts_with("standard") {
        let layout = Layout::standard(tower::UNPINNED);
        let shape_p = if d == 15 { value::SHAPE_UNPINNED } else { value::SHAPE_24 };
        let w = Wallet { value: value::Params::standard(d), shape_p: shape_p.into(), ..Wallet::new(d, Scheme::Ap) };
        let (a, s) = mldsa::entry(flat::ID, mldsa::Ring::Product, 3, mldsa::SHAPES[2]);
        let r = layout.registry(vec![w.entry_p(), a], System::StandIn);
        return vec![("".into(), Design { layout, r, suite: Suite::Standard, depth: d + 33, alg: mldsa::ALG, flat: [3, 0], wired: region_words(&s) })];
    }
    [4, 8, 16].into_iter().map(|n| {
        let e = flat::entry(flat::ID, flat::shape(&format!("A{n}f")), flat::Form::flat(n), Arc::new(flat::ap::Ap));
        let r = Registry::new(authority::registry_params(System::StandIn), vec![e]);
        let layout = Layout::standard(tower::UNPINNED);
        (n.to_string(), Design { layout, r, suite: Suite::Sealed, depth: 0, alg: ALG_AP, flat: [n as u64, 1], wired: vec![] })
    }).collect()
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let dir = &a[1];
    let row = |c: &mut Cx| { let (kd, m) = (c.digest(&Z), c.digest(&Z)); Scheme::Ap.check_in(c, &kd, &m, &[]); };
    let mut n = Cx::native();
    row(&mut n);
    let (c, t) = setup(&Shape::parse(authority::SHAPE_AU), row);
    write(&format!("{dir}/signature"), &c, &t, View::Whole, &[n.n.hash as u64, n.n.alu as u64]);
    let mut deleted = vec![];
    for (suffix, d) in designs(&a[2]) {
        let mut table: Vec<&Entry> = d.r.e.iter().flatten().collect();
        table.sort_by_key(|e| d.r.n[e.id].0.hash);
        for e in table {
            let build = || setup(&e.shape, |c| { d.r.write(c, e.id); });
            let ((c, t), params) = (build(), d.params(e));
            write(&format!("{dir}/{}{suffix}", e.name), &c, &t, View::ByCopy, &params);
            for check in seen().into_iter().filter(|_| a.len() > 3) {
                if deleted.contains(&check) || check == "step.bind.region" { continue; } // set-up itself refuses the latter
                let (m, t) = without(&[check], build);
                if (&m.rep, &m.top) == (&c.rep, &c.top) { continue; }
                write(&format!("{dir}/{}{suffix}.{check}", e.name), &m, &t, View::ByCopy, &params);
                deleted.push(check);
            }
        }
    }
}

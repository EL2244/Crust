//! The registry: ten of the recursive design's relations unchanged, its three wrappers, the ring proofs, and the new steps.
use crate::alg::*;
use crate::relations::*;
use crate::witness;
use circuits::{advice, compile::*, fill::Plan, host::Relations, program::*};
use ledger::net::Net;
use ledger::{bytes, W, Z};
use prover::cx::{dv, Cx, Part as Room};
use prover::hash::bytes_of;
use prover::matrix::Circuit;
use prover::node::{self, sixteen, trace_words, App, Constants, Frames, Spec};
use prover::shape::Shape;
use ring_proofs::leaves::{self, Data};
use ring_proofs::regions::{LinkRegion, RowRegion};
use ring_proofs::{shapes, twice};
use shifted_keys::signer::{Params, Scheme};
use shifted_keys::words::{Chain, Word};
use std::sync::Arc;

pub const MV: u64 = 7;
pub const SEAL: u64 = 65;
pub const LINK_STEP: u64 = 12;
pub const LINK: u64 = 14;
/// Rows, the proof of so many rows, and the step that takes it. The last step takes four such proofs, in the shape of `dn`.
pub const ROWS: [(usize, u64, u64); 3] = [(2, 15, 13), (4, 21, 22), (32, 24, 23)];
pub const BATCH: usize = 4;
const IMP: u64 = 19;

pub fn b32(w: &W) -> Word {
    bytes(&[*w]).try_into().unwrap()
}
/// The signer's parameters on this ledger, and the regions for links and rows.
pub struct Ring {
    pub p: Params,
    pub link: LinkRegion,
    pub row: RowRegion,
}
impl Ring {
    pub fn new(net: &Net) -> Ring {
        let p = Params::new(Scheme::Twice, Chain { net: net.net, id: b32(&net.chid) });
        Ring { link: LinkRegion::new(&p), row: RowRegion::new(&p), p }
    }
    /// The code of a ring proof's circuit.
    pub fn code(&self, id: u64) -> impl Fn(&mut Cx, &Data) -> prover::cx::Dv + '_ {
        move |c, d| if id == LINK { twice::link(c, &self.p, &self.link, d) } else { twice::row_facts(c, &self.p, &self.row, d) }
    }
}

/// The design is `Setting::DESIGN`. The others serve tests.
#[derive(Clone, Copy)]
pub struct Setting {
    pub wide: bool,
    pub split: bool,
    pub typed: bool,
    /// checks left out of the new steps
    pub off: &'static [&'static str],
}
impl Setting {
    pub const DESIGN: Setting = Setting { wide: true, split: true, typed: true, off: &[] };
    pub fn frames(&self, net: &Net, ring: &Ring) -> Frames {
        let mut v: Vec<Spec> =
            sixteen().into_iter().filter(|s| ![8, 9, 11].contains(&s.id) && (self.wide || !(16..19).contains(&s.id))).collect();
        let pool = vec![5, 6, MV, LINK_STEP, 10, IMP, ROWS[0].2, ROWS[1].2];
        for s in &mut v {
            match s.id {
                6 | MV | 16 => s.slots.iter_mut().for_each(|l| *l = pool.clone()),
                IMP => s.slots = vec![[18, ROWS[2].2][!self.wide as usize..].to_vec()],
                SEAL => s.slots = vec![vec![MV]],
                _ => (),
            }
        }
        let line = |id, name, shape, slots: Vec<Vec<u64>>| {
            let step = !slots.is_empty();
            Spec { id, name, shape, rank: 2 * step as u64, iota: 5, slots, trap: step, passes: false, copies: None }
        };
        v.push(line(LINK, "link", shapes::link(&ring.link.g.r, 2), vec![]));
        v.push(line(LINK_STEP, "lk", Shape::pool(), vec![pool.clone(), vec![LINK]]));
        for (i, (rows, leaf, step)) in ROWS.into_iter().enumerate() {
            v.push(line(leaf, ["row2", "row4", "row32"][i], shapes::rows(&ring.row.g.r, rows), vec![]));
            v.push(match i {
                2 => Spec { trap: false, copies: Some((512, BATCH)), ..line(step, "rq", Shape::mid(), vec![vec![leaf]; BATCH]) },
                _ => line(step, ["rj2", "rj4"][i], Shape::pool(), vec![pool.clone(), vec![leaf]]),
            });
        }
        Frames { specs: v, consts: Constants { split: self.split, ..Constants::new(&net.cv(ledger::net::tag::TRAP)) } }
    }
}
/// A witness of the right size, for the new steps.
fn blank(id: u64) -> Option<Step> {
    let facts = |n: usize| Facts { public: Z, open: vec![(Z, Z); n / 2] };
    let rows = |n: usize| match n {
        32 => Step::Batch(Batch { proofs: vec![facts(n); BATCH], chain: false, keep: vec![false; BATCH * n / 2] }),
        _ => Step::Rows(Kid::default(), facts(n)),
    };
    match id {
        LINK_STEP => Some(Step::Link(witness::idle(&[(Z, Z); 2], Kid::default(), Pick::default()))),
        _ => ROWS.iter().find(|r| r.2 == id).map(|r| rows(r.0)),
    }
}
/// A new step as the application of a circuit.
pub struct Own<'a> {
    pub net: &'a Net,
    pub setting: Setting,
    pub step: &'a Step,
}
impl App for Own<'_> {
    fn root(&self, children: &[W]) -> Option<W> {
        let mut v = Values::new(self.net, self.setting.off);
        let p = self.step.run(&mut v, self.setting.typed);
        (v.failed.is_empty() && p.children == children).then_some(p.out)
    }
    fn view(&self) -> Vec<u64> {
        let mut v = Values::new(self.net, &[]);
        self.step.run(&mut v, self.setting.typed);
        v.fresh
    }
    fn fill(&self, c: &mut Cx, ports: &node::Ports) {
        let p = self.step.run(&mut OnCx { c, net: self.net, off: self.setting.off }, self.setting.typed);
        p.children.iter().zip(&ports.children).for_each(|(x, y)| c.eqd(x, &dv(y)));
        c.eqd(&p.out, &ports.root);
    }
}

/// Lays out circuit `id` in DIR, from the part p.ID there if the relation is the recursive design's. Returns the room for
/// calls, and the calls of the frame and of the relation.
pub fn lay(dir: &str, net: &Net, ring: &Ring, setting: Setting, id: u64) -> [usize; 3] {
    let (f, put) =
        (setting.frames(net, ring), |x: &str, w: &[u64]| std::fs::write(format!("{dir}/{x}.{id}"), bytes_of(w)).unwrap());
    let s = f.spec(id);
    let room = s.shape.cap() - s.shape.zb() - 1;
    let save = |c: Circuit| c.save(&format!("{dir}/c.{id}")).unwrap();
    if let Some(g) = s.shape.ring {
        let blank = Data::blank(if id == LINK { &ring.link.g.r } else { &ring.row.g.r }.io.len(), 1 << g.kc);
        let c = leaves::run(&f, prover::cx::Mode::Setup, id, &Z, &ring.code(id), &blank).0;
        let (region, left) = (g.end << g.kc, c.left(Room::Main)[0]);
        save(c.finish(id).1.unwrap());
        return [room, region, room - region - left];
    }
    let (mut c, ports) = f.setup(id);
    let k = c.copies().0;
    let left = |c: &Cx| c.left(Room::Main)[0] + if k > 1 { k * c.left(Room::Copies)[0] } else { 0 };
    let before = left(&c);
    if let Some(step) = blank(id) {
        Own { net, setting, step: &step }.fill(&mut c, &ports);
        c.flush();
        put("a", &[0; 3]);
    } else {
        let parts = parse(&words(&std::fs::read(format!("{dir}/p.{id}")).unwrap()));
        let given: Vec<u32> = ports.columns().iter().map(|x| x - (c.one() & !255)).collect();
        let mut t = Target::new(&mut c);
        let done = compile(&mut t, &parts, &given);
        let copies = t.copies();
        put("a", &advice::write(&parts, &done, copies));
        put("w", &Plan::new(&done, copies).to_words());
    }
    put("t", &trace_words(&c, &ports));
    let after = left(&c);
    save(c.finish(id).1.unwrap());
    [room, room - before, before - after]
}
/// The file `lines`, for Lean's check: for each step but `rq` its id, rank, header words, blocks, trapdoor flag, and for each
/// child the header words and the ids allowed.
pub fn lines(f: &Frames) -> Vec<u64> {
    let steps: Vec<&Spec> = f.specs.iter().filter(|s| s.shape.ring.is_none() && s.id != ROWS[2].2).collect();
    let (mut o, head) = (vec![steps.len() as u64], |i: u64| 10 + f.acc_words(i) as u64);
    for s in steps {
        o.extend([s.id, s.rank, head(s.id), (s.shape.cap() - s.shape.zb()) as u64, s.trap as u64, s.slots.len() as u64]);
        s.slots.iter().for_each(|l| o.extend([&[head(l[0]), l.len() as u64][..], l].concat()));
    }
    o
}
/// Lays out all circuits.
pub fn lay_all(dir: &str, net: &Net, ring: &Ring, setting: Setting) -> Vec<(Spec, [usize; 3])> {
    let specs = setting.frames(net, ring).specs;
    std::thread::scope(|s| {
        let jobs: Vec<_> = specs.into_iter().map(|x| s.spawn(move || (lay(dir, net, ring, setting, x.id), x))).collect();
        jobs.into_iter().map(|j| j.join().unwrap()).map(|x| (x.1, x.0)).collect()
    })
}

/// All that provers and validators load.
pub struct System<'a> {
    pub net: &'a Net,
    pub ring: &'a Ring,
    pub setting: Setting,
    pub base: circuits::host::System,
    /// words in a mergeable proof and in a block proof
    pub lengths: [usize; 2],
}
impl<'a> System<'a> {
    pub fn load(dir: &str, net: &'a Net, ring: &'a Ring, setting: Setting) -> System<'a> {
        let f = setting.frames(net, ring);
        let ids: Vec<u64> = f.specs.iter().filter(|s| s.shape.ring.is_none() && blank(s.id).is_none()).map(|s| s.id).collect();
        let circuits =
            f.specs.iter().map(|s| Circuit::load(&s.shape, &format!("{dir}/c.{}", s.id)).expect("a circuit file")).collect();
        let lengths = [MV, SEAL].map(|i| Frames::proof_words(&f.spec(i).shape));
        let proofs =
            node::System::with_regions(f, circuits, vec![Arc::new(ring.link.g.r.clone()), Arc::new(ring.row.g.r.clone())]);
        System { net, ring, setting, lengths, base: circuits::host::System::new(Relations::load(net, dir, &ids), proofs) }
    }
}

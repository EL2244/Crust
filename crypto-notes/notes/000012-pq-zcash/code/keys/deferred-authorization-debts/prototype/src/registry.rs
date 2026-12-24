//! The two registries: the recursive design's sixteen circuits with the 17 kB signer, and the same with debts.
use circuits::{advice, compile::*, fill::Plan, program::*};
use ledger::net::{tag, Net};
use prover::cx::{Cx, Mode, Part as Room};
use prover::hash::{bytes_of, words_from};
use prover::node::{sixteen, trace_words, Constants, Frames, Ports, Spec};
use prover::shape::Shape;
use ring_proofs::regions::{LinkRegion, RowRegion};
use ring_proofs::shapes;
use shifted_keys::signer::{Params, Scheme};
use shifted_keys::words::Chain;

pub const LJ: usize = 12;
pub const LK: usize = 14;
pub const JN: usize = 20;
/// Rows, row leaf, and the step that reads it. The last step only passes the leaf's list on, for `jn`.
pub const RA: [(usize, usize, usize); 3] = [(2, 15, 13), (4, 21, 22), (32, 24, 23)];
/// Groups in rl; machine steps in rj and jn; walk steps in rj and in jn.
pub const GROUPS: usize = 16;
pub const MACHINE: usize = 4;
pub const WALK: usize = 16;
pub const WALK_JN: usize = 256;

/// The lattice signer's parameters on this ledger, and the regions for its two relations.
pub struct Ring {
    pub p: Params,
    pub link: LinkRegion,
    pub row: RowRegion,
}
impl Ring {
    pub fn new(net: &Net) -> Ring {
        let p = Params::new(Scheme::Debt, Chain { net: net.net, id: crate::device::b32(&net.chid) });
        Ring { link: LinkRegion::new(&p), row: RowRegion::new(&p), p }
    }
    /// The places of the region's words that a leaf's hashes read, in the order of Lean's `tieW`.
    pub fn ties(&self, link: bool) -> Vec<u32> {
        let (l, r) = (&self.link, &self.row);
        if link {
            [&l.t1[..], &l.h].concat()
        } else {
            r.t1.iter().copied().chain(r.kd..r.kd + 4).chain([r.number]).chain(r.phi..r.phi + 4).collect()
        }
    }
    /// Writes the copies of a leaf's region and the public words, which the part `frame` constrains. Returns the columns of the
    /// ties.
    pub fn place(&self, c: &mut Cx, link: bool, words: &[Vec<u64>], public: &[u64; 8]) -> Vec<u32> {
        let (w, ties) = (c.bit_region(if link { &self.link.g.r } else { &self.row.g.r }, words), self.ties(link));
        for i in 1..8 {
            let at = c.one() + i as u32;
            c.set(at, public[i]);
            c.public(i, &c.at(at));
        }
        w.iter().flat_map(|w| ties.iter().map(|i| w[*i as usize].column().unwrap_or(0))).collect()
    }
}

/// With `ring`, the registry with debts.
pub fn specs(ring: Option<&Ring>) -> Vec<Spec> {
    let mut v = sixteen();
    let Some(ring) = ring else { return v };
    let more = |l: &[u64]| [&[5, 6, 7, 11, 10, 19, 13, 22, 20][..], l].concat();
    let all = more(&[8, 9, 12, 23]);
    for s in &mut v {
        match s.id {
            6 | 11 => s.slots.iter_mut().for_each(|l| *l = all.clone()),
            7 | 16 => s.slots.iter_mut().for_each(|l| *l = more(&[])),
            9 => (s.rank, s.slots) = (2, vec![vec![8, 9, 12, 13]]),
            _ => (),
        }
    }
    let line = |id: usize, name, shape, slots: Vec<Vec<u64>>| {
        let step = !slots.is_empty();
        Spec { id: id as u64, name, shape, rank: 2 * step as u64, iota: 5, slots, trap: step, passes: false, copies: None }
    };
    v.push(line(LK, "lk", shapes::link(&ring.link.g.r, 1), vec![]));
    v.push(line(LJ, "lj", Shape::pool(), vec![all.clone(), vec![LK as u64]]));
    v.push(line(JN, "jn", Shape::pool(), vec![all.clone()]));
    for (rows, leaf, step) in RA {
        let slots = [all.clone(), vec![leaf as u64]];
        v.push(line(leaf, "ra", shapes::rows(&ring.row.g.r, rows), vec![]));
        v.push(if rows == 32 {
            line(step, "wq", Shape::pool(), slots[1..].to_vec())
        } else {
            line(step, "rj", Shape::pool(), slots.to_vec())
        });
    }
    v
}
pub fn frames(net: &Net, ring: Option<&Ring>) -> Frames {
    Frames { specs: specs(ring), consts: Constants::new(&net.cv(tag::TRAP)) }
}
/// The file `sizes`, which Lean's tools read.
pub fn sizes(ring: &Ring) -> Vec<u64> {
    let n = [GROUPS, MACHINE, WALK, WALK_JN];
    n.iter().map(|x| *x as u64).chain(words_from(&ring.p.pid)).collect()
}
/// The file `lines`: for each circuit its id, rank, header words, blocks, trapdoor flag, and for each child the header
/// words and the ids allowed.
pub fn lines(f: &Frames) -> Vec<u64> {
    let mut o = vec![f.specs.len() as u64];
    for s in &f.specs {
        let head = |i: u64| 10 + f.acc_words(i) as u64;
        o.extend([s.id, s.rank, head(s.id), (s.shape.cap() - s.shape.zb()) as u64, s.trap as u64, s.slots.len() as u64]);
        s.slots.iter().for_each(|l| o.extend([&[head(l[0]), l.len() as u64][..], l].concat()));
    }
    o
}

/// Reads the parts DIR/p.ID, and writes the circuit c.ID, the advice a.ID and t.ID, and the plan w.ID that fills the parts.
/// Returns the room for calls, and the calls of the frame (or the blocks of the region) and of the relations.
pub fn lay(dir: &str, f: &Frames, ring: &Ring, id: u64) -> [usize; 3] {
    let put = |x: &str, w: &[u64]| std::fs::write(format!("{dir}/{x}.{id}"), bytes_of(w)).unwrap();
    let (parts, s) = (parse(&words(&std::fs::read(format!("{dir}/p.{id}")).unwrap())), f.spec(id));
    let (mut cx, ports, given) = match s.shape.ring {
        Some(g) => {
            let (mut c, link) = (Cx::new(Mode::Setup, &s.shape), id == LK as u64);
            let n = if link { &ring.link.g.r } else { &ring.row.g.r }.io.len();
            let columns = ring.place(&mut c, link, &vec![vec![0; n]; 1 << g.kc], &[0; 8]);
            (c, None, columns)
        }
        None => {
            let (c, ports): (Cx, Ports) = f.setup(id);
            let columns = ports.columns().iter().map(|x| x - (c.one() & !255)).collect();
            (c, Some(ports), columns)
        }
    };
    let k = cx.copies().0;
    let left = |c: &Cx| c.left(Room::Main)[0] + if k > 1 { k * c.left(Room::Copies)[0] } else { 0 };
    let before = left(&cx);
    let mut t = Target::new(&mut cx);
    let c = compile(&mut t, &parts, &given);
    let copies = t.copies();
    put("a", &advice::write(&parts, &c, copies));
    put("w", &Plan::new(&c, copies).to_words());
    if let Some(p) = ports {
        put("t", &trace_words(&cx, &p));
    }
    let (after, room) = (left(&cx), s.shape.cap() - s.shape.zb() - 1);
    cx.finish(id).1.unwrap().save(&format!("{dir}/c.{id}")).unwrap();
    [room, room - before, before - after]
}

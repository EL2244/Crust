//! A small recursive system around the ring proofs, for tests and timings: the sixteen frames with hashes for applications,
//! the leaves for twice-shifted keys, and steps that take a masked proof and a leaf.
use crate::leaves::{self, Data, Signed};
use crate::regions::*;
use crate::{shapes, twice};
use prover::{cx::*, matrix::Circuit, node::*, shape::Shape, verify::keyed};
use shifted_keys::{signer::*, wire::*, words::Chain};
use std::sync::Arc;

/// Ids: the link of two keys and its step; rows in batches of 2, 4 and 32 and their steps.
pub const LINK: u64 = 12;
pub const LINK_STEP: u64 = 13;
pub const ROWS: [(usize, u64, u64); 3] = [(2, 14, 15), (4, 20, 21), (32, 22, 23)];
/// One link and one row, on their own.
pub const SINGLE: [u64; 2] = [24, 25];
pub struct Demo {
    pub p: Params,
    pub link: LinkRegion,
    pub row: RowRegion,
    pub sys: System,
}
/// A leaf outputs the hash of four private words, and any other circuit the hash of its children's outputs.
pub fn code(c: &mut Cx, kids: &[Dv], data: &[u64]) -> Dv {
    let key = c.cd(&[1, 2, 3, 4]);
    let m: Vec<In> =
        if kids.is_empty() { (0..4).map(|i| In::New(data[i])).collect() } else { kids.iter().flatten().map(In::Wire).collect() };
    keyed(c, &key, &m).1
}
impl Demo {
    /// wide: with the wide circuits; split: with the split fold.
    pub fn new(wide: bool, split: bool) -> Demo {
        let p = Params::new(Scheme::Twice, Chain { net: 1, id: [0x11; 32] });
        let (link, row) = (LinkRegion::new(&p), RowRegion::new(&p));
        let mut specs: Vec<Spec> = sixteen().into_iter().filter(|s| wide || !(16..20).contains(&s.id)).collect();
        let steps: Vec<u64> = ROWS.iter().map(|r| r.2).chain([LINK_STEP]).collect();
        for s in specs.iter_mut().flat_map(|s| &mut s.slots).filter(|s| s.contains(&5)) {
            s.retain(|i| wide || *i != 19);
            s.extend(&steps);
        }
        let pool = specs.iter().find(|s| s.id == 7).unwrap().slots[0].clone();
        let line = |id, name, shape, rank, slots, trap| Spec {
            id,
            name,
            shape,
            rank,
            iota: 5,
            slots,
            trap,
            passes: false,
            copies: None,
        };
        let mut add = |leaf: u64, step: u64, shape: Shape| {
            specs.push(line(leaf, "leaf", shape, 0, vec![], false));
            specs.push(line(
                step,
                "join",
                Shape::pool(),
                2,
                [pool.clone(), vec![leaf]][(leaf == ROWS[2].1) as usize..].to_vec(),
                true,
            ));
        };
        add(LINK, LINK_STEP, shapes::link(&link.g.r, 2));
        ROWS.iter().for_each(|r| add(r.1, r.2, shapes::rows(&row.g.r, r.0)));
        specs.push(line(SINGLE[0], "leaf", shapes::link(&link.g.r, 1), 0, vec![], false));
        specs.push(line(SINGLE[1], "leaf", shapes::rows(&row.g.r, 1), 0, vec![], false));
        let frames = Frames { specs, consts: Constants { split, ..Constants::new(&TEST_TAG_CV) } };
        let lay = |s: &Spec| match s.shape.ring {
            Some(g) if g.table == shapes::LINK_TABLE => {
                leaves::lay(&frames, s.id, &|c, d| twice::link(c, &p, &link, d), &Data::blank(link.g.r.io.len(), 1 << g.kc))
            }
            Some(g) => leaves::lay(&frames, s.id, &|c, d| facts(c, &p, &row, d), &Data::blank(row.g.r.io.len(), 1 << g.kc)),
            None => ordinary(&frames, s),
        };
        let circuits = frames.specs.iter().map(lay).collect();
        let sys = System::with_regions(frames, circuits, vec![Arc::new(link.g.r.clone()), Arc::new(row.g.r.clone())]);
        Demo { p, link, row, sys }
    }
    /// A payment by one signer and a dummy: the two links and the two rows.
    pub fn payment(&self, i: u8) -> (Vec<Link>, Vec<Signed>) {
        let (draw, phi) = (Draw { theta: [i; 64], zeta: [2; 64], seats: [2, 0, 255, 255] }, [i; 32]);
        let (rows, s) = twice_rows(&self.p, &draw, &[Some(Signer::new([i; 32], [4; 32])), None], &[5; 32], &phi).ok().unwrap();
        let seen = verify_rows(&self.p, &rows, 2, &phi).unwrap();
        let signed = |(n, (kd, s))| Signed { s, kd, phi, bw: Some(rows[..32].try_into().unwrap()), n: n as u8 };
        (s.into_iter().map(|s| s.link).collect(), seen.into_iter().enumerate().map(signed).collect())
    }
    pub fn prove_link(&self, d: &Data) -> Result<Object, Failure> {
        leaves::prove(
            &self.sys,
            if d.words.len() == 1 { SINGLE[0] } else { LINK },
            &|c, d| twice::link(c, &self.p, &self.link, d),
            d,
        )
    }
    pub fn prove_rows(&self, d: &Data) -> Result<Object, Failure> {
        let id = ROWS.iter().find(|r| r.0 == d.words.len()).map_or(SINGLE[1], |r| r.1);
        leaves::prove(&self.sys, id, &|c, d| facts(c, &self.p, &self.row, d), d)
    }
    pub fn step(&self, id: u64, kids: &[&Object], data: &[u64]) -> Result<Object, Failure> {
        step(&self.sys, id, kids, data)
    }
}
pub fn step(sys: &System, id: u64, kids: &[&Object], data: &[u64]) -> Result<Object, Failure> {
    let strings = Strings::new(&[1; 4], None, [2; 4]);
    if sys.frames.spec(id).passes {
        sys.step(id, kids, &Pass, &strings)
    } else {
        sys.step(id, kids, &Gadget { code: &code, data }, &strings)
    }
}
fn ordinary(frames: &Frames, s: &Spec) -> Circuit {
    let (mut c, ports) = frames.setup(s.id);
    if !s.passes {
        Gadget { code: &code, data: &[0; 4] }.fill(&mut c, &ports);
    }
    c.finish(s.id).1.unwrap()
}
/// The sixteen frames without ring proofs.
pub fn baseline() -> System {
    let frames = Frames { specs: sixteen(), consts: Constants::new(&TEST_TAG_CV) };
    let circuits = frames.specs.iter().map(|s| ordinary(&frames, s)).collect();
    System::new(frames, circuits)
}
/// The row facts of payments, or the fact of a single row with number 0.
fn facts(c: &mut Cx, p: &Params, r: &RowRegion, d: &Data) -> Dv {
    if d.words.len() > 1 {
        return twice::row_facts(c, p, r, d);
    }
    let s = leaves::rows(c, p, r, &d.words).remove(0);
    c.eqk(&s.number, &c.ck(r.number_word(0)));
    leaves::hash(c, &p.chain, twice::ROW_FACT, &[&s.kd, &s.phi])
}

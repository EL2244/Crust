//! The programs of a branch, its formats, and the checker of seals (A.4 and F.1).
use crate::{
    accumulate::{self, Matrices},
    batch,
    format::*,
    glue, layers,
    layout::*,
    levels,
    oracle::*,
    program::*,
};
use base::{bytes, need, Dg, Z};
use prover::circuit::{Circuit, Kdf};

pub struct Lane {
    pub program: Program,
    pub plan: glue::Plan,
    pub matrices: Matrices,
    /// the fact itself is the public input, in place of St
    pub direct: bool,
}
impl Lane {
    /// The proofs with this id and rank.
    pub fn new(r: &step::Registry, id: usize, rank: u64) -> Lane {
        let m = Matrices::new(r, id, rank);
        let (p, n) = Program::compile(&m.wallet);
        let c = step::verifier_of(m.circuit());
        assert!(m.wallet.acc > 0 || (p.calls.len(), n.mul, n.dot) == (c.hash, c.mul, c.dot));
        Lane { plan: glue::Plan::new(&p), program: p, matrices: m, direct: false }
    }
    /// The proofs of one circuit outside any registry, whose statements are the facts.
    pub fn direct(ci: &Circuit) -> Lane {
        let m = Matrices::alone(ci.clone(), 0);
        let p = Program::compile(&m.wallet).0;
        Lane { plan: glue::Plan::new(&p), program: p, matrices: m, direct: true }
    }
    pub fn with(self, program: Program) -> Lane {
        Lane { plan: glue::Plan::new(&program), program, ..self }
    }
    /// What the program test needs: the shape, the four numbers of the region, and the names of the circuit. None for a pinned shape.
    pub fn subject(&self) -> Option<program_test::Subject> {
        let c = self.matrices.circuit();
        let Kdf::Tagged(gen) = c.kdf else { return None };
        let lv = c.sh.lv.iter().map(|l| reference::shape::Level { k: l.k, d: l.d, t: l.t, g: l.g as usize }).collect();
        let region = c.reg.as_ref().map(|q| reference::shape::Region {
            b0: q.base,
            b1: q.base + q.nblk,
            s: q.s,
            e: q.x.as_ref().map(|x| x.e()),
        });
        let shape = reference::shape::Shape {
            nb: c.sh.nb,
            rows: c.sh.rows,
            lanes: c.sh.lanes,
            zk: c.sh.zk,
            k: c.sh.nfin,
            dom: c.sh.dom as u64,
            levels: lv,
            pin: None,
            region,
        };
        (c.sh.pin.is_none() && self.matrices.wallet.acc == 0)
            .then(|| program_test::Subject::new(shape, gen, c.id))
    }
}
/// A format with all that follows from it.
pub struct Listed {
    pub format: Format,
    pub layout: Layout,
    pub levels: Levels,
    pub head: Head,
    /// cap in units of 1,024 bytes
    pub weight: usize,
}

/// What a branch fixes for its seals: lane 0 for the P's, lane 1 for the A's, and the ordered list of formats.
pub struct Rules {
    pub reg: Dg,
    pub net: u8,
    pub branch: u32,
    pub lanes: [Lane; 2],
    pub formats: Vec<Listed>,
    /// of all calls, tile by tile
    pub constants: layers::Constants,
}

fn matrix_words(c: &Circuit) -> Vec<u64> {
    let mut v = c.sh.encode();
    v.extend([c.id, c.kb as u64, c.tb as u64]);
    for m in c.rep.iter().chain(&c.top) {
        v.push(m.ptr.len() as u64);
        v.extend(m.ptr.iter().map(|p| *p as u64));
        for e in &m.ent {
            v.push(e.0 as u64);
            v.extend(e.1 .0);
        }
    }
    v
}
impl Rules {
    /// formats: (format, weight)
    pub fn new(reg: Dg, net: u8, branch: u32, lanes: [Lane; 2], formats: &[(Format, usize)]) -> Rules {
        let p = lanes.each_ref().map(|l| &l.program);
        let mut m = prover::wide::digest().to_vec();
        for l in &lanes {
            let (c, block) = (l.matrices.circuit(), (l.matrices.circuit().sh.block.mats)());
            for k in 0..3 {
                m.extend(block.ptr[k].iter().map(|x| *x as u64).chain(block.col[k].iter().map(|x| *x as u64)));
            }
            m.extend([l.direct as u64, l.matrices.wallet.rank, l.matrices.table.iter().flatten().count() as u64]);
            m.extend(l.matrices.table.iter().flatten().flat_map(matrix_words).chain(c.vk));
        }
        let region = |l: &Lane| l.matrices.circuit().reg.as_ref().map_or(vec![], |q| q.text());
        let parts = [
            ("program", p[0].encode()),
            ("program", p[1].encode()),
            ("matrices", m),
            ("region", region(&lanes[0])),
            ("region", region(&lanes[1])),
        ];
        let programs = text(net, "all", &parts.map(|(what, w)| text(net, what, &bytes(&w))).concat());
        let constants = layers::Constants::new(
            p.iter()
                .flat_map(|p| {
                    let mut c = p.calls.clone();
                    c.resize(CALLS * p.tiles(), [0; 8]);
                    c
                })
                .collect(),
        );
        let formats: Vec<Listed> = formats
            .iter()
            .map(|(f, weight)| {
                let layout = Layout { g: f.g, a: f.a, c: p.map(|p| p.tiles()), h: p.map(|p| p.quarters()) };
                let levels = levels(f, &layout).unwrap_or_else(|| panic!("format {} has no parameters", f.text()));
                assert!(
                    levels.bits() >= 128. + f.x as f64
                        && layout.nh() + 4 <= 15 + 2
                        && f.slots(0).max(f.slots(1)) <= 8192
                        && *weight <= 256 << f.unique as usize
                );
                let numbers = [
                    vec![f.g as u32, f.a[0] as u32, f.a[1] as u32, f.x, f.unique as u32, *weight as u32],
                    levels.numbers(),
                ]
                .concat();
                let head = Head { reg: bytes(&reg).try_into().unwrap(), programs, numbers, net, branch };
                Listed { format: f.clone(), layout, levels, head, weight: *weight }
            })
            .collect();
        let tags: Vec<_> = formats.iter().map(|f| tag(&f.head, Kind::Absorb, 0, &[0; 32])).collect();
        for (i, a) in tags.iter().enumerate() {
            assert!(!tags[..i].contains(a), "two formats with one tag");
        }
        Rules { reg, net, branch, lanes, formats, constants }
    }
    /// SHA-256 of the ordered tags.
    pub fn head(&self) -> Hash {
        text(
            self.net,
            "formats",
            &self.formats.iter().flat_map(|f| tag(&f.head, Kind::Absorb, 0, &[0; 32])).collect::<Vec<_>>(),
        )
    }
    /// The program test on forty junk proofs a lane, seeded from the format head (A.4), and the evaluators
    /// of the tables against sums over their entries. Pinned shapes have no program test.
    pub fn start(&self) -> bool {
        let seed = u64::from_le_bytes(self.head()[..8].try_into().unwrap());
        let point = step::fold::elems(&prover::hash::prg(&[seed, 0, 0, 0], 0, 192));
        self.lanes.iter().all(|l| {
            l.matrices.agree(&point)
                && l.subject()
                    .is_none_or(|s| program_test::Trials::new(&s, seed, 40).pass(&l.program.encode(), &s, seed))
        })
    }
    /// The first format that fits.
    pub fn fit(&self, n: [usize; 2]) -> Option<usize> {
        self.formats.iter().position(|f| (0..2).all(|l| n[l] <= f.format.slots(l) && (n[l] > 0) == (f.format.a[l] > 0)))
    }
    /// St and reg for a fact of a lane; the fact itself if the program computes St.
    pub fn public(&self, lane: usize, fact: &Dg) -> [u64; PUBLIC] {
        let w = &self.lanes[lane].matrices.wallet;
        let st = if w.acc > 0 || self.lanes[lane].direct {
            *fact
        } else {
            base::keyed(&base::kdom("agg"), &[&[w.circuit.id, w.rank][..], &self.reg, fact].concat())
        };
        [st, self.reg].concat().try_into().unwrap()
    }
    /// lists: the facts d in lane 0 and the roots of the A's in lane 1. A seal is a salt and a proof.
    pub fn check(&self, seal: &[u8], lists: [&[Dg]; 2]) -> bool {
        let Some(f) = self.fit(lists.map(|l| l.len())) else { return false };
        let f = &self.formats[f];
        need("seal.size", seal.len() <= 1024 * f.weight)
            && seal.len() >= 32
            && need("seal.zero", !lists.iter().any(|l| l.contains(&Z)))
            && self.verify(f, seal, lists).is_some()
    }
    fn verify(&self, f: &Listed, seal: &[u8], lists: [&[Dg]; 2]) -> Option<()> {
        let g = Oracle::new(&f.head, seal[..32].try_into().unwrap());
        let t = &mut Reader::new(&g, &seal[32..], f.format.x);
        let com = levels::commitment(t, &f.levels, 0, 0);
        let layers = layers::check(t, &f.layout, &self.constants)?;
        statement(t, f, lists);
        let mut claims = vec![];
        for (l, lane) in self.lanes.iter().enumerate().filter(|l| f.format.a[l.0] > 0) {
            let added = accumulate::check(t, &lane.program, &lane.matrices, f.format.slot_bits(l))?;
            let public: Vec<_> = lists[l].iter().map(|d| self.public(l, d)).collect();
            claims.push(glue::check(
                t,
                &lane.program,
                &lane.plan,
                &f.layout,
                l,
                &added,
                &padded(&public, f.format.slots(l)),
            )?);
        }
        claims.extend(layers);
        let sw = batch::check(t, claims)?;
        (levels::check(t, &f.levels, &f.layout, com, &sw) && t.ok && need("seal.length", t.done())).then_some(())
    }
}
/// Slot i >= v.len() repeats slot i mod v.len(); the result has n slots.
pub fn padded<T: Clone>(v: &[T], n: usize) -> Vec<T> {
    v.iter().cycle().take(n).cloned().collect()
}
/// The counts and the facts of the padded lists, in the clear.
pub fn statement(t: &mut impl Channel, f: &Listed, lists: [&[Dg]; 2]) {
    if !base::on("seal.statement") {
        return;
    }
    for l in 0..2 {
        t.public(&(f.format.slots(l) as u64).to_le_bytes());
        t.public(&bytes(&padded(lists[l], f.format.slots(l)).concat()));
    }
}

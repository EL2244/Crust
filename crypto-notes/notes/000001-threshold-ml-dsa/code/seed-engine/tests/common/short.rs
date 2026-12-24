//! A program on residues modulo p, with places in all slots, wires that are held in further slots, and picks.
use super::{End, Play, bit};
use mldsa::{Q, ring};
use seed_engine::fp::{self, P};
use seed_engine::fq;
use seed_engine::keys::Terms;
use seed_engine::program::{Family, Form, NONE, Parties, Picks, Plan, Program, Public, Ring, Wire, members};
use seed_engine::run::Run;
use seed_engine::{Abort, Set};

/// In one ring and slot: z = x y + u in all slots, the opened z x, and x + z opened by the narrow panel.
pub struct Cell {
    pub ring: Ring,
    pub sources: [Wire; 3],
    pub z: Vec<Wire>,
    pub product: Public,
    pub sum: Wire,
    pub shown: Public,
}

/// The lanes of x and z under a list that reads an opened vector, and their product with y.
pub struct Picked {
    pub by: Picks,
    pub lanes: Wire,
    pub kept: Wire,
}

pub struct Short {
    pub terms: Terms,
    pub plan: Plan,
    pub lanes: usize,
    /// By slot, for bits, residues modulo q and residues modulo p.
    pub cells: Vec<[Cell; 3]>,
    pub picked: Vec<Picked>,
    /// For each ring, the opened sum of the z of all slots, each in its own slot.
    pub parts: [Public; 3],
    pub whole: [Wire; 3],
}

impl Short {
    pub fn new(t: &Terms, parties: Parties, lanes: usize) -> Result<Short, Abort> {
        let (mut p, all, mut cells, mut picked) =
            (Program::new(t, parties), parties.preparers, vec![], vec![]);
        let families = [Family::All, Family::Known(members(all)[1], 0), Family::One((1 << t.f) - 1)];
        p.follow();
        for s in 0..t.slots {
            p.turn_to(s);
            let cell = [Ring::Bit, Ring::Residue, Ring::Short].map(|ring| {
                let [x, y, u] = families.map(|family| p.source(family, ring, lanes));
                let z = p.keep_in(Form::product(x, y, Some(u)), all, 0, ((1 << t.slots) - 1) & !(1 << s));
                let product = p.open(Form::product(z[0], x, None), all, 0);
                let sum = if ring == Ring::Bit { p.xor(x, z[0]) } else { p.given(ring, lanes, 1, 0) };
                let shown = p.open(Form::linear(sum), parties.narrow, 0);
                z.iter().chain(&[x, y, u]).for_each(|&w| p.output(w));
                Cell { ring, sources: [x, y, u], z, product, sum, shown }
            });
            let (by, zeros) = (p.picks(lanes, 2), p.zeros(5));
            let chosen = p.pick(&[cell[0].sources[0], zeros, cell[0].z[0]], by);
            let kept = p.keep(Form::product(chosen, cell[0].sources[1], None), all, 0);
            [chosen, kept].iter().for_each(|&w| p.output(w));
            picked.push(Picked { by, lanes: chosen, kept });
            cells.push(cell);
        }
        let of = |i: usize| cells.iter().map(|c| c[i].z[0]).collect::<Vec<_>>();
        let parts = [0, 1, 2].map(|i| p.open_parts(&of(i), parties.narrow, 0));
        p.turn_to(0);
        let [a, b] = [0; 2].map(|_| p.source(Family::All, Ring::P26, 9));
        let whole = [a, b, p.keep(Form::product(a, b, Some(a)), all, 0)];
        Ok(Short { terms: *t, plan: p.finish()?, lanes, cells, picked, parts, whole })
    }

    /// The list of picks: it skips by the opened bits, and each seventh lane is a zero.
    fn list(&self, shown: &[u64]) -> Vec<u32> {
        let lane = |l: usize| ((3 * l + 2 * bit(shown, l) as usize) % (2 * self.lanes + 5)) as u32;
        (0..self.lanes).map(|l| if l % 7 == 6 { NONE } else { lane(l) }).collect()
    }

    /// The values of a wire of slot s from the points of a set.
    pub fn read(&self, end: &End, ring: Ring, s: usize, w: Wire, from: Set) -> Vec<u32> {
        let (e, mut out) = (self.terms.small(), vec![0; self.lanes]);
        let mut planes = vec![0; e.m * self.lanes.div_ceil(64)];
        for j in members(from) {
            let (run, words) = (end.run(j), planes.len() / e.m);
            if ring == Ring::Bit {
                e.add_scaled(&mut planes, run.bits(w), words, e.lagrange_at(from, j, self.terms.slot(s)));
            }
            for (sum, &x) in out.iter_mut().zip(run.residues(w)) {
                *sum = match ring {
                    Ring::Short => fp::add(*sum, fp::mul(x, fp::lagrange_at(from, j, s))),
                    _ => ring::add(*sum, ring::mul(x, fq::lagrange_at(from, j, s))),
                };
            }
        }
        ct::open_slice(&planes);
        ct::open_slice(&out);
        if ring == Ring::Bit {
            assert!(planes[self.lanes.div_ceil(64)..].iter().all(|&x| x == 0), "a value is no bit");
            out = (0..self.lanes).map(|l| bit(&planes, l)).collect();
        }
        out
    }

    /// The false kept values, and the false opened values.
    pub fn wrong(&self, end: &End) -> (usize, usize) {
        let (f, run, mut out) = (self.terms.f, end.run(end.ids[0]), (0, 0));
        let from = end.ids[..f + 1].iter().fold(0, |s, j| s | 1 << j);
        let last = end.ids[end.ids.len() - f - 1..].iter().fold(0, |s, j| s | 1 << j);
        let differ = |a: &[u32], b: &[u32]| a.iter().zip(b).filter(|(x, y)| x != y).count();
        let shown = |ring, p| match ring {
            Ring::Bit => (0..self.lanes).map(|l| bit(run.public_bits(p), l)).collect(),
            _ => run.public_residues(p).to_vec(),
        };
        for i in 0..3 {
            let (modulus, mut total) = ([2, Q as u64, fp::MOD as u64][i], vec![0; self.lanes]);
            let form = |a: &[u32], b: &[u32], c: &[u32]| -> Vec<u32> {
                (0..a.len()).map(|l| ((a[l] as u64 * b[l] as u64 + c[l] as u64) % modulus) as u32).collect()
            };
            for (s, cell) in self.cells.iter().map(|c| &c[i]).enumerate() {
                let [x, y, u] = cell.sources.map(|w| self.read(end, cell.ring, s, w, from));
                let z = self.read(end, cell.ring, s, cell.z[0], from);
                let others = (0..self.terms.slots).filter(|&t| t != s);
                assert!(others.zip(&cell.z[1..]).all(|(t, &w)| self.read(end, cell.ring, t, w, last) == z));
                out.0 += differ(&z, &form(&x, &y, &u));
                out.1 += differ(&shown(cell.ring, cell.product), &form(&z, &x, &vec![0; z.len()]));
                out.1 += differ(&shown(cell.ring, cell.shown), &form(&z, &vec![1; z.len()], &x));
                total = form(&z, &vec![1; z.len()], &total);
                if i == 0 {
                    let all = [&x[..], &[0; 5], &z[..]].concat();
                    let list = self.list(run.public_bits(cell.shown));
                    let want: Vec<_> =
                        list.iter().map(|&l| all.get(l as usize).copied().unwrap_or(0)).collect();
                    assert_eq!(self.read(end, Ring::Bit, s, self.picked[s].lanes, last), want);
                    let kept = self.read(end, Ring::Bit, s, self.picked[s].kept, from);
                    out.0 += differ(&kept, &form(&want, &y, &vec![0; z.len()]));
                }
            }
            out.1 += differ(&shown(self.cells[0][i].ring, self.parts[i]), &total);
        }
        let value = |w, l: usize| {
            let at = |j| end.run(j).p(w)[l].scale(fp::lagrange_at(from, j, 0));
            ct::open(members(from).into_iter().fold(P::ZERO, |s, j| s.plus(&at(j))).0)
        };
        let [a, b, c] = self.whole.map(|w| (0..9).map(|l| P(value(w, l))).collect::<Vec<_>>());
        out.0 += (0..9).filter(|&l| a[l].times(&b[l]).plus(&a[l]) != c[l]).count();
        out
    }
}

impl Play for Short {
    fn plan(&self) -> &Plan {
        &self.plan
    }

    fn before(&self, _: usize, run: &mut Run) -> Result<(), Abort> {
        for (cells, picked) in self.cells.iter().zip(&self.picked) {
            for cell in &cells[if run.done() == 1 { 1 } else { 3 }..] {
                let add = if cell.ring == Ring::Short { fp::add } else { ring::add };
                let (x, z) = (run.residues(cell.sources[0]), run.residues(cell.z[0]));
                run.give_residues(cell.sum, x.iter().zip(z).map(|(&x, &z)| add(x, z)).collect());
            }
            if run.done() == 2 {
                run.give_picks(picked.by, self.list(run.public_bits(cells[0].shown)));
            }
        }
        Ok(())
    }
}

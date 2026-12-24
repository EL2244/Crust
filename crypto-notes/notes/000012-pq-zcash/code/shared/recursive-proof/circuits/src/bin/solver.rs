//! solver DIR: what the glue of the frames says. The solver reads a circuit file and makes only the deductions that
//! its constraints force. It starts from the messages, hints and pads of a table that the prover filled on random
//! children. When it is stuck, it is given the missing words of the first call that waits. It then compares what it found with that table. Last, it
//! removes constraints from the seal one at a time, to see whether the outcome changes.
use circuits::{host::setting, trial::*};
use prover::cx::*;
use prover::field::{kinv, kmul, F};
use prover::hash::{compress64, prg};
use prover::matrix::{Circuit, Table};
use prover::node::*;
use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashSet};

const OUTPUT: u32 = u32::MAX;

/// The rows of a file, copies written out, and their coordinates over K.
fn equations(c: &Circuit) -> (Vec<Row>, Vec<Row>) {
    let lists: Vec<Vec<Form>> = (0..NS)
        .map(|s| {
            let mut m = vec![vec![]; c.rows(s)];
            c.entries(s, |r, col, v| m[r].push((col, *v)));
            m
        })
        .collect();
    let at = |s: usize, r: usize| lists[s].get(r).cloned().unwrap_or_default();
    let lanes = [(2, vec![(0, 1)]), (S_LIN, vec![]), (S_DC, (0..8).map(|i| (S_DA + i, S_DB + i)).collect())];
    let rows: Vec<Row> = lanes
        .iter()
        .flat_map(|(o, ps)| {
            (0..c.rows(*o)).map(move |r| Row { ps: ps.iter().map(|p| (at(p.0, r), at(p.1, r))).collect(), c: at(*o, r) })
        })
        .collect();
    let limb = |f: &Form, j: usize| -> Form { f.iter().filter(|e| e.1 .0[j] != 0).map(|e| (e.0, F::k(e.1 .0[j]))).collect() };
    let part = |r: &Row, j: usize| {
        // y^a y^b has a term y^j
        let pairs = (0..9).map(|i| (i / 3, i % 3)).filter(move |(a, b)| [1, 2, 4, 3, 6][a + b] >> j & 1 == 1);
        let ps = r.ps.iter().flat_map(|p| pairs.clone().map(|(a, b)| (limb(&p.0, a), limb(&p.1, b))));
        Row { ps: ps.filter(|p| !p.0.is_empty() && !p.1.is_empty()).collect(), c: limb(&r.c, j) }
    };
    let parts = rows.iter().flat_map(|r| (0..3).map(move |j| part(r, j))).collect();
    (rows, parts)
}
fn columns(r: &Row) -> Vec<u32> {
    let mut v: Vec<u32> = r.ps.iter().flat_map(|p| p.0.iter().chain(&p.1)).chain(&r.c).map(|e| e.0).collect();
    v.sort();
    v.dedup();
    v
}

struct Solver<'a> {
    eqs: Vec<&'a Row>,
    /// for each equation its unknown columns; for each column the equations that read it
    open: Vec<u32>,
    readers: &'a [Vec<u32>],
    bits: &'a HashSet<u32>,
    value: Vec<Option<u64>>,
    queue: Vec<u32>,
    /// On random children the constraints contradict each other, so the order of deductions matters. A call's output
    /// comes only from the call, and an equation that does not define its newest word waits until nothing else moves.
    age: &'a [u32],
    waiting: BinaryHeap<Reverse<(u32, u32)>>,
    hold: bool,
    wide: bool,
}
impl Solver<'_> {
    fn learn(&mut self, c: u32, v: u64) {
        if self.value[c as usize].is_none() {
            self.value[c as usize] = Some(v);
            self.queue.push(c);
        }
    }
    /// The known part of a form, and its unknown terms.
    fn split(&self, f: &Form) -> (F, Form) {
        let mut o = (F::ZERO, vec![]);
        for e in f {
            match self.value[e.0 as usize] {
                Some(v) => o.0 += e.1.mulk(v),
                None => o.1.push(*e),
            }
        }
        o
    }
    fn holds(&self, r: &Row) -> bool {
        r.ps.iter().fold(self.split(&r.c).0, |s, p| s + self.split(&p.0).0 * self.split(&p.1).0).is_zero()
    }
    fn deduce(&mut self, e: usize, now: bool) {
        let r = self.eqs[e];
        // the equation as: rest + sum of coefficient * unknown = 0, or rest + (a + unknowns)^2 = 0
        let (mut rest, mut terms) = self.split(&r.c);
        for p in &r.ps {
            let (a, b) = (self.split(&p.0), self.split(&p.1));
            if !a.1.is_empty() && !b.1.is_empty() {
                if p.0 != p.1 || r.ps.len() > 1 || !terms.is_empty() {
                    return;
                }
                (rest, terms) = (rest.frob(191) + a.0, a.1);
                break;
            }
            rest += a.0 * b.0;
            terms.extend(a.1.iter().map(|e| (e.0, e.1 * b.0)).chain(b.1.iter().map(|e| (e.0, e.1 * a.0))));
        }
        normalize(&mut terms);
        let newest = terms.iter().map(|t| self.age[t.0 as usize]).max().unwrap_or(OUTPUT);
        if newest == OUTPUT {
            return;
        }
        let defines = columns(r).iter().all(|&c| self.age[c as usize] <= newest || self.age[c as usize] == OUTPUT);
        let forward = r.ps.iter().all(|p| self.split(&p.0).1.is_empty() && self.split(&p.1).1.is_empty());
        if !(now || r.ps.is_empty() || defines && forward) {
            return self.waiting.push(Reverse((newest, e as u32)));
        }
        if terms.len() > 1
            && terms.iter().all(|e| self.bits.contains(&e.0) && e.1 .0[0].is_power_of_two() && e.1 .0[1..] == [0, 0])
            && terms.iter().fold(0, |s, e| s | e.1 .0[0]).count_ones() as usize == terms.len()
        {
            terms.iter().for_each(|e| self.learn(e.0, (rest.0[0] & e.1 .0[0] != 0) as u64));
        } else if (1..=3).contains(&terms.len()) {
            // elimination over K, on three equations
            let n = terms.len();
            let mut m: Vec<Vec<u64>> = (0..3).map(|j| terms.iter().map(|e| e.1 .0[j]).chain([rest.0[j]]).collect()).collect();
            for i in 0..n {
                let Some(p) = (i..3).find(|&p| m[p][i] != 0) else { return };
                m.swap(i, p);
                let inv = kinv(m[i][i]);
                m[i].iter_mut().for_each(|x| *x = kmul(*x, inv));
                for q in (0..3).filter(|&q| q != i) {
                    let (f, row) = (m[q][i], m[i].clone());
                    m[q].iter_mut().zip(row).for_each(|(x, y)| *x ^= kmul(f, y));
                }
            }
            (0..n).for_each(|i| self.learn(terms[i].0, m[i][n]));
        }
    }
    /// The selector and the compression of a block.
    fn call(&mut self, u: u32) {
        let get = |s: &Self, j: usize| s.value[256 * u as usize + j];
        let Some(ctl) = get(self, J_LF) else { return };
        for w in (0..12).filter(|w| ctl >> (CTL as usize + 1 + w / 2) & 1 == 1) {
            if let Some(v) = get(self, J_CUR + w % 4) {
                self.learn(256 * u + (if w < 4 { J_CV + w } else { J_M + w - 4 }) as u32, v);
            }
        }
        let x: Option<Vec<u64>> = (J_T..J_CUR).map(|j| get(self, j)).collect();
        if let (Some(x), None) = (x, get(self, J_OUT + 3).and(get(self, J_OUT))) {
            let o = compress64(x[10..].try_into().unwrap(), x[2..10].try_into().unwrap(), x[0], ctl & 0xff_0000_00ff);
            let upper = if self.wide { Some(J_HI) } else { (ctl >> 63 == 1).then_some(J_CUR) };
            for i in 0..4 {
                self.learn(256 * u + (J_OUT + i) as u32, o[0][i]);
                upper.inspect(|j| self.learn(256 * u + (j + i) as u32, o[1][i]));
            }
        }
    }
    /// Makes the deductions that need not wait.
    fn settle(&mut self) {
        self.hold = true;
        self.run();
        self.hold = false;
    }
    fn run(&mut self) {
        loop {
            let Some(c) = self.queue.pop() else {
                let Some(Reverse((_, e))) = (!self.hold).then(|| self.waiting.pop()).flatten() else { return };
                self.deduce(e as usize, true);
                continue;
            };
            for &e in &self.readers[c as usize] {
                self.open[e as usize] -= 1;
                let (n, r) = (self.open[e as usize], self.eqs[e as usize]);
                if n > 0 && (n <= 3 || n <= 64 && r.ps.is_empty()) {
                    self.deduce(e as usize, false);
                }
            }
            if (J_T..J_OUT).contains(&(c as usize % 256)) {
                self.call(c / 256);
            }
            if let (false, J_X | J_Y) = (self.wide, c as usize % 256) {
                let word = |j: usize| (c & !255) + j as u32;
                let both = self.value[word(J_X) as usize].zip(self.value[word(J_Y) as usize]);
                both.inspect(|(x, y)| self.learn(word(J_AND), x & y));
            }
        }
    }
}

/// Words given to the solver, the frame's words left unknown or found otherwise than in the table, and failing rows.
#[derive(PartialEq, Debug)]
struct Outcome {
    given: usize,
    unknown: usize,
    other: usize,
    failing: usize,
}
struct Case {
    rows: Vec<Row>,
    parts: Vec<Row>,
    cols: Vec<Vec<u32>>,
    readers: Vec<Vec<u32>>,
    age: Vec<u32>,
    table: Table,
    trace: Trace,
    /// the constant and the selectors of the children's ids; messages, hints and pads
    fixed: Vec<u32>,
    start: Vec<u32>,
    wide: bool,
}
impl Case {
    fn solve(&self, without: Option<usize>) -> Outcome {
        let (n, none) = (self.rows.len(), Row::default());
        let gone = |e: usize| without == Some(if e < n { e } else { (e - n) / 3 });
        let eqs: Vec<&Row> =
            self.rows.iter().chain(&self.parts).enumerate().map(|(e, r)| if gone(e) { &none } else { r }).collect();
        let is_bit = |r: &&&Row| r.c.len() == 1 && r.ps.len() == 1 && r.ps[0].0 == r.c && r.ps[0].1 == r.c;
        let bits = eqs[n..].iter().filter(is_bit).map(|r| r.c[0].0).collect();
        let open = self.cols.iter().map(|c| c.len() as u32).collect();
        let value = vec![None; self.readers.len()];
        let mut s = Solver {
            eqs,
            open,
            readers: &self.readers,
            bits: &bits,
            value,
            queue: vec![],
            age: &self.age,
            waiting: BinaryHeap::new(),
            hold: false,
            wide: self.wide,
        };
        self.fixed.iter().chain(&self.start).for_each(|&c| s.learn(c, self.table.get(c)));
        (n..s.eqs.len()).filter(|&e| self.cols[e].len() == 1).for_each(|e| s.deduce(e, false));
        let mut given = self.start.len();
        for &u in &self.trace.calls {
            s.settle();
            // message words first, and then whatever else the call lacks
            for range in [J_M..J_CV, J_T..J_CUR] {
                let missing: Vec<u32> = range.map(|j| 256 * u + j as u32).filter(|&c| s.value[c as usize].is_none()).collect();
                given += missing.len();
                missing.iter().for_each(|&c| s.learn(c, self.table.get(c)));
                s.settle();
            }
        }
        s.run();
        let adders = self.trace.adders.iter().flat_map(|u| [J_X, J_Y, J_CO].map(|j| 256 * u + j as u32));
        // an adder that serves for its AND leaves the carries unread
        let adders = adders.filter(|&c| !self.readers[c as usize].is_empty());
        let public = (1..8).map(|i| self.fixed.last().unwrap() + i);
        let own = self
            .trace
            .words
            .iter()
            .copied()
            .chain(adders)
            .chain(public)
            .chain(self.trace.calls.iter().flat_map(|u| (J_T..J_CUR).map(move |j| 256 * u + j as u32)));
        let (mut unknown, mut other) = (0, 0);
        own.for_each(|c| match s.value[c as usize] {
            None => unknown += 1,
            Some(v) => other += (v != self.table.get(c)) as usize,
        });
        let failing = (0..n).filter(|&e| s.open[e] == 0 && !s.holds(s.eqs[e])).count();
        Outcome { given, unknown, other, failing }
    }
}

fn main() {
    let dir = std::env::args().nth(1).unwrap();
    let frames = setting(&dir).1;
    println!("circuit: words given to the solver and the number expected, the frame's words left unknown, words found otherwise, failing rows");
    for c in circuits(&frames, &dir) {
        let s = frames.spec(c.id);
        let random = |(j, ids): (usize, &Vec<u64>)| {
            let (k, seed) = (frames.spec(ids[j % ids.len()]), [c.id, j as u64, 0, 0]);
            let (acc, proof) = (prg(&seed, 0, frames.dims(k.iota).words()), prg(&seed, 1, Frames::proof_words(&k.shape)));
            Object { id: k.id, rank: k.rank, out: prg(&seed, 2, 4).try_into().unwrap(), acc, proof }
        };
        let kids: Vec<Object> = s.slots.iter().enumerate().map(random).collect();
        let root = if s.passes { kids[0].out } else { [7; 4] };
        let table = table(&frames, &[1, 2, 3, 4], c.id, &kids.iter().collect::<Vec<_>>(), root, &Pass, &mut Blank).0;
        let (setup, ports) = frames.setup(c.id);
        let picks = ports.vars.iter().filter(|v| v.0 > 1000 && v.0 % 1000 >= 500).map(|v| v.1[0].0);
        let (rows, parts) = equations(&c);
        let cols: Vec<Vec<u32>> = rows.iter().chain(&parts).map(columns).collect();
        let mut readers = vec![vec![]; 256 * c.sh.cap()];
        cols.iter().enumerate().for_each(|(e, v)| v.iter().for_each(|&x| readers[x as usize].push(e as u32)));
        // of the two halves of a Merkle node's message, the selector fixes one, and the other is given when it is missed
        let node = |x: &u32| table.get(x & !255 | J_LF as u32) >> (CTL + 1) & 63 != 0;
        let start: Vec<u32> = setup.trace.given.iter().copied().filter(|x| x % 256 >= J_CUR as u32 || !node(x)).collect();
        let fixed = picks.chain([setup.one()]).collect();
        let mut age = vec![0; readers.len()];
        setup.trace.words.iter().enumerate().for_each(|(i, &x)| age[x as usize] = i as u32 + 1);
        let upper = if c.sh.wide() { J_HI } else { J_CUR };
        let outputs = setup.trace.calls.iter().map(|u| (u, J_OUT)).chain(setup.trace.upper.iter().map(|u| (u, upper)));
        outputs.for_each(|(&u, j)| age[256 * u as usize + j..][..4].fill(OUTPUT));
        let case = Case { rows, parts, cols, readers, age, table, trace: setup.trace, fixed, start, wide: c.sh.wide() };
        // the key, and the rank, which an adder bounds; the trapdoor's preimage; for each child its rank, output, accumulator, proof and hints; the fold's messages and value, and the
        // pads with their commitment; the output, unless it is the child's
        let n = frames.dims(s.iota).point();
        let children: usize = kids.iter().map(|a| 1 + 4 + a.acc.len() + a.proof.len() + 6).sum();
        let fold = if kids.is_empty() { 3 } else { 6 * n + 3 + s.shape.zk as usize * (3 * n + 15 + 12) };
        let expected = 5 + children + fold + 4 * (s.trap || !s.passes) as usize + 4 * s.trap as usize;
        let all = case.solve(None);
        println!("{:>4}: {} of {expected}, {}, {}, {}", s.name, all.given, all.unknown, all.other, all.failing);
        if c.id == 65 {
            let n = case.rows.len();
            let part = |t: usize| (t..n).step_by(12).filter(|&r| case.solve(Some(r)) == all).collect::<Vec<_>>();
            let missed = std::thread::scope(|s| {
                (0..12)
                    .map(|t| s.spawn(move || part(t)))
                    .collect::<Vec<_>>()
                    .into_iter()
                    .flat_map(|j| j.join().unwrap())
                    .collect::<Vec<_>>()
            });
            let words = |r: &usize| case.cols[*r].iter().map(|c| (c / 256, c % 256)).collect::<Vec<_>>();
            println!(
                "      of its {n} rows, removed one at a time, {} go unseen. They read {:?}",
                missed.len(),
                missed.iter().map(words).collect::<Vec<_>>()
            );
        }
    }
}

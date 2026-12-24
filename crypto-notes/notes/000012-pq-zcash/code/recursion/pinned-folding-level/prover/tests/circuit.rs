//! The verifier as a circuit leaves the prover no choice beyond its messages. Starting from nothing, we call an input word of a hash call
//! free if no constraint has fixed it when that call is reached, and follow what the block and the glue then determine.
use pinned::{block::*, circuit::*, merge::*, prove::*, shape::Shape};
use prover::block::{J_AND, J_C, J_CO, J_CUR, J_K, J_LF, J_M, J_OUT, J_T, J_X, J_Y};
use prover::circuit::{Csr, Cx, S_DA, S_DB, S_DC};
use prover::field::*;
use std::collections::HashMap;

type Form = Vec<(u32, F)>;
/// the sum of the products equals the form
struct Gate(Vec<(Form, Form)>, Form);

fn rows(ci: &Circuit, s: usize) -> Vec<Form> {
    let all = |m: &Csr| (0..m.ptr.len()).map(|n| m.row(n).to_vec()).collect::<Vec<_>>();
    let shift = |r: &Form, c: u32| r.iter().map(|e| (e.0 + 256 * c * (e.0 as usize >> 8 >= ci.tb) as u32, e.1)).collect();
    all(&ci.rep[s]).iter().flat_map(|r| (0..1 << ci.kb).map(|c| shift(r, c))).chain(all(&ci.top[s])).collect()
}
struct State<'a> {
    ci: &'a Circuit,
    w: &'a [u64],
    gates: Vec<Gate>,
    readers: HashMap<u32, Vec<usize>>,
    known: Vec<bool>,
    bit: Vec<bool>,
    queue: Vec<u32>,
}
impl State<'_> {
    fn at(&self, blk: u32, j: usize) -> u32 {
        blk << 8 | if self.ci.sh.opt.layered { moved(j) } else { j } as u32
    }
    fn value(&self, v: u32) -> u64 {
        self.w[(v as usize >> 8) * self.ci.sh.stride() + (v as usize & 255)]
    }
    fn learn(&mut self, v: u32) {
        if !std::mem::replace(&mut self.known[v as usize], true) {
            self.queue.push(v);
        }
    }
    fn all(&self, f: &Form) -> bool {
        f.iter().all(|e| self.known[e.0 as usize])
    }
    fn block(&mut self, b: u32) {
        let has = |s: &Self, j: usize, n: usize| (j..j + n).all(|j| s.known[s.at(b, j) as usize]);
        if has(self, J_X, 2) {
            self.learn(self.at(b, J_AND));
        }
        if !has(self, J_LF, 1) {
            return;
        }
        let control = self.value(self.at(b, J_LF)) >> 56;
        if control & 1 == 1 && has(self, J_M, 12) && has(self, J_T, 1) {
            let upper = control >> 7 == 1 && self.ci.sh.kind() != Kind::Full;
            (if upper { J_CUR } else { J_OUT }..J_OUT + 4).for_each(|j| self.learn(self.at(b, j)));
        }
        for i in (0..12).filter(|i| control >> (1 + i / 2) & 1 == 1) {
            if has(self, J_CUR + i % 4, 1) {
                self.learn(self.at(b, if i < 4 { J_K + i } else { J_M + i - 4 }));
            }
        }
    }
    fn gate(&mut self, g: usize) {
        let Gate(pairs, c) = &self.gates[g];
        if pairs.len() == 1 && pairs[0].0 == *c && pairs[0].1 == *c {
            // a bit; for an adder, its carry out once the operands and the carry in are known
            let open: Vec<u32> = c.iter().map(|e| e.0).filter(|v| !self.known[*v as usize]).collect();
            if let [v] = open[..] {
                let b = v >> 8;
                if v == self.at(b, J_CO) && self.known[self.at(b, J_X) as usize] && self.known[self.at(b, J_Y) as usize] {
                    self.learn(v);
                    self.learn(self.at(b, J_C));
                }
            }
            return;
        }
        let mut open: HashMap<u32, F> = HashMap::new();
        let mut add = |f: &Form, k: F| f.iter().filter(|e| !self.known[e.0 as usize]).for_each(|e| *open.entry(e.0).or_default() += k * e.1);
        let value = |f: &Form| f.iter().fold(F::ZERO, |s, e| s + e.1.mulk(self.value(e.0)));
        add(c, F::ONE);
        for (a, b) in pairs {
            match (self.all(a), self.all(b)) {
                (true, _) => add(b, value(a)),
                (_, true) => add(a, value(b)),
                _ => return,
            }
        }
        // three equations over K
        let open: Vec<(u32, F)> = open.into_iter().filter(|e| !e.1.is_zero()).collect();
        let mut m: Vec<Vec<u64>> = (0..3).map(|i| open.iter().map(|e| e.1 .0[i]).collect()).collect();
        for pass in 0..2 {
            for r in &m {
                let on: Vec<usize> = (0..r.len()).filter(|i| r[*i] != 0).collect();
                let bits = on.iter().all(|i| self.bit[open[*i].0 as usize]);
                if on.len() == 1 || bits && rank_f2(&on.iter().map(|i| F::k(r[*i])).collect::<Vec<_>>()) == on.len() {
                    on.iter().for_each(|i| self.learn(open[*i].0));
                }
            }
            for i in 0..3 * (1 - pass) {
                let Some(p) = m[i].iter().position(|x| *x != 0) else { continue };
                let (pivot, inverse) = (m[i].clone(), kinv(m[i][p]));
                for k in (0..3).filter(|k| *k != i) {
                    let u = kmul(m[k][p], inverse);
                    m[k].iter_mut().zip(&pivot).for_each(|(x, y)| *x ^= kmul(u, *y));
                }
            }
        }
    }
    fn settle(&mut self) {
        while let Some(v) = self.queue.pop() {
            self.block(v >> 8);
            for g in self.readers.get(&v).cloned().unwrap_or_default() {
                self.gate(g);
            }
        }
    }
}
/// (free input words, words that the glue reads and nothing determines)
fn freedom(ci: &Circuit, w: &Witness) -> (usize, Vec<u32>) {
    let mut gates = vec![];
    for l in 0..ci.sh.lanes {
        let [a, b, c, lin] = [0, 1, 2, 3].map(|k| rows(ci, 4 * l + k));
        gates.extend(a.into_iter().zip(b).zip(c).map(|((a, b), c)| Gate(vec![(a, b)], c)));
        gates.extend(lin.into_iter().map(|c| Gate(vec![], c)));
    }
    let (a, b): (Vec<_>, Vec<_>) = (0..8).map(|i| (rows(ci, S_DA + i), rows(ci, S_DB + i))).unzip();
    gates.extend(rows(ci, S_DC).into_iter().enumerate().map(|(n, c)| Gate((0..8).map(|i| (a[i][n].clone(), b[i][n].clone())).collect(), c)));
    let n = 256 << ci.sh.nb;
    let mut s = State { ci, w: &w.w, gates, readers: HashMap::new(), known: vec![false; n], bit: vec![false; n], queue: vec![] };
    for (g, Gate(pairs, c)) in s.gates.iter().enumerate() {
        pairs.iter().flat_map(|p| p.0.iter().chain(&p.1)).chain(c).for_each(|e| s.readers.entry(e.0).or_default().push(g));
        if let ([(a, b)], [(v, F::ONE)]) = (&pairs[..], &c[..]) {
            s.bit[*v as usize] |= a == c && b == c;
        }
    }
    s.readers.values_mut().for_each(|v| v.dedup());
    // only the constant 1 is given
    s.learn(s.at(0, J_M));
    (0..s.gates.len()).for_each(|g| s.gate(g));
    s.settle();
    let mut free = 0;
    // the parts that hold the children come first
    for b in (ci.tb.max(1)..w.used).chain(1..ci.tb).map(|b| b as u32) {
        if s.value(s.at(b, J_LF)) >> 56 & 1 == 1 {
            for j in J_M..J_M + 12 {
                free += !s.known[s.at(b, j) as usize] as usize;
                s.learn(s.at(b, j));
                s.settle();
            }
            assert!(s.known[s.at(b, J_OUT) as usize], "block {b}: tweak or control word open");
        }
    }
    let loose = s.readers.keys().copied().filter(|v| !s.known[*v as usize]).collect();
    (free, loose)
}

fn demo(c: &mut Cx, sh: &Shape, s: u64) {
    let id = c.id;
    stamp::demo(c, 0, (sh.cap() - sh.zb() - 1) * 3 / 4, s);
    c.id = id;
}
#[test]
fn only_messages_are_free() {
    let full = ["11,64,1,0,0,0,64,6,11,5,0,6,6,4,2/5,90,3", "10,64,1,0,0,1,32,6,10,5,0,6,6,4,0/5,60,2"];
    let layered = ["11,128,1,0,0,0,64,7,10,4,0,5,6,4,2/5,90,3", "10,128,1,0,0,1,32,7,9,4,0,5,6,4,0/5,60,2"];
    let cases = [
        ("B", "8,53,1,1,8,0,48,6,8,8,2,4,6,6,3", full),
        ("B", "8,53,1,1,8,0,48,6,8,8,2,4,6,6,3/5,70,2", full),
        ("F", "8,53,1,1,8,0,48,6,8,8,2,4,6,6,3/5,70,2", full),
        ("L", "8,79,1,1,8,0,24,7,7,8,2,3,6,6,3/5,50,2", layered),
        ("L", "9,79,1,1,8,0,100,9,6,8,2/9,130,2", layered),
    ];
    for (o, wallet, s) in cases {
        let sh = |s: &str, d: usize| Shape::parse(&format!("{o}:{s}@{d}"));
        let leaves = (1..3).map(|id| setup(&sh(wallet, 1), id, |c| demo(c, &sh(wallet, 1), 0)).0).collect();
        let r = tower(leaves, [sh(s[0], 2), sh(s[1], 3), sh(s[1], 4), sh(s[1], 5)]);
        let leaf = |v: u64| {
            let w = witness(r.circuit(1), |c| demo(c, &sh(wallet, 1), v)).0;
            Registry::leaf(1, w.x[1..5].try_into().unwrap(), prove(r.circuit(1), &r.key, w, &[v; 4], false).unwrap())
        };
        let (a, b) = (leaf(5), leaf(6));
        let shrunk = r.step(SHRINK, &[&r.step(PAIR_OF[0], &[&a, &b], false).unwrap()], false).unwrap();
        for (id, children) in [(PAIR_OF[0], vec![&a, &b]), (DEEP_FINAL, vec![&shrunk])] {
            let (w, agg) = r.witness(id, &children).unwrap();
            let (free, loose) = freedom(r.circuit(id), &w);
            // the key, the height, the join bit and the rounds of the accumulation
            let own = 4 + 1 + (children.len() - 1) + 2 * (agg.acc.len() - 3);
            // a proof, a statement, a height with an accumulator, and v1; the last check then fixes v2
            let child = |s: &&Stamp| s.agg.proof.len() + 4 + (s.agg.height > 0) as usize + s.agg.acc.len() + 3;
            // the check at zeta fixes up to three words of g2, those in the last of its gates
            let fixed = |s: &&Stamp| r.circuit(s.agg.id).sh.pin.map_or(0, |p| 3.min(((r.circuit(s.agg.id).sh.nfin >> p.mm) + 1) % 8 + 1));
            let sent = own + children.iter().map(|s| child(s) - fixed(s)).sum::<usize>();
            assert!(free == sent && loose.is_empty(), "{o}:{wallet}, step {id}: {free} free of {sent}, {} loose", loose.len());
        }
    }
}

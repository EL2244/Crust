//! cheaters DIR [OUT]: counts for the verifier, steps on random children, wrong ids, ranks and selectors, and cheating
//! provers. OUT receives the cheaters' objects, and the verdicts on them. Without it, only the counts are printed.
use circuits::{
    host::{setting, System},
    trial::*,
};
use ledger::scenario::{self, ToyLane};
use ledger::{stamp, stamp::Host, witness::Witness, Rng};
use prover::cx::{Cx, J_CO};
use prover::field::{kmul, F};
use prover::fold::Folder;
use prover::hash::*;
use prover::matrix::{Circuit, Table, NS, S_DA, S_DB, S_DC};
use prover::node::*;
use prover::registry::Registry;
use prover::verify::{verify, Given};
use std::collections::{BTreeMap, HashSet};

/// Takes one circuit's hints from another table.
struct Mixed<'a>(Folder<'a>, Folder<'a>, u64);
impl Oracle for Mixed<'_> {
    fn value(&mut self, c: &Claim) -> F {
        match c {
            Claim::Glue { id, .. } if *id == self.2 => self.1.value(c),
            _ => self.0.value(c),
        }
    }
    fn fold(&mut self, d: Dims, c: &[Claim], mu: &[F], round: &mut dyn FnMut([F; 2]) -> F) -> F {
        self.0.fold(d, c, mu, round)
    }
}
/// The failing rows of a table that read a column in the set.
fn failing(c: &Circuit, t: &Table, set: &dyn Fn(u32) -> bool) -> usize {
    let mut rows = HashSet::new();
    for s in 0..NS {
        let kind = if s < 3 { 0 } else { s.min(8) };
        c.entries(s, |r, col, _| _ = set(col).then(|| rows.insert((kind, r))));
    }
    c.failures(t).iter().filter(|x| rows.contains(x)).count()
}

/// Whether the table meets the constraints over K that read only columns in the set.
fn only(c: &Circuit, t: &Table, set: &dyn Fn(u32) -> bool) -> bool {
    // coordinate j of a row, as the columns that it reads and its value
    let part = |m: usize, r: usize, j: usize| {
        let e = if r < c.top[m].rows() { c.top[m].row(r) } else { &[] };
        let e: Vec<_> = e.iter().filter(|e| e.1 .0[j] != 0).collect();
        (e.is_empty(), e.iter().all(|e| set(e.0)), e.iter().fold(0, |s, e| s ^ kmul(e.1 .0[j], t.get(e.0))))
    };
    // y^a y^b has a term y^j
    let meets = |a: usize, b: usize, j: usize| [1, 2, 4, 3, 6][a + b] >> j & 1 == 1;
    let lanes: [(usize, Vec<(usize, usize)>); 3] =
        [(2, vec![(0, 1)]), (3, vec![]), (S_DC, (0..8).map(|i| (S_DA + i, S_DB + i)).collect())];
    lanes.iter().all(|(out, products)| {
        (0..c.top[*out].rows()).flat_map(|r| (0..3).map(move |j| (r, j))).all(|(r, j)| {
            let (_, mut inside, mut v) = part(*out, r, j);
            for (&(p, q), a, b) in
                products.iter().flat_map(|x| (0..9).map(move |i| (x, i / 3, i % 3))).filter(|x| meets(x.1, x.2, j))
            {
                let (x, y) = (part(p, r, a), part(q, r, b));
                if !x.0 && !y.0 {
                    inside &= x.1 && y.1;
                    v ^= kmul(x.2, y.2);
                }
            }
            !inside || v == 0
        })
    })
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let dir = &a[1];
    let (net, frames) = setting(dir);
    let system = System::load(&net, dir, frames);
    let (frames, key, reg) = (&system.proofs.frames, &system.proofs.key, &system.proofs.registry);
    let all = circuits(frames, dir);
    let by_id = |id| all.iter().find(|c| c.id == id).unwrap();

    println!("Counts");
    let mut keys = vec![frames.consts.agg, frames.consts.fp, frames.consts.fc, frames.consts.td];
    let mut words = HashSet::new();
    for (name, id) in [("Pool", 5), ("Seal", 65), ("Big", 16), ("Mid", 18)] {
        let (mut c, sh) = (Cx::native(), &frames.spec(id).shape);
        let k = verify(&mut c, sh, &Default::default(), &Default::default(), &[], &mut Given(F::ZERO, F::ZERO));
        println!("{name}: {} words, {} hash steps, {} calls", k.read, k.steps, c.n.hash);
        let ranks = frames.specs.iter().filter(|s| s.shape == *sh).map(|s| s.rank);
        words.extend(ranks.map(|r| (proof_word(sh.tag, r), k.steps)));
    }
    let calls = |id| frames.setup(id).0.n.hash;
    let header = keyed_calls(10 + frames.dims(5).words());
    println!("a second Pool child adds {} calls, of which {header} are for its header", calls(6) - calls(11));
    words.extend(frames.specs.iter().filter(|s| !s.slots.is_empty()).map(|s| (fold_word(s.id, s.rank), 80)));
    for (w, steps) in &words {
        let [km, kt] = prover::hash::keys(*w, key);
        keys.extend((0..32).map(|i| kx(&km, i)).chain((1..=*steps).map(|i| kx(&kt, i))));
    }
    println!("{} derivations, {} hash keys, {} distinct", words.len(), keys.len(), keys.iter().collect::<HashSet<_>>().len());
    let Some(out) = a.get(2) else { return };

    println!("\nRandom children: the checks that fail, with their numbers of constraints, and the failing rows of the file");
    let random = |id: u64, seed: u64| {
        let s = frames.spec(id);
        let (acc, proof) = (prg(&[seed; 4], 0, frames.dims(s.iota).words()), prg(&[seed; 4], 1, Frames::proof_words(&s.shape)));
        Object { id, rank: s.rank, out: [seed; 4], acc, proof }
    };
    for id in [65, 18, 19] {
        let child = random(frames.spec(id).slots[0][0], 1);
        let (t, _, faults) = table(frames, key, id, &[&child], child.out, &Pass, &mut Blank);
        println!("{}: {faults:?}; rows {}", frames.spec(id).name, by_id(id).failures(&t).len());
    }

    println!("\nIds, ranks and selectors, on the rows of the files");
    for s in frames.specs.iter().filter(|s| s.slots.len() == 1 && !s.shape.wide()) {
        let ((setup, ports), c, first) = (frames.setup(s.id), by_id(s.id), s.slots[0][0]);
        let picks: Vec<u32> = ports.vars.iter().filter(|v| v.0 >= 1500 && v.1[0].0 != setup.one()).map(|v| v.1[0].0).collect();
        let run = |rank| table(frames, key, s.id, &[&Object { rank, ..random(first, 2) }], [2; 4], &Pass, &mut Blank).0;
        let adders: HashSet<u32> = setup.trace.adders.iter().map(|b| 256 * b + J_CO as u32).collect();
        let ranks: Vec<u64> = [0, 1, 2, 3, 4, 255, 1 << 16, !0]
            .into_iter()
            .filter(|&r| failing(c, &run(r), &|x| adders.contains(&x)) == 0)
            .collect();
        // selectors: all 0/1 patterns, and two words that add up to 1, with the id that they give
        let (t, id, n) = (run(frames.spec(first).rank), ports.children[0][8].column().unwrap(), picks.len());
        let patterns = (0..1u64 << n).map(|m| (0..n).map(|i| m >> i & 1).collect::<Vec<_>>());
        let split = (1..n).map(|i| {
            (0..n)
                .map(|j| {
                    if j == 0 {
                        6
                    } else if j == i {
                        7
                    } else {
                        0
                    }
                })
                .collect()
        });
        let (mut ids, mut tried) = (vec![], 0);
        for p in patterns.chain(split).filter(|_| n > 0) {
            let mut u = t.clone();
            picks.iter().zip(&p).for_each(|(&c, &v)| u.set(c, v));
            u.set(id, p.iter().zip(&s.slots[0]).fold(0, |x, (&v, &i)| x ^ kmul(v, i)));
            tried += 1;
            if only(c, &u, &|x| picks.contains(&x) || x == id || x == setup.one()) {
                ids.push(u.get(id));
            }
        }
        println!("{}: child ranks that pass {ranks:?}; of {tried} selectors, {} pass, with ids {ids:?}", s.name, ids.len());
    }

    println!("\nA check cut from pay, rl and hs, under the true key: the ledger's scenario, with hints and folds on the weakened table");
    let cut: Vec<(Circuit, u32)> = [5, 11, 1].map(|id| without_last_word(by_id(id))).into();
    let weak = Registry::new(&all.iter().map(|c| cut.iter().find(|x| x.0.id == c.id).map_or(c, |x| &x.0)).collect::<Vec<_>>());
    let mut made = vec![];
    let cheat = Cheat { system: &system, all: &all, cut: &cut, weak: &weak, made: &mut made };
    scenario::run(&mut Host::new(&net, cheat), &mut ToyLane(Rng::seeded(2)), 0, 3);
    let mut tally = BTreeMap::new();
    let mut verdicts = String::new();
    for (i, (a, broken)) in made.iter().enumerate() {
        let name = frames.spec(a.id).name;
        let table = if *broken { "table fails its true circuit" } else { "table satisfies its true circuit" };
        *tally.entry(format!("{name}, {table}: {}", verdict(frames, key, reg, a))).or_insert(0) += 1;
        save(&format!("{out}/o.{i:03}-{name}"), a);
        let (p, d) = (frames.verify(key, a, &mut Folder::new(reg)), frames.decide(a, &mut Folder::new(reg)));
        verdicts += &format!("o.{i:03}-{name} proof {p}, accumulator {d}\n");
    }
    std::fs::write(format!("{out}/verdicts"), verdicts).unwrap();
    tally.iter().for_each(|(k, n)| println!("{n:>3} {k}"));
    let forged = &made.iter().find(|x| x.0.id == 5).unwrap().0;
    let mut mixed = Mixed(Folder::new(reg), Folder::new(&weak), 5);
    let faults = table(frames, key, 11, &[forged], forged.out, &Pass, &mut mixed).2;
    println!("a parent that takes the false hint but folds on the true table fails {faults:?}");
}
/// The circuit without the rows that read the last free word that it uses, and that word's column.
fn without_last_word(c: &Circuit) -> (Circuit, u32) {
    let col = c.top.iter().flat_map(|m| &m.ent).map(|e| e.0).filter(|x| x % 256 > 192).max().unwrap();
    let kind = |s: usize| if s < 3 { 0 } else { s.min(S_DC) };
    let mut rows = HashSet::new();
    (0..NS).for_each(|s| c.entries(s, |r, x, _| _ = (x == col).then(|| rows.insert((kind(s), r)))));
    let mut o = c.clone();
    for (s, m) in o.top.iter_mut().enumerate() {
        *m = Default::default();
        (0..c.top[s].rows()).for_each(|r| m.push(if rows.contains(&(kind(s), r)) { &[] } else { c.top[s].row(r) }));
    }
    (o, col)
}
/// A prover that changes that word in the cut circuits, and works on the weakened table throughout.
struct Cheat<'a> {
    system: &'a System,
    all: &'a [Circuit],
    cut: &'a [(Circuit, u32)],
    weak: &'a Registry,
    made: &'a mut Vec<(Object, bool)>,
}
impl stamp::Prover for Cheat<'_> {
    type Object = Object;
    fn step(&mut self, children: &[&Object], wit: &Witness) -> Object {
        let (id, r, key) = (wit.id as u64, &self.system.relations, &self.system.proofs.key);
        let (mut t, a, _) =
            table(&self.system.proofs.frames, key, id, children, wit.out, &r.filling(wit), &mut Folder::new(self.weak));
        let (own, cut) = (self.all.iter().find(|c| c.id == id).unwrap(), self.cut.iter().find(|x| x.0.id == id));
        cut.inspect(|x| t.set(x.1, t.get(x.1) ^ 2));
        let a = attach(cut.map_or(own, |x| &x.0), key, &t, &a, false).expect("the table satisfies the circuit that is proved");
        self.made.push((a.clone(), !own.failures(&t).is_empty()));
        a
    }
    fn bytes(&self, o: &Object) -> Vec<u8> {
        o.bytes()
    }
}
/// Calls in a keyed hash of n words.
fn keyed_calls(n: usize) -> usize {
    n.div_ceil(8) + n.div_ceil(128) - 1
}

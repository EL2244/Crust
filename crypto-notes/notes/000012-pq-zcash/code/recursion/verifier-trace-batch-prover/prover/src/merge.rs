//! The merge circuit of Section H: the base system's circuit for n wallet proofs, laid out on the wide block, and the outer verifier.
use crate::{circuit::*, f8::F8, shape, Dg, F};
use base::block::{J_AUX, J_CUR, J_K, J_LF, J_M, J_OUT, J_T};
use base::circuit::{self as bc, Csr, Cx, Mode, S_DA, S_DB, S_DC};
use base::hash::{tweak, T_APP};
use base::recursion::{self as rec, Agg, Node, Registry};
use std::collections::HashSet;
/// The numbers of the wallet circuit and of the merge circuit in the registry.
pub const WALLET: usize = 1;
pub const MERGE: usize = 2;
/// The three kinds of wallet proof of Section J, as shapes of the base system.
pub fn wallet_shape(kind: &str) -> bc::Shape { bc::Shape::parse(match kind {
    "small" => "10,49,1,1,8,0,224,6,13,35,18,4,12,25,18",
    "large" => "11,49,1,1,8,0,512,6,12,48,18,4,12,28,19",
    "large148" => "11,49,1,1,8,0,512,6,12,55,18,4,12,33,16",
    "toy" => "7,49,1,1,8,0,32,6,6,12,0,4,5,6,0", // no security, for tests
    _ => panic!("small, large, large148 or toy") }) }
/// The demonstration circuit: a chain of n steps along Merkle paths, with private positions.
pub fn demo(c: &mut Cx, n: usize, s: u64) { let mut acc = c.digest(&[s, 2, 3, 4]); let z = c.ck(0);
    for i in 0..n { let p = (acc[0].v() % 3) as usize; let (e1, e2) = (c.bit(p == 1), c.bit(p == 2)); c.enforce(e1.f(), e2.f(), z.f());
        let t = c.ck(tweak(T_APP, 0, 0, i as u64)); acc = c.node(&t, &acc, &e1, &e2, [&[i as u64, s, 1, 2], &[9, 9, s, i as u64]]); }
    for i in 0..4 { c.public(1 + i, &acc[i]); } }
pub fn wallet_circuit(sh: &bc::Shape) -> bc::Circuit { let mut c = Cx::new(Mode::Setup, sh); demo(&mut c, sh.cap() - sh.zb() - 1, 1); c.finish().1.unwrap() }
/// n distinct hiding proofs for the demonstration circuit
pub fn wallet_proofs(ci: &bc::Circuit, id: usize, n: u64) -> Vec<Agg> { let sh = &ci.sh; (0..n).map(|i| { let mut c = Cx::new(Mode::Witness, sh); demo(&mut c, sh.cap() - sh.zb() - 1, 9 + i); let w = c.finish().0;
    Agg { stmt: w.x[1..5].try_into().unwrap(), proof: base::prove::prove(ci, &ci.vk, w, &[i; 4], false).unwrap(), acc: vec![], id, height: 0 } }).collect() }

/// The wired word of the wide block that holds word j of the base system's block. The base system's adder has no place here.
pub fn wired(j: usize) -> usize { match j {
    J_T => W_CTR, J_LF => W_LF, J_M..J_K => W_MSG + j - J_M, J_K..J_CUR => W_CV + j - J_K, J_CUR..J_OUT => W_CUR + j - J_CUR, 184..188 => W_OUT + j - J_OUT,
    J_AUX..195 => 14 + j - J_AUX, 195..LAYOUT_WORDS => 24 + j - 195, _ => panic!("word {j} is not wired") } }
const LAYOUT_WORDS: usize = J_AUX + 18;
/// A shape of the base system that only lays out blocks: 18 free words in each, and two lanes of products.
pub fn layout(nu: usize) -> bc::Shape { bc::Shape::parse(&format!("{nu},{LAYOUT_WORDS},2,0,0,0,{},8,0,0,0@255", 1usize << nu)) }
fn word(v: u32) -> u32 { (v >> 8) << 6 | wired(v as usize & 255) as u32 }
/// Products of the two lanes alternate and come first, eight to a group. Dot groups follow. Linear constraints fill table L from the start.
fn part(m: &[Csr]) -> Part { let n = |s: usize| m[s].ptr.len(); let (np, nd, nl) = ((n(0) + n(4)).div_ceil(8), n(S_DC), (n(3) + n(7)).div_ceil(8)); let mut p = Part { groups: (np + nd).max(nl), dots: np..np + nd, ent: Default::default() };
    let mut put = |t: usize, row: usize, e: &[(u32, F)]| { let s = p.ent[t].len(); p.ent[t].extend(e.iter().map(|x| Entry { row: row as u32, word: word(x.0), coef: x.1 })); p.ent[t][s..].sort_by_key(|x| x.word); };
    for t in 0..4 { for r in 0..n(t) + n(4 + t) { put(t, r, m[4 * (r & 1) + t].row(r >> 1)); } }
    for q in 0..nd { put(2, 8 * (np + q), m[S_DC].row(q)); for i in 0..8 { put(0, 8 * (np + q) + i, m[S_DA + i].row(q)); put(1, 8 * (np + q) + i, m[S_DB + i].row(q)); } }
    p }
pub fn convert(c: &bc::Circuit, number: u64, shape: shape::Shape) -> Circuit { assert!(c.sh == layout(shape.nu()) && c.reg.is_none() && c.alt.is_empty() && (S_DC + 1..S_DA).all(|s| c.rep[s].ptr.is_empty() && c.top[s].ptr.is_empty()));
    let o = Circuit { number, shape, kb: c.kb, tb: c.tb, rep: part(&c.rep), top: part(&c.top), public: std::array::from_fn(|j| word((J_M + j) as u32)) }; assert!(o.well_formed(), "the circuit does not fit the shape"); o }

/// Is every block whose output is read tied to a counter of tier 0? We look for a linear constraint that makes the counter a sum of
/// multiples of bits, with coefficients below 2^58. Bits are the word x_0, words w with w w = w, and products of sums of bits.
pub fn admissible(c: &Circuit) -> bool { let k = 1u32 << c.kb; let canon = |v: u32| if (v >> 6) as usize >= c.tb { v & !((k - 1) << 6) } else { v };
    let rows = |e: &[Entry], n: usize| { let mut o = vec![0..0; n]; let mut s = 0; for g in e.chunk_by(|a, b| a.row == b.row) { o[g[0].row as usize] = s..s + g.len(); s += g.len(); } o };
    // facts from the copied part hold in every copy and are stored under copy 0; facts from the other part hold for the word named
    let (mut bit, mut tied): ([HashSet<u32>; 2], [HashSet<u32>; 2]) = Default::default(); bit[1].insert(c.public[0]); let parts = [&c.rep, &c.top];
    let local = |p: usize, v: u32| p == 0 && (v >> 6) as usize >= c.tb; let has = |s: &[HashSet<u32>; 2], p: usize, v: u32| s[0].contains(&canon(v)) || !local(p, v) && s[1].contains(&v);
    for p in [0, 1, 0, 1] { let q = parts[p]; let r: Vec<_> = (0..3).map(|t| rows(&q.ent[t], 8 * q.groups)).collect();
        for n in (0..8 * q.groups).filter(|n| !q.dots.contains(&(n >> 3))) { let [a, b, o] = [0, 1, 2].map(|t| &q.ent[t][r[t][n].clone()]); if o.len() != 1 || o[0].coef != F::ONE { continue; }
            let sum = |e: &[Entry]| e.iter().all(|x| x.coef == F::ONE && has(&bit, p, x.word));
            if (a == o && b == o || sum(a) && sum(b)) && (p == 1 || local(p, o[0].word)) { bit[p].insert(o[0].word); } } }
    for p in 0..2 { for g in parts[p].ent[3].chunk_by(|a, b| a.row == b.row) { for l in 0..3 { for e in g.iter().filter(|e| e.word as usize & 63 == W_CTR && e.coef.0[l] == 1) {
        if g.iter().all(|x| x.word == e.word || x.coef.0[l] == 0 || x.coef.0[l] < 1 << 58 && has(&bit, p, x.word)) && (p == 1 || local(p, e.word)) { tied[p].insert(e.word & !63); } } } } }
    let out = |v: u32| (W_OUT..W_OUT + 4).contains(&(v as usize & 63));
    (0..2).all(|p| parts[p].ent.iter().flatten().all(|e| !out(e.word) || has(&tied, p, e.word & !63))) && c.public.iter().all(|&v| !out(v) || has(&tied, 1, v & !63)) }

/// The registry, with the merge circuit in both forms.
pub struct Merge { pub reg: Registry, pub n: usize, pub words: Vec<u64>, pub desc: Description }
impl Merge {
    pub fn new(wallet: bc::Circuit, n: usize, shape: u64) -> Merge { let shape = shape::listed(shape).unwrap();
        let reg = rec::registry(vec![(WALLET, wallet)], vec![(MERGE, Node { sh: layout(shape.nu()), k: n, child: WALLET, two: false, ib: 1 })]);
        let c = convert(reg.c[MERGE].as_ref().unwrap(), MERGE as u64, shape); assert!(admissible(&c)); let words = describe(&[&c]); let desc = Description::new(&words).unwrap(); Merge { reg, n, words, desc } }
    pub fn circuit(&self) -> &Circuit { &self.desc.circuits[0] }
    pub fn wallet(&self) -> &bc::Circuit { self.reg.c[WALLET].as_ref().unwrap() }
    /// The base system's own witness phase. None if it rejects a wallet proof.
    pub fn witness(&self, ch: &[&Agg]) -> Option<(bc::Witness, Agg)> { rec::witness(&self.reg, MERGE, ch) }
    /// The statement of the wide proof, from the registry key, stmt and acc.
    pub fn statement(&self, stmt: &Dg, acc: &[u64]) -> [u64; 8] { let mut c = Cx::native(); let mut h = rec::header(acc.len()); h.fresh(&mut c, &[&self.reg.key[..], stmt, acc].concat());
        [1, h.st[0].v(), h.st[1].v(), h.st[2].v(), h.st[3].v(), MERGE as u64, 1, 0] }
    /// Is acc a true claim about the registry's table?
    pub fn decide(&self, acc: &[u64]) -> bool { let d = self.reg.node[MERGE].as_ref().unwrap().1; acc.len() == 3 * d.len() && rec::decide(&self.reg, d, acc) }
    /// The outer verifier, around a verifier for wide proofs.
    pub fn outer(&self, a: &Agg, verify: impl Fn(&Description, &[u64; 8], &[u64]) -> bool) -> bool { verify(&self.desc, &self.statement(&a.stmt, &a.acc), &a.proof) && self.decide(&a.acc) }
}
/// The prover's table, from a witness of the base system.
pub fn table(c: &Circuit, w: &bc::Witness) -> Table { let (nb, k) = (c.shape.blocks(), 1usize << c.kb); let st = w.w.len() / nb; let mut o = vec![0u64; nb * shape::WORDS];
    for (d, s) in o.chunks_mut(shape::WORDS).zip(w.w.chunks(st)).take(w.used) { for (j, n) in [(J_T, 2), (J_M, 8), (J_K, 4), (J_CUR, 8), (J_AUX, 2), (195, 16)] { d[wired(j)..][..n].copy_from_slice(&s[j..j + n]); } }
    let (mut a, mut b) = (vec![F8::zero(); c.groups()], vec![F8::zero(); c.groups()]); let mut set = |g: usize, i: usize, v: &(F, F)| { a[g].set(i, v.0); b[g].set(i, v.1); };
    // rows stored in each lane of the copied part: the copies of a row are adjacent, and the other part follows
    let plain = |p: &Part| p.ent[..3].iter().filter_map(|e| e.iter().rev().find(|x| (x.row as usize) < 8 * p.dots.start)).map(|x| x.row as usize + 1).max().unwrap_or(0);
    let (n, top) = (plain(&c.rep), c.rep.groups << c.kb);
    for l in 0..2 { let (r, t) = w.ab[l].split_at((n + 1 - l) / 2 * k);
        for (j, v) in r.chunks(k).enumerate() { let row = 2 * j + l; for (cp, x) in v.iter().enumerate() { set((row >> 3 << c.kb) + cp, row & 7, x); } }
        for (j, x) in t.iter().enumerate() { set(top + (2 * j + l >> 3), 2 * j + l & 7, x); } }
    let (r, t) = w.ab[2].split_at(8 * k * c.rep.dots.len());
    for (j, x) in r.iter().enumerate() { set((c.rep.dots.start << c.kb) + (j >> 3), j & 7, x); } for (j, x) in t.iter().enumerate() { set(top + c.top.dots.start + (j >> 3), j & 7, x); }
    Table { w: o, a, b, x: w.x } }

/// The wide shape for a batch of Section J.
pub fn shape_for(kind: &str, n: usize) -> u64 { match (kind, n) { ("small", 14) | ("toy", 3..) => 3, ("small", 56) => 2, ("small", 112) | ("large", 88) => 1, ("large148", 72) => 6, ("toy", _) => 8, _ => panic!("not a batch of Section J") } }
/// A batch: the merge circuit, and three distinct wallet proofs, which the batch repeats.
pub struct Batch { pub merge: Merge, pub proofs: Vec<Agg> }
impl Batch {
    pub fn new(kind: &str, n: usize) -> Batch { let merge = Merge::new(wallet_circuit(&wallet_shape(kind)), n, shape_for(kind, n)); let proofs = wallet_proofs(merge.wallet(), WALLET, 3); Batch { merge, proofs } }
    pub fn children(&self) -> Vec<&Agg> { (0..self.merge.n).map(|i| &self.proofs[i % self.proofs.len()]).collect() }
    /// The table, and the merge without its proof, by the base system's witness phase.
    pub fn table(&self) -> (Table, Agg) { let (w, a) = self.merge.witness(&self.children()).unwrap(); (table(self.merge.circuit(), &w), a) }
}
/// Return free memory and restart the count of peak memory, after setup.
pub fn reset_peak() { extern "C" { fn malloc_trim(pad: usize) -> i32; } unsafe { malloc_trim(0); } let _ = std::fs::write("/proc/self/clear_refs", "5"); }
/// Peak resident memory in MB.
pub fn peak() -> usize { std::fs::read_to_string("/proc/self/status").unwrap().lines().find_map(|l| l.strip_prefix("VmHWM:")?.trim().strip_suffix("kB")?.trim().parse::<usize>().ok()).unwrap() * 1024 / 1_000_000 }
/// The median time in seconds of n runs, after one to warm up.
pub fn median(n: usize, mut f: impl FnMut()) -> f64 { f(); let mut v: Vec<f64> = (0..n).map(|_| { let t = std::time::Instant::now(); f(); t.elapsed().as_secs_f64() }).collect(); v.sort_by(f64::total_cmp); v[n / 2] }
/// Keep freed memory in the process, so that repeated runs are warm.
pub fn keep_memory() { extern "C" { fn mallopt(p: i32, v: i32) -> i32; } unsafe { mallopt(-1, -1); mallopt(-4, 0); mallopt(-8, 1); } } // no trimming, no mmap, one arena

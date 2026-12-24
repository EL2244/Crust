//! No block of the heap that the prover frees holds a mask, a random value, a polynomial, an entry of the table, a salt,
//! a node of the tree, the challenge of the degree test, a part of the witness or a sum of the IOP, but for what its
//! proof sends. This holds after calls that pass and after refusals on the leaf, a link, a range, the shell and the slack.
#![allow(unsafe_code)]
#[allow(dead_code)]
mod common;

use common::World;
use glaze_proof::field::P;
use glaze_proof::hash::{Digest, Transcript, Tree, sample_fp, sample_fps};
use glaze_proof::lppc::{DEGREE, Parallel, digit_poly};
use glaze_proof::pack::Reader;
use glaze_proof::pcs::{self, Batch};
use glaze_proof::poly::{eval, ntt};
use glaze_proof::proof::Setup;
use glaze_proof::relation::{DIGITS, FB, KB, KD, kappa_c, key_rows, system, witness};
use glaze_proof::{Fail, Fp, Params, Unfit};
use glaze_proof::{block_commit, block_commit_with_cap, leaf, prove, prove_with_cap};
use mldsa::keccak::{Stream, Xof};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::hint::black_box;
use std::sync::OnceLock;
use zeroize::Zeroize;

const KINDS: [&str; 14] = [
    "masks",
    "draws",
    "polynomials",
    "table",
    "salts",
    "nodes",
    "cap",
    "root",
    "challenge",
    "test",
    "key",
    "witness",
    "sums",
    "digits",
];
/// Words in a mark on small values.
const RUN: usize = 16;

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
    /// Whether the values that the honest proof sends count as public.
    static SENT: Cell<bool> = const { Cell::new(false) };
    static FOUND: Cell<[usize; KINDS.len()]> = const { Cell::new([0; KINDS.len()]) };
}

fn word(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(b[at..at + 8].try_into().expect("eight bytes"))
}

fn folded(words: impl Iterator<Item = u64>) -> u64 {
    words.fold(0, |x, w| x.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ w)
}

/// An element as it lies in memory.
fn stored(x: Fp) -> u64 {
    (((x.to_u64() as u128) << 64) % P as u128) as u64
}

/// The n bits from each place of a proof on.
fn windows(proof: &[u8], n: usize) -> HashSet<u64> {
    let bit = |i: usize| (proof[i / 8] >> (i % 8) & 1) as u64;
    let (mut out, mut x) = (HashSet::new(), 0u64);
    for i in 0..8 * proof.len() {
        x = x >> 1 | bit(i) << (n - 1);
        if i + 1 >= n {
            out.insert(x);
        }
    }
    out
}

/// Marks of one word, each with its kind and whether the proof sends it, marks of RUN words, marks of whole blocks, and
/// one mark of each kind for the control.
#[derive(Default)]
struct Marks {
    words: HashMap<u64, (usize, bool)>,
    runs: HashMap<u64, usize>,
    blocks: HashMap<Vec<u8>, usize>,
    sample: [Vec<u64>; KINDS.len()],
    sent: [HashSet<u64>; 2],
}

impl Marks {
    fn add(&mut self, kind: usize, mark: u64, sent: bool) {
        self.words.entry(mark).or_insert((kind, sent));
        if self.words[&mark] == (kind, false) || self.sample[kind].is_empty() {
            self.sample[kind] = vec![mark];
        }
    }

    fn values(&mut self, kind: usize, x: &[Fp]) {
        for &v in x.iter().filter(|&&v| v != Fp::ZERO) {
            self.add(kind, stored(v), self.sent[0].contains(&v.to_u64()));
        }
    }

    fn bytes<'a>(&mut self, kind: usize, x: impl IntoIterator<Item = &'a [u8]>) {
        for b in x {
            self.add(kind, word(b, 0), self.sent[1].contains(&word(b, 0)));
        }
    }

    /// Small values, RUN at a time, where four or more of them differ.
    fn run(&mut self, kind: usize, x: &[u64]) {
        for part in x.as_chunks::<RUN>().0 {
            if part[0] != 0 && HashSet::<&u64>::from_iter(part).len() >= 4 {
                self.runs.insert(folded(part.iter().copied()), kind);
                self.sample[kind] = part.to_vec();
            }
        }
    }

    fn rows(&mut self, kind: usize, rows: &[Vec<Fp>]) {
        rows.iter().for_each(|r| self.run(kind, &Vec::from_iter(r.iter().map(|&x| stored(x)))));
    }

    fn look(&self, block: &[u8], step: usize) {
        let (mut found, sent) = (FOUND.get(), SENT.get());
        self.blocks.get(block).into_iter().for_each(|&kind| found[kind] += 1);
        for at in (0..block.len().saturating_sub(7)).step_by(step) {
            if word(block, at) == 0 {
                continue;
            }
            match self.words.get(&word(block, at)) {
                Some(&(kind, public)) if !(sent && public) => found[kind] += 1,
                _ => {}
            }
            if step == 8 && at + 8 * RUN <= block.len() {
                let run = folded((0..RUN).map(|i| word(block, at + 8 * i)));
                self.runs.get(&run).into_iter().for_each(|&kind| found[kind] += 1);
            }
        }
        FOUND.set(found);
    }
}

/// An allocator that looks for the marks in each block that it frees. A block that grows moves. It reads bytes that may
/// be unset, which lies outside the language's rules.
struct Look;

unsafe impl GlobalAlloc for Look {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if ON.try_with(Cell::get) == Ok(true) {
            let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
            record().marks.look(bytes, layout.align().min(8));
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static LOOK: Look = Look;

/// The result of the work, and the kinds of which a block that it freed held a mark.
fn watched<T>(sent: bool, work: impl FnOnce() -> T) -> (T, Vec<&'static str>) {
    record();
    SENT.set(sent);
    ON.set(true);
    let out = work();
    ON.set(false);
    let counts = FOUND.take();
    (out, (0..KINDS.len()).filter(|&kind| counts[kind] > 0).map(|kind| KINDS[kind]).collect())
}

struct Record {
    world: World,
    cap: Vec<u8>,
    marks: Marks,
}

fn coins(w: &World) -> Stream {
    let mut x = Xof::labelled(b"glaze-proof/block-coins");
    x.absorb_string(&w.context);
    x.absorb_string(&w.block_seed);
    x.finish()
}

/// The polynomials of the world's block, or those of a witness on the same random values, and the coins after them.
fn polynomials(su: &Setup, w: &World, witness: Option<&[Vec<Fp>]>) -> (Vec<Vec<Fp>>, Stream) {
    let (l, fr, p, mut c) = (&su.layout, &su.frame, &su.p, coins(w));
    let mut values = vec![vec![Fp::ZERO; p.s]; l.rows];
    for (r, col) in l.leaf_places().into_iter().chain(l.post_places()) {
        values[r][col] = sample_fp(&mut c);
    }
    values[l.key_rows()].clone_from_slice(&key_rows(l, &w.pre.kappa).unwrap());
    let values = witness.unwrap_or(&values);
    let mut polys = Vec::from_iter(values.iter().map(|v| fr.row_poly(v, &sample_fps(&mut c, p.lp))));
    for k in 0..2 * p.rho {
        let mut m = sample_fps(&mut c, if k < p.rho { fr.d1 + 1 } else { fr.dgl + 1 });
        if k >= p.rho {
            let sum = fr.omega.points.iter().fold(Fp::ZERO, |acc, &x| acc + eval(&m, x));
            m[0] -= sum * Fp::new(p.s as u64).inverse();
        }
        polys.push(m);
    }
    (polys, c)
}

fn batch(su: &Setup, w: &World) -> Batch {
    let (polys, mut c) = polynomials(su, w, None);
    pcs::commit(&su.shape, &polys, &mut c, &su.hashers(&w.context))
}

fn nodes(su: &Setup, cap: &[u8]) -> Vec<Digest> {
    let hb = su.p.hash_bytes;
    Vec::from_iter(cap.chunks(hb).map(|b| std::array::from_fn(|i| if i < hb { b[i] } else { 0 })))
}

/// The world's block, formed again from its seed.
fn record() -> &'static Record {
    static RECORD: OnceLock<Record> = OnceLock::new();
    RECORD.get_or_init(|| {
        let w = World::new(Params::level192(), 21);
        let (p, su, st) = (w.p, Setup::new(&w.p), w.statement());
        let (l, sh, h) = (&su.layout, &su.shape, su.hashers(&w.context));
        let proof = prove(&p, &st, &w.pre, w.radius, &w.block_seed, &w.seed).unwrap();
        let (_, cap) = block_commit_with_cap(&p, &w.context, &w.block_seed, &w.pre.kappa).unwrap();
        let mut m = Marks { sent: [windows(&proof, 44), windows(&proof, 64)], ..Marks::default() };
        let mut b = batch(&su, &w);
        assert!(b.root[..p.hash_bytes] == proof[..p.hash_bytes] && b.cap() == nodes(&su, &cap));
        let (places, polys) = (l.leaf_places().len() + l.post_places().len(), polynomials(&su, &w, None).0);
        let own = l.rows * p.lp + polys[l.rows..].iter().map(Vec::len).sum::<usize>();
        let inner = (sh.nu - sh.cols.len()) * sh.lp + sh.nr * sh.queries + sh.test_len();
        let mut c = coins(&w);
        m.values(0, &sample_fps(&mut c, places));
        m.values(1, &sample_fps(&mut c, own + inner));
        let mut salts = vec![0u8; p.salt_bytes << p.log_n];
        c.squeeze(&mut salts);
        m.bytes(7, [&b.root[..]]);
        m.bytes(6, cap.chunks(p.hash_bytes));
        for at in 0..1 << p.log_n {
            let (values, salt, path) = b.open(sh, &[at], &h);
            assert_eq!(salt, salts[at * p.salt_bytes..][..p.salt_bytes]);
            m.values(3, &values[..2]);
            m.bytes(5, path.iter().map(|d| &d[..]));
        }
        m.bytes(4, salts.chunks(p.salt_bytes));
        polys[..l.rows].iter().for_each(|x| m.values(2, x));
        let mut t = Transcript::new(b"glaze-proof/block");
        t.absorb(b"context", &w.context);
        t.absorb(b"root", &b.root[..p.hash_bytes]);
        let gamma = pcs::test_challenge(sh, &mut t.stream(b"degree test"));
        b.set_test(sh, &gamma);
        m.values(8, &gamma.concat());
        m.values(9, &b.test);
        let (all, key) = (witness(l, &st, &w.pre, w.radius).unwrap(), l.key_rows());
        m.rows(11, &all);
        let size = (DEGREE * su.frame.dw + 1).next_power_of_two();
        let mut last = Vec::new();
        for mut x in polynomials(&su, &w, Some(&all)).0.into_iter().take(l.rows) {
            m.values(2, &x);
            x.resize(size, Fp::ZERO);
            ntt(&mut x, Fp::root_of_unity(size));
            m.values(11, &[x[1], x[size - 1]]);
            last.push(x[size - 1]);
        }
        // The sums are V_Omega (Q1 - M1) and X Q2 + c - M2. The last point leaves constraints and products.
        let mut r = Reader::new(&proof);
        r.digest(p.hash_bytes);
        r.fps(sh.test_len() + l.post_places().len());
        for (k, mask) in polys[l.rows..].iter().enumerate() {
            let mut sum = vec![Fp::ZERO; size];
            if k < p.rho {
                for (i, q) in r.fps(mask.len()).into_iter().enumerate() {
                    su.frame.vanish.iter().enumerate().for_each(|(j, &v)| sum[i + j] += (q - mask[i]) * v);
                }
            } else {
                sum = Vec::from_iter(r.fps(mask.len() - 1).into_iter().zip(&mask[1..]).map(|(q, &x)| q - x));
            }
            m.values(12, &sum);
        }
        let sys = system(l, &st);
        for c in &sys.parallel {
            if let Parallel::Digit(row) = *c {
                m.values(12, &[digit_poly(last[row])]);
            }
        }
        sys.pairs.iter().for_each(|&(a, b)| m.values(12, &[last[a] * last[b]]));
        // The digits of one value fill a block of their own.
        for (from, count) in [(l.plan().norm, 8), (l.plan().n1, 8), (l.plan().slack, 10)] {
            let digit = |i| all[l.at(DIGITS, i).0][l.at(DIGITS, i).1].centered() as u64;
            m.sample[13] = Vec::from_iter((from..from + count).map(digit));
            m.blocks.insert(Vec::from_iter(m.sample[13].iter().flat_map(|x| x.to_le_bytes())), 13);
        }
        m.values(11, &[w.pre.e]);
        m.rows(11, &[w.pre.entries().unwrap().to_vec()]);
        for col in 0..p.s {
            m.rows(11, &[KB, FB].map(|x| Vec::from_iter((0..RUN).map(|r| all[l.first[x] + r][col]))));
        }
        let times = |row: &[i64]| row.iter().zip(w.pre.kappa).map(|(&x, k)| x * k as i64).sum::<i64>() as u64;
        m.run(11, &Vec::from_iter(kappa_c(&w.challenge).iter().map(|row| times(&row[..]))));
        let digits = all[l.first[KD]..key.end].concat();
        m.run(10, &Vec::from_iter(digits.iter().map(|x| x.centered() as u64)));
        m.rows(10, &all[key]);
        Record { world: w, cap, marks: m }
    })
}

const NONE: [&str; 0] = [];

#[test]
fn a_copy_of_each_kind_is_found() {
    for kind in 0..KINDS.len() {
        let copy = record().marks.sample[kind].clone();
        assert_eq!(watched(false, || drop(black_box(copy))).1, [KINDS[kind]]);
    }
}

#[test]
fn a_block_and_a_leaf_leave_nothing() {
    let Record { world: w, cap, .. } = record();
    let (digest, found) = watched(false, || block_commit(&w.p, &w.context, &w.block_seed, &w.pre.kappa));
    assert_eq!((digest, found), (Ok(w.block), NONE.to_vec()));
    let (both, found) =
        watched(false, || block_commit_with_cap(&w.p, &w.context, &w.block_seed, &w.pre.kappa));
    assert_eq!((both, found), (Ok((w.block, cap.clone())), NONE.to_vec()));
    let (values, found) = watched(false, || leaf(&w.p, &w.context, &w.block_seed, &w.pre));
    assert_eq!((values, found), (Ok(w.opened.clone()), NONE.to_vec()));
}

#[test]
fn a_proof_leaves_only_what_it_sends() {
    let Record { world: w, cap, .. } = record();
    let st = w.statement();
    let (whole, found) = watched(true, || prove(&w.p, &st, &w.pre, w.radius, &w.block_seed, &w.seed));
    assert_eq!(found, NONE);
    let capped = watched(true, || prove_with_cap(&w.p, &st, &w.pre, w.radius, &w.block_seed, &w.seed, cap));
    assert_eq!((whole.is_ok(), capped), (true, (whole, NONE.to_vec())));
}

#[test]
fn a_refused_proof_leaves_nothing() {
    let Record { world: w, cap, .. } = record();
    let mut opened = w.opened.clone();
    opened[5] += Fp::ONE;
    for case in 0..5 {
        let (mut st, mut pre, mut radius) = (w.statement(), w.pre.clone(), w.radius);
        let due = match case {
            0 => (st.opened = &opened, Fail::Leaf).1,
            1 => (st.links[3] += Fp::ONE, Fail::Leaf).1,
            2 => (pre.kappa[127] = 1 << 20, Fail::Unfit(Unfit::Range)).1,
            3 => (radius = 0, Fail::Unfit(Unfit::Shell)).1,
            _ => (st.sent += Fp::new(1 << 40), Fail::Unfit(Unfit::Slack)).1,
        };
        let whole = watched(false, || prove(&w.p, &st, &pre, radius, &w.block_seed, &w.seed));
        assert_eq!(whole, (Err(due), NONE.to_vec()), "{case}");
        let capped = watched(false, || prove_with_cap(&w.p, &st, &pre, radius, &w.block_seed, &w.seed, cap));
        assert_eq!(capped, (Err(due), NONE.to_vec()), "{case}, with the cap");
    }
}

#[test]
fn the_entries_fixed_before_the_toss_are_wiped() {
    let Record { world: w, .. } = record();
    let mut pre = w.pre.clone();
    (pre.index, pre.index_top) = (1, 1);
    pre.zeroize();
    assert_eq!((pre.a, pre.kappa, pre.index, pre.index_top), ([0; 257], [0; 128], 0, 0));
    assert_eq!((pre.e, pre.mu), (Fp::ZERO, [Fp::ZERO; 4]));
    let boxed = Box::new(w.pre.clone());
    assert_eq!(watched(false, || drop(black_box(boxed))).1, NONE);
}

#[test]
fn trees_and_batches_leave_nothing() {
    let Record { world: w, cap, .. } = record();
    let su = Setup::new(&w.p);
    let h = su.hashers(&w.context);
    let whole = Box::new(batch(&su, w));
    assert_eq!(watched(false, || whole.open(&su.shape, &[3, 700], &h)).1, NONE);
    assert_eq!(watched(false, || drop(black_box(whole))).1, NONE);
    for short in [0, 1] {
        let ((polys, mut c), mut kept) = (polynomials(&su, w, None), nodes(&su, cap));
        kept.truncate(kept.len() - short);
        let again = || pcs::commit_from_cap(&su.shape, &polys, &mut c, &h, kept).map(Box::new).is_some();
        assert_eq!(watched(false, again), (short == 0, NONE.to_vec()));
    }
    // The list of leaves has room in which a node was left.
    let mut leaves = nodes(&su, cap);
    leaves.truncate(leaves.len() / 2);
    assert_eq!(watched(false, || drop(Tree::build(leaves, &h.node))).1, NONE);
}

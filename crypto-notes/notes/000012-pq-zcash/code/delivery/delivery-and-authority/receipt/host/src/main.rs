//! The receipt of B.2: its circuit, the responder's prover, and the data that the device's verifier needs.
//! receipt tables : shape, keys and glue matrices as text.   receipt prove N : N lines of public words and proof.
//! receipt test : counts and false receipts.   receipt spoil : proofs that fail one test of the verifier. Keys and paths come from a fixed seed.
use base::{andc, bit, bits, bytes, failed, set_hints, without, hk_in, prf33, prf33_in, val, Dg, Rng, A, Z};
use prover::circuit::*;
use prover::{field::kinv, prove::{prove_dbg, Dbg}};
use reference::verify::{Hints, Keys, Options};
use std::collections::BTreeMap;
use wirecheck::{analyse, Def, Row};
use values::{gadget::*, suite::*, value::public};

const SHAPE: &str = "6,25,1,1,8,1,472,5,12,30,16@71";
const ID: u64 = 40;
const REG: Dg = [1, 2, 3, 4]; // stands for the digest of the registry
const LOW: u64 = 0xffff_ffff;

/// public: cK, hc, a, g, nu (2 words), km with tau (2 words), branch with h, y
#[derive(Clone, Default)]
struct Receipt { public: [u64; 22], kb: Dg, us: Dg, mask: Mask, j: [u64; 2], path: [Dg; 11], /** for forgeries: both children at one level */ raw: Option<(usize, [Dg; 2])>, sim: Option<Simulated> }

fn climb(kb: &Dg, at: u64, path: &[Dg]) -> Dg { path.iter().enumerate().fold(kh("dl", kb), |x, (i, s)| kh("dt", &children(x, *s, at >> i).concat())) }
fn children(x: Dg, s: Dg, bit: u64) -> [Dg; 2] { if bit & 1 == 1 { [s, x] } else { [x, s] } }
impl Receipt {
    fn at(&self) -> u64 { self.public[21] | self.j[0] << 9 | self.j[1] << 10 }
    fn message(&self) -> Dg { kh("dk", &[&climb(&self.kb, self.at(), &self.path)[..], &self.public[4..8], &self.us].concat()) }
    /// Sets nu, km and tau from the keys.
    fn tags(&mut self) {
        let (x, kb) = (&mut self.public, &self.kb);
        let (nu, tau, p, q) = (prf33(kb, &x[8..12], 0, 4), prf33(kb, &[x[12], x[20], 0, 0], 1, 4), prf33(kb, &x[12..16], 2, 4), prf33(&self.us, &x[12..16], 3, 4));
        x[16..20].copy_from_slice(&[nu[0], nu[1], p[0] ^ q[0], (p[1] ^ q[1]) & LOW | tau[0] << 32]);
    }
}
fn sample(r: &mut Rng) -> Receipt {
    let (kb, us, hc, a, g, j, y) = (r.dg(), r.dg(), r.dg(), r.dg(), r.dg(), r.below(4), r.below(512));
    let (path, mask): ([Dg; 11], Mask) = (std::array::from_fn(|_| r.dg()), [r.dg(), r.dg(), r.dg()].concat().try_into().unwrap());
    let public = [&[0; 4][..], &hc, &a, &g, &[0; 4], &[r.dg()[0], y]].concat().try_into().unwrap();
    let mut w = Receipt { public, kb, us, mask, j: [j & 1, j >> 1], path, raw: None, sim: None };
    let ck = Suite::Sealed.com("dk", &w.message(), &mask);
    w.public[..4].copy_from_slice(&ck);
    w.tags();
    w
}
fn circuit(c: &mut Cx, w: &Receipt) -> Dg {
    let (x, digest) = hk_in(c, "rc", &[A::N(&w.public)]);
    let (kb, mut cur) = hk_in(c, "dl", &[A::N(&w.kb)]);
    let mut at = bits(c, ["y.bit", "y.sum"], &x[21], 0, 9);
    at.extend([bit(c, "j.bit", w.j[0]), bit(c, "j.bit", w.j[1])]);
    for (l, (b, s)) in at.iter().zip(&w.path).enumerate() { cur = node(c, "dt", &cur, b, s, w.raw.filter(|x| x.0 == l).map(|x| x.1)); }
    let (m, h) = hk_in(c, "dk", &[A::W(&cur), A::W(&x[4..8]), A::N(&w.us)]);
    let ck = com_in(c, Suite::Sealed, "dk", "ck.message", &h, A::N(&w.mask));
    equal(c, "ck", &ck, &x[..4]);
    let nu = prf33_in(c, &kb, &x[8..12], 0, 4);
    equal(c, "nu", &nu[..2], &x[16..18]);
    let tau = prf33_in(c, &kb, &[x[12].clone(), x[20].clone(), Kv::default(), Kv::default()], 1, 4);
    let (p, q) = (prf33_in(c, &kb, &x[12..16], 2, 4), prf33_in(c, &m[8..12], &x[12..16], 3, 4));
    let (low, tau) = (andc(c, &p[1].xor(&q[1]), LOW), andc(c, &tau[0], LOW));
    equal(c, "km", &[p[0].xor(&q[0]), low.xor(&tau.scale(1 << 32))], &x[18..20]);
    let root = trapdoor(c, &digest, w.sim.as_ref(), &Z);
    publish_flat(c, ID, &REG, &root);
    val(&root)
}
/// False receipts for the address of w, each with the one check that stops it, its hints and the statement that it claims.
fn forgeries(w: &Receipt, r: &mut Rng) -> Vec<(&'static str, &'static str, Receipt, Vec<(&'static str, Vec<u64>)>, [u64; 22])> {
    let mut all = vec![];
    let mut add = |what, check, v: Receipt, hints, claim: Option<[u64; 22]>| { let x = claim.unwrap_or(v.public); all.push((what, check, v, hints, x)) };
    for (what, check, i, d) in [("another cK", "ck", 3, 1), ("another nu", "nu", 17, 1), ("another km", "km", 18, 1), ("another km, last word", "km", 19, 1 << 31), ("another tau", "km", 19, 1 << 63)] {
        let mut v = w.clone();
        v.public[i] ^= d;
        add(what, check, v, vec![], None);
    }
    let (y, free) = (w.public[21], kinv(5)); // this value in place of a bit ties neither child to the path
    let mut v = w.clone();
    v.public[21] ^= 2;
    add("the key of another month", "y.sum", v, vec![("y.sum", (0..9).map(|i| y >> i & 1).collect())], None);
    let mut stranger = Receipt { kb: r.dg(), ..w.clone() };
    stranger.tags();
    assert!(y & 5 == 1);
    let digits = (0..9).map(|i| if i == 0 || i == 2 { free } else { y >> i & 1 }).collect();
    add("a key outside the tree, by the month's digits", "y.bit", Receipt { raw: Some((0, children(kh("dl", &w.kb), w.path[0], 1))), ..stranger.clone() }, vec![("y.sum", digits)], None);
    let top = children(climb(&w.kb, w.at(), &w.path[..10]), w.path[10], w.j[1]);
    add("a key outside the tree, by the tree's digits", "j.bit", Receipt { j: [w.j[0], free], raw: Some((10, top)), ..stranger.clone() }, vec![], None);
    add("a key outside the tree, by opening cK to another message", "com.tie", stranger.clone(), vec![("ck.message", w.message().to_vec())], None);
    let sim = Some(Simulated { preimage: [0; 8], root: kh("rc", &stranger.public) });
    add("another statement's digest", "td.root", Receipt { sim, ..w.clone() }, vec![("td.bit", vec![0])], Some(stranger.public));
    add("the same, by the trapdoor without a preimage", "td.preimage", Receipt { sim, ..w.clone() }, vec![], Some(stranger.public));
    all
}
fn run(mode: Mode, w: &Receipt) -> Cx { let mut c = Cx::new(mode, &Shape::parse(SHAPE)); c.id = ID; circuit(&mut c, w); c }
/// The words that the rows leave to the prover, by the static checker of the cell prototype. The four rows of com.tie
/// define one word and check three, so the inputs are 22 public, 4 + 88 for the path, 4 + 15 for cK, 8 and 4 for the statement.
fn free_words(ci: &Circuit) -> BTreeMap<&'static str, usize> {
    ORDER.set(Some(vec![]));
    run(Mode::Setup, &Receipt::default()).finish();
    let order = ORDER.take().unwrap();
    assert!(ci.rep.iter().all(|m| m.ptr.is_empty()) && ci.top[S_DC].ptr.is_empty());
    let row = |s: usize, i: usize| ci.top[s].row(i).iter().map(|e| (e.0, e.1 .0)).collect();
    let products = (0..ci.top[0].ptr.len()).map(|i| Row { p: vec![(row(0, i), row(1, i))], c: row(2, i) });
    let rows = products.chain((0..ci.top[3].ptr.len()).map(|i| Row { p: vec![], c: row(3, i) })).collect();
    let p = analyse(rows, &order, ci.sh.one(), ci.sh.zb() as u32, ci.sh.cap() as u32, 256);
    assert!(p.err.is_empty(), "{:?}", p.err);
    let mut n = BTreeMap::new();
    for &c in order.iter().filter(|c| p.def[**c as usize] == Def::Free) {
        *n.entry(match c & 255 { 166 | 167 => "control", 168..=175 => "hash input", 176..=179 => "key", _ if p.boo[c as usize] => "bit", _ => "other" }).or_default() += 1;
    }
    n
}
fn hex(w: &[u64]) -> String { bytes(w).iter().map(|b| format!("{b:02x}")).collect() }

fn main() {
    let arg: Vec<String> = std::env::args().collect();
    if !matches!((arg.get(1).map_or("", |x| x), arg.len()), ("tables" | "test" | "spoil", 2) | ("prove", 3)) { eprintln!("usage: receipt tables | prove N | test | spoil"); std::process::exit(2) }
    let c = run(Mode::Setup, &Receipt::default());
    let calls = c.n.hash;
    let ci = c.finish().1.unwrap();
    let (sh, m) = (proving::bridge::shape(&ci), proving::bridge::matrices(&ci));
    let keys = Keys::cell(sh.dom, 0, ci.vk);
    let prove = |w: &Receipt, r: &mut Rng| prover::prove::prove(&ci, &ci.vk, run(Mode::Witness, w).finish().0, &r.dg(), false);
    let accepts = |x: &[u64; 22], p: &[u64]| { let y = public(ID, &REG, &kh("rc", x)); (prover::verify::verify(&ci, &y, p).0, reference::verify::verify(&sh, keys, y[1..].try_into().unwrap(), p, &m)) };
    let mut r = Rng::new(1);
    match arg[1].as_str() {
        "tables" => {
            println!("{SHAPE} {ID}\n{} {} {}\n{} {} {}", hex(&keys.tree), hex(&keys.transcript), hex(&keys.start), hex(&REG), hex(&base::kdom("rc")), hex(&base::kdom("agg")));
            for e in &m.glue { println!("{} {} {} {}", e.matrix, e.row, e.column, hex(&e.coefficient.0)); }
        }
        "prove" => for _ in 0..arg[2].parse().unwrap() { let w = sample(&mut r); println!("{} {}", hex(&w.public), hex(&prove(&w, &mut r).unwrap())); },
        "spoil" => {
            let w = sample(&mut r);
            let check = |w: &Receipt, p: &[u64]| reference::verify::run(&sh, keys, public(ID, &REG, &kh("rc", &w.public))[1..].try_into().unwrap(), p, Hints::Summed(&m), &Options::default());
            let dbg = |w: &Receipt, replay: Vec<u64>| prove_dbg(&ci, &ci.vk, run(Mode::Witness, w).finish().0, &[1; 4], false, &mut Dbg { replay, force: true, ..Default::default() }).unwrap();
            let honest = dbg(&w, vec![]);
            let open = check(&w, &honest).absorbed.windows(2).find(|a| a[0].1 < a[1].0).unwrap()[0].1; // the columns start here, after the nonce
            let mut prefix = honest[..open].to_vec();
            prefix[open - 1] += 1;
            let mut unground = dbg(&w, prefix.clone());
            unground[open - 1] = prefix[open - 1];
            let mut sibling = honest.clone();
            sibling[open + sh.rows + 11] ^= 1;
            let mut untrue = w.clone();
            untrue.public[18] ^= 1;
            for (name, v, p) in [("grinding", &w, unground), ("roots", &w, sibling), ("closing", &untrue, dbg(&untrue, vec![]))] {
                assert!(accepts(&v.public, &p) == (false, false) && check(v, &p).accepts_without(&[name]), "{name}");
                println!("{name} {}{}", hex(&v.public), hex(&p));
            }
        }
        _ => {
            let w = sample(&mut r);
            let p = prove(&w, &mut r).unwrap();
            println!("shape {SHAPE}: {:.1} bits, conditions broken {:?}; {calls} hash calls, {} glue entries, proof {} bytes, accepted by both verifiers {:?}", ci.sh.bits(), sh.violations(), m.glue.len(), 8 * p.len(), accepts(&w.public, &p));
            let (mut refused, mut named) = (0, vec![]);
            for i in 0..22 {
                let mut v = w.clone();
                v.public[i] ^= 1 << (i * 7 % 9);
                refused += (accepts(&v.public, &p) == (false, false)) as usize;
                failed();
                let mut c = Cx::native();
                circuit(&mut c, &v);
                named.extend(failed());
            }
            println!("one public word changed: the old proof is refused {refused} times of 22; the old witness breaks {named:?}");
            println!("words that no row defines: {:?}", free_words(&ci));
            let w = std::iter::repeat_with(|| sample(&mut r)).find(|w| w.public[21] & 5 == 1).unwrap();
            for (what, check, v, hints, claim) in forgeries(&w, &mut r) {
                set_hints(hints);
                let passes = || { // a proof on the rows as compiled, whatever the witness breaks
                    let ci = run(Mode::Setup, &Receipt::default()).finish().1.unwrap();
                    let p = prove_dbg(&ci, &ci.vk, run(Mode::Witness, &v).finish().0, &[1; 4], false, &mut Dbg { force: true, ..Default::default() });
                    p.is_some_and(|p| prover::verify::verify(&ci, &public(ID, &REG, &kh("rc", &claim)), &p).0)
                };
                let verdicts = (passes(), without(&[check], passes));
                set_hints(vec![]);
                println!("{what}: accepted {}, and without {check} {}", verdicts.0, verdicts.1);
                assert!(verdicts == (false, true));
            }
        }
    }
}

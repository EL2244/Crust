//! sync_search [TRIALS]: change words of honest witnesses of flat, mg and tail, and look for a false fact.
//! First single words, then several fields together; then the second search again with each check deleted.
use base::{without, Rng}; use circuits::{registry::*, sync::{cache::Note, sim::*, *}}; use facts::{epoch::*, tree::Tree, values::*, *}; use prover::field::*; use rayon::prelude::*;
struct Case { id: usize, roots: Vec<Dg>, w: SyncWit, /** true facts under the last child */ facts: Vec<State>, tree: Tree }
fn words(w: &mut SyncWit, f: &mut dyn FnMut(&mut u64)) {
    fn path(p: &mut Path, f: &mut dyn FnMut(&mut u64)) { for (s, d) in p { let mut b = *s as u64; f(&mut b); *s = b & 1 == 1; d.iter_mut().for_each(&mut *f); } }
    fn state(s: &mut State, f: &mut dyn FnMut(&mut u64)) { [&mut s.ns, &mut s.a, &mut s.te].into_iter().chain(&mut s.lambda).chain(&mut s.k).chain(&mut s.t0).chain(&mut s.t).for_each(f) }
    fn gap(e: &mut Exclusion, f: &mut dyn FnMut(&mut u64)) { e.lo.iter_mut().chain(&mut e.hi).for_each(&mut *f); path(&mut e.path, f) }
    f(&mut w.keep);
    for l in &mut w.lanes { state(&mut l.start, f); [&mut l.load.0, &mut l.open, &mut l.export, &mut l.init.on, &mut l.absorb.on].into_iter().for_each(&mut *f); path(&mut l.load.1, f);
        let b = &mut l.init.birth; l.init.cm.iter_mut().chain(&mut b.prev).chain(&mut b.suffix.0).for_each(&mut *f); let mut x = b.whole as u64; f(&mut x); b.whole = x & 1 == 1;
        for p in [&mut b.ones, &mut b.at, &mut b.suffix.1, &mut l.absorb.path] { path(p, f); } gap(&mut b.gap, f); state(&mut l.absorb.ns, f);
        for r in &mut l.reads { f(&mut r.on); gap(&mut r.gap, f); } } }
const N: u64 = 10;
fn near(w: &World, j: u64, x: &Dg, d: usize) -> Exclusion { let s = &w.epochs[(j % N) as usize].s; s.gap((s.ys.partition_point(|y| less(y, x)).max(1) - 1 + d).min(s.len())) }
fn main() { let trials: usize = std::env::args().nth(1).map_or(20000, |x| x.parse().unwrap()); let p = Params { dg: 14, tier: 7, un: 4, sx: 3, ..Params::SMALL }; let mut w = World::new(&p, 3, 1);
    // two notes an epoch; note i is spent i mod 5 epochs after its birth, or never
    let mut notes: Vec<Note> = vec![]; let spent = |i: usize, n: &Note| if i % 5 == 4 { N } else { N.min(n.e0 + i as u64 % 5) };
    for j in 0..N { let new = [w.note(1), w.note(2)]; let first: Vec<Dg> = new.iter().map(|n| n.cm).collect(); notes.extend(new);
        let nfs: Vec<Dg> = notes.iter().enumerate().filter(|(i, n)| spent(*i, n) == j).map(|x| x.1.nf(j)).collect(); w.close(&[first, nfs].concat(), &[]); }
    let ghosts: Vec<Note> = notes.iter().flat_map(|n| [Note { e0: n.e0.wrapping_sub(1) % N, ..n.clone() }, Note { cm: Z, ..n.clone() }, Note { cm: [n.e0 + 1; 4], ..n.clone() }]).collect(); for g in &ghosts { w.opened.insert(g.lambda(), (g.cm, g.e0)); }
    let ns = |n: &Note, a: u64, te: u64| State { ns: 1, a, te, lambda: n.lambda(), k: n.k, t0: w.before(a), t: w.before(te) };
    let reads = |n: &Note, a: u64, b: u64| -> Vec<Read> { (a..b).map(|j| Read { on: 1, gap: near(&w, j, &n.nf(j), 0) }).collect() }; let mut cases = vec![]; let d = Lane::default;
    for (i, n) in notes.iter().enumerate() { let (a, end) = (n.e0 + 1, spent(i, n)); if end < a { continue; } let mid = (a + end) / 2; let one = |l: Lane| SyncWit { lanes: vec![Lane { export: 1, ..l }], keep: 0 };
        let later = |j: u64| ns(n, j.min(N), N); let facts = vec![ns(n, mid, end), ns(n, a, mid), later(end + 1), State { ns: 0, a: n.e0, t0: Z, ..ns(n, a, end) }, ns(&notes[4], 3, 7), ns(&notes[9], 5, N)];
        let tree = Tree::packed(&facts.iter().map(|f| Tree::leaf(f.fact())).collect::<Vec<_>>()); let absorb = |s: State| Absorb { on: 1, ns: s, path: tree.find(&s.fact()).unwrap() };
        let mut add = |id, roots, w| cases.push(Case { id, roots, w, facts: facts.clone(), tree: tree.clone() });
        add(FLAT, vec![], one(Lane { start: ns(n, a, a), open: 1, reads: reads(n, a, end.min(a + 4)), ..d() }));
        add(MG, vec![tree.root; 2], one(Lane { start: facts[1], load: (1, tree.find(&facts[1].fact()).unwrap()), absorb: absorb(facts[0]), ..d() }));
        add(MG, vec![tree.root; 2], one(Lane { start: ns(n, mid, mid), open: 1, absorb: absorb(facts[0]), ..d() }));
        let init = Init { on: 1, cm: n.cm, birth: w.epochs[n.e0 as usize].birth(&p, &n.cm, &n.nf(n.e0), false).unwrap() };
        add(TAIL, vec![tree.root], SyncWit { keep: 1, ..one(Lane { start: State { ns: 0, a: n.e0, t0: Z, ..ns(n, a, a) }, init, absorb: absorb(facts[1]), reads: reads(n, mid, end.min(mid + 3)), ..d() }) }); }
    assert!(cases.iter().all(|c| w.judge(c.id, &c.roots, &c.w) == Some(true))); println!("cases\t{}", cases.len());
    let (mut runs, mut kept, mut bad) = (0, 0, 0);
    for c in &cases { let mut n = 0; words(&mut c.w.clone(), &mut |_| n += 1); for i in 0..n { for delta in [1, 2, 1 << 63] { let (mut x, mut k) = (c.w.clone(), 0); words(&mut x, &mut |v| { if k == i { *v ^= delta; } k += 1; });
        runs += 1; match w.judge(c.id, &c.roots, &x) { Some(true) => kept += 1, Some(false) => bad += 1, None => () } } } }
    println!("single.runs\t{runs}\nsingle.accepted.true\t{kept}\nsingle.accepted.false\t{bad}");
    let search = |trials: usize| { let mut r = Rng::new(7); (0..trials).position(|_| { let c = &cases[r.below(cases.len() as u64) as usize]; let mut x = c.w.clone(); let l = &mut x.lanes[0];
        for _ in 0..1 + r.below(3) { let (j, link) = (r.below(N + 1), if r.below(4) == 0 { r.dg() } else { w.before(r.below(N + 1)) }); let s = &mut l.start;
            match r.below(17) { 0 => s.a = j, 1 => s.te = j, 2 => { (s.a, s.te) = (j, j) } 3 => s.ns ^= 1, 4 => s.t0 = link, 5 => s.t = link, 6 => { (s.t0, s.t) = (link, link) } 7 => { (s.te, s.t) = (j, w.before(j)) }
                8 => { let n = if r.below(2) == 0 { &notes[r.below(notes.len() as u64) as usize] } else { &ghosts[r.below(ghosts.len() as u64) as usize] }; (s.lambda, s.k) = (n.lambda(), n.k); if c.id == TAIL { s.a = n.e0; } }
                9 => { let v = r.below(4); *[&mut l.load.0, &mut l.open, &mut l.export, &mut l.init.on, &mut l.absorb.on, &mut x.keep][r.below(6) as usize] = v }
                10 => if let Some(f) = c.facts.get(r.below(6) as usize) { l.absorb = Absorb { on: 1, ns: State { t0: if f.ns == 0 { s.t } else { f.t0 }, ..*f }, path: c.tree.find(&f.fact()).unwrap() } }
                11 => { let v = 1 + r.below(6) / 4; l.reads.push(Read { on: v, ..Default::default() }) }
                12 => { let v = kmul(s.a << 8 ^ j << 32, kinv(1 << 8 ^ 1 << 32)); (s.a, s.te, s.t0, s.t) = (v, v, w.before(j), w.before(j)) }
                13 => { let n = &notes[r.below(notes.len() as u64) as usize]; let e = &w.epochs[n.e0 as usize]; l.init = Init { on: 1, cm: n.cm, birth: e.birth(&p, &n.cm, &[1; 4], true).unwrap() };
                    if r.below(2) == 0 { *s = State { ns: 0, a: n.e0, t0: Z, ..ns(n, n.e0 + 1, n.e0 + 1) }; l.absorb.on = 0; l.reads.clear(); } }
                14 => { s.a = s.a.wrapping_sub(1) % N; s.lambda = lambda(&l.init.cm, s.a) }
                15 => if let Some(f) = c.facts.get(3) { *s = State { ns: 1, te: f.a, t0: link, t: link, ..*f }; (l.load.0, l.open) = (0, 1); l.absorb = Absorb { on: 1, ns: State { t0: link, ..*f }, path: c.tree.find(&f.fact()).unwrap() } }
                _ => { let e = j % N; let n = Note { cm: Z, e0: e, ..notes[2 * e as usize].clone() }; let mut b = w.epochs[e as usize].birth(&p, &notes[2 * e as usize].cm, &[1; 4], true).unwrap();
                    b.at = [(0..p.tier).map(|l| (false, empty_nt()[l])).collect(), w.epochs[e as usize].r.slot_path(99)].concat(); l.init = Init { on: 1, cm: Z, birth: b }; *s = State { ns: 0, a: e, t0: Z, ..ns(&n, e + 1, e + 1) }; l.absorb.on = 0; l.reads.clear(); } } }
        // fit the paths to the new values, as well as the chain allows
        let (s, side) = (l.start, (r.below(3) == 0) as usize); let mut te = if l.absorb.on == 1 { l.absorb.ns.te } else { s.te };
        for q in &mut l.reads { q.gap = near(&w, te, &nf(&s.lambda, &s.k, te), side); te = te.wrapping_add(1); }
        if let (TAIL, Some(e)) = (c.id, w.epochs.iter().position(|e| e.prev == l.init.birth.prev)) { let (x, t, b) = (nf(&s.lambda, &s.k, s.a), &w.epochs[e], &mut l.init.birth);
            match r.below(4) { 0 => { let u = r.below(8) as usize; if let Some(g) = t.suffix[u].exclusion(&x) { (b.whole, b.suffix, b.gap) = (false, (t.suffix[u].root(), suffix_path(t.suffix.iter().map(|t| t.root()).collect(), u)), g); } }
                1 => b.gap = near(&w, e as u64 + 1, &x, 0), _ => { (b.whole, b.gap) = (true, near(&w, e as u64, &x, side)) } } }
        w.judge(c.id, &c.roots, &x) == Some(false) }) };
    println!("several.runs\t{}\nseveral.accepted.false\t{}", 10 * trials, search(10 * trials).is_some() as u8);
    let names: Vec<_> = base::seen().into_iter().filter(|n| !n.starts_with("list.")).collect(); let found: Vec<_> = names.par_iter().map(|n| (n, without(&[n], || search(trials)))).collect();
    for (n, f) in &found { println!("deleted.{n}\t{}", f.map_or("missed".into(), |i| format!("{}", i + 1))); }
    println!("deleted.checks\t{}\ndeleted.found\t{}", found.len(), found.iter().filter(|x| x.1.is_some()).count()); }

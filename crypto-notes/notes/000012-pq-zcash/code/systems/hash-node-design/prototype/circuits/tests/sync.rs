use base::{set_hints, without};
use circuits::{registry::*, sync::{cache::*, service::*, sieve::*, sim::*, *}};
use facts::{epoch::*, values::*, *}; use prover::field::*; use step::{Coins, Registry, System};

const P: Params = Params { lg_e: 12, g: 128, dg: 14, tier: 7, un: 4, sx: 0 };
fn registry(p: Params, system: System) -> Registry { let cf = Config { p, shapes: Shapes::TEST, system, cyclic: false, tower: false }; from_table(&cf, entries(&cf)) }

#[test] fn sieve_finds_every_path() { for (sx, sw, seed) in [(0, 0, 1), (0, 3, 2), (3, 2, 3), (6, 4, 4), (0, 6, 5)] { let p = Params { sx, ..P }; let mut w = World::new(&p, sw, seed); w.fill = (90, 40);
    let old: Vec<Dg> = (0..5).map(|_| w.rng.dg()).collect(); let new: Vec<(Dg, Dg)> = (0..39).map(|_| (w.rng.dg(), w.rng.dg())).collect();
    w.close(&new.iter().map(|x| x.0).collect::<Vec<_>>(), &[old[0], new[7].1]); let e = &w.epochs[0]; let read = || { let mut r = Reader::new(&p, sw, 8, [7; 4]); for x in &old { assert!(r.watch(*x)); }
        for (s, v) in &e.r.blocks { r.feed(*s, v, &v.iter().enumerate().filter_map(|(i, x)| Some((i, new.iter().find(|n| n.0 == *x)?.1))).collect::<Vec<_>>()); } r };
    assert!(sx == 0 || read().peak < e.r.len() / 3); let (a, b) = read().close(&e.lists(), &Z, &e.t).unwrap();
    assert!(a.len() == 5 && a.iter().all(|x| x.1 == e.s.exclusion(&x.0)) && b.len() == 39 && b.iter().zip(&new).all(|(x, n)| x.1 == e.birth(&p, &n.0, &n.1, false)) && b[7].1.is_none());
    for i in [0, e.lists().len() - 1] { let mut l = e.lists(); l[i][0][0] ^= 1; assert!(read().close(&l, &Z, &e.t).is_none()); l = e.lists(); l[i].push(empty_gn()[sw]); assert!(read().close(&l, &Z, &e.t).is_none()); } } }
/// A sub-period that starts before the epoch does: slots 128 to 255 at sx = 6, of which those from 191 lie in the epoch.
#[test] fn births_in_a_sub_period_that_spans_the_start() { let p = Params { sx: 6, ..P }; let (mut g, mut r, mut rd) = (base::Rng::new(1), AppendTree::new(&p), Reader::new(&p, 2, 8, [7; 4])); let (old, mut new) = (g.dg(), vec![]); rd.watch(old);
    for s in [70, 130, 150, 200, 250, 300] { let (v, nf): (Vec<Dg>, Dg) = ((0..20).map(|_| g.dg()).collect(), g.dg()); r.push(s, &v); rd.feed(s, &v, &[(3, nf)]); new.push((v[3], nf)); }
    let e = Closed::new(&p, 2, r, Z).unwrap(); let (a, b) = rd.close(&e.lists(), &Z, &e.t).unwrap();
    assert!(a[0].1 == e.s.exclusion(&old) && b.iter().zip(&new).all(|(x, n)| x.1.is_some() && x.1 == e.birth(&p, &n.0, &n.1, false))); }
/// The host's own tests: a list of another tree, a path for a spent note, and a birth that was never recorded.
#[test] fn attacks_on_the_host() { let s = scene(0); let (e, o) = (&s.w.epochs[5], &s.w.epochs[6]); let refused = |n: &str, f: &dyn Fn() -> bool| assert!(!f() && without(&[n], f), "{n}");
    refused("list.link", &|| accept(&P, 3, &o.lists(), &[o.s.len()], &e.r.root(), &e.prev, &e.t).is_some());
    let mut h = Paths::new(&P, 0, Z); while h.end < 5 { assert!(s.w.serve(&mut h, &[s.b.clone()])); }
    refused("paths.old", &|| h.clone().take(e.t, &[(s.b.lambda(), s.gap(5, &s.b.nf(5), 0))].into(), vec![]));
    let mut h = Paths::new(&P, 1, s.w.before(1)); let ghost = Note { cm: [7; 4], birth: s.init(&s.a).birth, ..s.a.clone() }; refused("paths.born", &|| h.clone().take(s.w.before(2), &Default::default(), vec![ghost.clone()]));
    assert!(s.w.serve(&mut h, &[s.a.clone()])); }
/// In a full list the root does not depend on aux, so a server could choose the suffix lists.
#[test] fn a_full_list_is_refused() { let p = Params { sx: 3, dg: 8, ..P }; let mut w = World::new(&p, 4, 1); w.close(&[], &[]); let e = &w.epochs[0]; let mut l = e.lists(); let n: Vec<usize> = [&e.s].into_iter().chain(&e.suffix).map(|t| t.len()).collect();
    l[0].resize(15, empty_gn()[4]); l[0].push(climb("gn", &gap_leaf(&MAX_DIGEST, &e.s.top.aux), &e.s.top.ones()[..4].to_vec())); l[2][0] = [9; 4]; let go = || accept(&p, 4, &l, &n, &e.r.root(), &Z, &e.t).is_some();
    assert!(!go() && !without(&["list.length"], go) && without(&["list.length", "list.short"], go)); }

#[test] fn due_is_that_of_the_script() { for (un, y1, y10) in [(13, [111, 127], [1263, 1279]), (10, [159, 175], [1631, 1647])] { let per = 365.25 * 86400. / (4096. * 75.);
    for (y, want) in [(1., y1), (10., y10)] { let low = (y * per / un as f64) as u64; assert_eq!([due(un, 8, 0, 0, low * un), due(un, 8, 0, 0, (low + 1) * un)], want); }
    let mut v: Vec<u64> = (0..(20. * per / un as f64) as u64).map(|n| due(un, 8, 0, n * un, (n + 1) * un)).collect(); v.sort(); assert_eq!((v[v.len() / 2], v[v.len() - 1]), (23, 71)); } }

/// Under floods of gifts a running host, a failing host and a restored clone make the same notes ready, in due steps a session.
#[test] fn floods() { let r = registry(P, System::StandIn); let un = P.un as u64;
    for (seed, m, start) in [(1, 1, 0), (2, 2, 5), (3, 8, 3)] { let mut w = World::new(&P, 3, seed); let mut pv = Prover::new(&r, Coins::default()); let fixed = pv.fixed().unwrap();
        for _ in 0..start { w.close(&[], &[]); } let mut h = Paths::new(&P, start, w.before(start)); let (mut run, mut bad) = (Cache::new(m, true, start), Cache::new(m, true, start)); let mut worst = (0, 0);
        for session in 0..30 { for _ in 0..1 + w.rng.below(7) { let n = if w.rng.below(6) == 0 { 20 } else { w.rng.below(3) }; let new: Vec<Note> = (0..n).map(|_| { let v = w.rng.below(5); w.note(v) }).collect();
                let spend: Vec<Dg> = h.notes.keys().filter(|_| w.rng.below(9) == 0).copied().collect(); let nfs: Vec<Dg> = spend.iter().map(|l| h.notes[l].nf(h.end)).collect();
                w.close(&new.iter().map(|n| n.cm).collect::<Vec<_>>(), &nfs); if !spend.is_empty() { assert!(!w.serve(&mut h.clone(), &new)); } for l in &spend { h.spent(l); } assert!(w.serve(&mut h, &new)); }
            let (a, n) = (run.settled, pv.log.len()); assert!(run.session(&mut pv, &h)); assert_eq!((pv.log.len() - n) as u64, due(un, m as u64, start, a, h.end)); assert!(due(un, m as u64, start, a, h.end) <= due(un, m as u64, 0, a, h.end));
            if session % 3 < 2 { pv.fail_in = Some(w.rng.below(4) as usize); bad.session(&mut pv, &h); pv.fail_in = None; continue; } assert!(bad.session(&mut pv, &h));
            let n = pv.log.len(); let mut clone = Cache::rebuild(m, true, &mut pv, &h).unwrap(); assert_eq!((pv.log.len() - n) as u64, due(un, m as u64, start, start, h.end));
            let mut inputs: Vec<Dg> = h.notes.keys().copied().collect(); inputs.truncate(1 + w.rng.below(64) as usize); if inputs.is_empty() { continue; }
            let out = [&mut run, &mut bad, &mut clone].map(|c| { let (held, n) = (inputs.iter().all(|l| c.holds(l)), pv.log.len()); let (o, f) = c.ready(&mut pv, &h, &fixed, &inputs).unwrap();
                if held { assert_eq!(pv.log.len() - n, inputs.len().div_ceil(4)); } for s in &f { assert!(w.holds(s, &Default::default()) && s.te == h.end); worst.1 = worst.1.max(o.tree.find(&s.fact()).unwrap().len()); } worst.0 = worst.0.max(o.obj.rank); f });
            assert!(out[0] == out[1] && out[0] == out[2]); }
        assert!(worst.0 < 39 && worst.1 <= 18, "{worst:?}"); } }
/// Lemma K(a) where a page reaches its greatest rank within 8,192 epochs: 767 units, 64 inputs.
#[test] fn rank_and_depth_at_the_limit() { let p = Params { un: 10, ..P }; let r = registry(p, System::StandIn); let mut w = World::new(&p, 3, 9); w.fill = (0, 2); let mut pv = Prover::new(&r, Coins::default()); let fixed = pv.fixed().unwrap();
    let (mut h, mut c) = (Paths::new(&p, 0, Z), Cache::new(8, true, 0)); let new: Vec<Note> = (0..64).map(|i| w.note(i)).collect(); w.close(&new.iter().map(|n| n.cm).collect::<Vec<_>>(), &[]); w.serve(&mut h, &new);
    for _ in 1..7679 { w.close(&[], &[]); assert!(w.serve(&mut h, &[])); } assert!(c.session(&mut pv, &h));
    let (o, f) = c.ready(&mut pv, &h, &fixed, &h.notes.keys().copied().collect::<Vec<_>>()).unwrap(); assert!(o.obj.rank + 1 == 38 && o.tree.find(&f[0].fact()).unwrap().len() == 18); }

/// Eight registers, thirteen notes, paths from the sieve, real proofs through arr.
#[test] fn schedule_with_real_proofs() { let r = build(&Config { p: P, shapes: Shapes::TEST, system: System::Real, cyclic: false, tower: false }); let mut w = World::new(&P, 3, 8);
    let mut pv = Prover::new(&r, Coins::default()); let fixed = pv.fixed().unwrap(); let (mut h, mut c) = (Paths::new(&P, 0, Z), Cache::new(1, true, 0));
    for j in 0..14 { let new: Vec<Note> = (0..(j < 13) as u64).map(|_| w.note(j)).collect(); w.close(&new.iter().map(|n| n.cm).collect::<Vec<_>>(), &[]); let e = &w.epochs[j as usize];
        let mut rd = Reader::new(&P, 3, 16, [j; 4]); for n in h.notes.values() { rd.watch(n.nf(j)); }
        for (s, v) in &e.r.blocks { rd.feed(*s, v, &new.iter().filter_map(|n| Some((v.iter().position(|x| *x == n.cm)?, n.nf(j)))).collect::<Vec<_>>()); }
        let (old, born) = rd.close(&e.lists(), &e.prev, &e.t).unwrap(); let paths = h.notes.iter().map(|(l, n)| (*l, old.iter().find(|x| x.0 == n.nf(j)).unwrap().1.clone().unwrap())).collect();
        assert!(h.take(e.t, &paths, new.into_iter().zip(born).map(|(n, b)| Note { birth: b.1.unwrap(), ..n }).collect()));
        let n = pv.log.len(); assert!(c.session(&mut pv, &h)); assert_eq!((pv.log.len() - n) as u64, due(4, 1, 0, j, j + 1)); }
    let all: Vec<Dg> = h.notes.keys().copied().collect(); let held: Vec<Dg> = all.iter().copied().filter(|l| c.holds(l)).collect(); assert_eq!(held.len(), 8);
    for k in [&held, &all] { let (o, f) = c.ready(&mut pv, &h, &fixed, k).unwrap(); let a = pv.arr(&o, &f).unwrap(); assert!(r.check(&a.obj) && f.iter().all(|s| w.holds(s, &Default::default()) && a.tree.find(&s.fact()).is_some())); } }
#[test] fn lists_and_verdict() { let mut w = World::new(&P, 3, 6); let n = w.note(1); for _ in 0..70 { w.close(&[], &[]); } let l = request(&P, &[1; 4], 70 * P.e(), &[(n.lambda(), n.k)], 60, 70); let links: Vec<Dg> = (60..=70).map(|j| w.before(j)).collect();
    let mut a = answer(&w.epochs, 60, &l); assert!(l.len() > 2 && verdict(&P, &l, &a, &links)); assert!(!verdict(&P, &l, &a, &links[..5])); a[1][3] = a[1][4].clone(); assert!(!verdict(&P, &l, &a, &links)); }

/// Ten epochs. Note a is born in epoch 1 and never spent; b is born in 1 and spent in 5; c is born and spent in 2.
struct Scene { w: World, a: Note, b: Note, c: Note }
fn scene(sx: usize) -> Scene { let mut w = World::new(&Params { sx, ..P }, 3, 11); w.close(&[], &[]); let (a, b) = (w.note(1), w.note(2)); w.close(&[a.cm, b.cm], &[]); let c = w.note(3);
    w.close(&[c.cm, c.nf(2)], &[]); for j in 3..10 { w.close(&if j == 5 { vec![b.nf(5)] } else { vec![] }, &[]); } Scene { w, a, b, c } }
impl Scene { fn ns(&self, n: &Note, a: u64, te: u64) -> State { State { ns: 1, a, te, lambda: n.lambda(), k: n.k, t0: self.w.before(a), t: self.w.before(te) } }
    fn note(&self, n: &Note, te: u64) -> State { State { ns: 0, t0: Z, ..self.ns(n, n.e0, te) } }
    /// the gap that starts at the greatest value below x (0) or the next (1)
    fn gap(&self, j: u64, x: &Dg, d: usize) -> Exclusion { let s = &self.w.epochs[j as usize].s; s.gap(s.ys.partition_point(|y| less(y, x)) - 1 + d) }
    fn reads(&self, n: &Note, a: u64, b: u64, d: usize) -> Vec<Read> { (a..b).map(|j| Read { on: 1, gap: self.gap(j, &n.nf(j), d) }).collect() }
    fn init(&self, n: &Note) -> Init { let e = &self.w.epochs[n.e0 as usize]; let mut birth = e.birth(&self.w.p, &n.cm, &[1; 4], true).unwrap(); birth.gap = self.gap(n.e0, &n.nf(n.e0), 0); Init { on: 1, cm: n.cm, birth } } }
fn one(l: Lane) -> SyncWit { SyncWit { lanes: vec![Lane { export: l.export.max(1), ..l }], keep: 0 } }
/// The witness is refused, and gives a false fact once the checks are deleted.
fn attack(s: &Scene, names: &[&str], id: usize, roots: &[Dg], w: SyncWit) { assert_eq!(s.w.judge(id, roots, &w), None, "{names:?}"); assert_eq!(without(names, || s.w.judge(id, roots, &w)), Some(false), "without {names:?}"); }
#[test] fn attacks() { let mut s = scene(0); let (a, b, c) = (s.a.clone(), s.b.clone(), s.c.clone()); let d = Lane::default; let junk = [7; 4];
    assert_eq!(s.w.judge(FLAT, &[], &one(Lane { start: s.ns(&b, 2, 2), open: 1, reads: s.reads(&b, 2, 5, 0), ..d() })), Some(true));
    for (n, side) in [("read.below", 0), ("read.above", 1)] { attack(&s, &[n], FLAT, &[], one(Lane { start: s.ns(&b, 5, 5), open: 1, reads: s.reads(&b, 5, 6, side), ..d() })); }
    attack(&s, &["open.epoch"], FLAT, &[], one(Lane { start: State { a: 5, ..s.ns(&b, 6, 6) }, open: 1, ..d() }));
    attack(&s, &["open.link"], FLAT, &[], one(Lane { start: State { t0: junk, ..s.ns(&b, 6, 6) }, open: 1, ..d() }));
    attack(&s, &["open.kind"], FLAT, &[], one(Lane { start: State { ns: 0, ..s.ns(&b, 6, 6) }, open: 1, ..d() }));
    attack(&s, &["export.live"], FLAT, &[], one(Lane { start: s.ns(&b, 5, 6), ..d() }));
    let wrap = kmul(5 << 8 ^ 6 << 32, kinv(1 << 8 ^ 1 << 32)); attack(&s, &["export.range"], FLAT, &[], one(Lane { start: State { a: wrap, te: wrap, ..s.ns(&b, 6, 6) }, open: 1, ..d() }));
    attack(&s, &["export.bit"], FLAT, &[], one(Lane { start: s.ns(&a, 6, 6), open: 1, export: 2, ..d() }));
    attack(&s, &["read.bit"], FLAT, &[], one(Lane { start: s.ns(&a, 6, 6), open: 1, reads: vec![Read { on: 2, ..s.reads(&a, 6, 7, 0)[0].clone() }], ..d() }));
    attack(&s, &["keep.bit"], TAIL, &[s.ns(&a, 2, 4).fact()], SyncWit { lanes: vec![], keep: 2 });
    set_hints(vec![("com.message", junk.to_vec())]); let forged = com("cm", &junk, &xof(&b.k, &[2], 3, 12, 12));
    attack(&s, &["com.tie"], FLAT, &[], one(Lane { start: s.ns(&b, 5, 5), open: 1, reads: vec![Read { on: 1, gap: s.gap(5, &forged, 0) }], ..d() })); set_hints(vec![]);
    let absorb = |n: State| Absorb { on: 1, ns: n, path: vec![] }; let (later, other) = (s.ns(&b, 6, 9), s.ns(&a, 5, 9));
    attack(&s, &["import.root"], MG, &[Z, Z], one(Lane { start: s.ns(&b, 5, 6), load: (1, vec![]), ..d() }));
    set_hints(vec![("import.stop", vec![0; 6])]); attack(&s, &["import.stop"], MG, &[Z, Z], one(Lane { start: s.ns(&b, 5, 6), load: (1, vec![]), ..d() })); set_hints(vec![]);
    attack(&s, &["absorb.note"], MG, &[Z, other.fact()], one(Lane { start: s.ns(&b, 5, 5), open: 1, absorb: absorb(other), ..d() }));
    attack(&s, &["absorb.epoch"], MG, &[Z, later.fact()], one(Lane { start: State { a: 5, te: 5, ..s.ns(&b, 6, 6) }, open: 1, absorb: absorb(later), ..d() }));
    attack(&s, &["absorb.link"], MG, &[Z, later.fact()], one(Lane { start: State { t0: junk, t: junk, ..s.ns(&b, 6, 6) }, open: 1, absorb: absorb(later), ..d() }));
    let born = State { t0: junk, ..s.note(&a, 4) }; attack(&s, &["absorb.kind"], MG, &[Z, born.fact()], one(Lane { start: State { t0: junk, t: junk, ..s.ns(&a, 1, 1) }, open: 1, absorb: absorb(born), ..d() }));
    assert_eq!(s.w.judge(TAIL, &[Z], &one(Lane { start: s.note(&a, 2), init: s.init(&a), reads: s.reads(&a, 2, 5, 0), ..d() })), Some(true));
    let mut i = s.init(&c); i.birth.gap = s.gap(3, &c.nf(2), 0); attack(&s, &["init.tree"], TAIL, &[Z], one(Lane { start: s.note(&c, 3), init: i, ..d() }));
    attack(&s, &["init.kind"], TAIL, &[Z], one(Lane { start: State { ns: 1, t0: junk, ..s.note(&a, 2) }, init: s.init(&a), ..d() }));
    let ghost = Note { cm: junk, ..a.clone() }; s.w.opened.insert(ghost.lambda(), (junk, 1)); let mut i = s.init(&a); i.birth.gap = s.gap(1, &ghost.nf(1), 0);
    attack(&s, &["init.note"], TAIL, &[Z], one(Lane { start: s.note(&ghost, 2), init: i, ..d() }));
    let early = Note { e0: 0, ..a.clone() }; s.w.opened.insert(early.lambda(), (a.cm, 0)); let mut i = s.init(&a); i.birth.gap = s.gap(1, &early.nf(0), 0);
    attack(&s, &["init.epoch"], TAIL, &[Z], one(Lane { start: s.note(&early, 2), init: i.clone(), ..d() }));
    attack(&s, &["init.link"], TAIL, &[Z], one(Lane { start: s.note(&early, 1), init: i, ..d() }));
    let zero = Note { cm: Z, ..a.clone() }; s.w.opened.insert(zero.lambda(), (Z, 1)); let mut i = s.init(&a); let r = &s.w.epochs[1].r;
    (i.cm, i.birth.at, i.birth.gap) = (Z, [(0..P.tier).map(|l| (false, empty_nt()[l])).collect(), r.slot_path(8000)].concat(), s.gap(1, &zero.nf(1), 0)); attack(&s, &["init.cm"], TAIL, &[Z], one(Lane { start: s.note(&zero, 2), init: i, ..d() }));
    // selectors that are not bits, in every lane
    let every = |n: usize, l: Lane| SyncWit { lanes: vec![Lane { export: 1, ..l }; n], keep: 0 }; let two = |n: usize| vec![("import.stop", [vec![2], vec![0; n]].concat())]; let rest = s.ns(&a, 2, 6);
    set_hints(two(TAIL_DEPTH)); attack(&s, &["absorb.bit"], TAIL, &[rest.fact()], every(4, Lane { start: s.note(&a, 2), init: s.init(&a), absorb: Absorb { on: 2, ..absorb(rest) }, ..d() })); set_hints(vec![]);
    // a side word that selects neither input
    set_hints(vec![("path.bit", vec![kinv(5)])]); attack(&s, &["path.bit"], MG, &[sn(&Z, &Z), Z], one(Lane { start: s.ns(&b, 5, 6), load: (1, vec![(false, Z)]), ..d() })); set_hints(vec![]);
    // two true facts about a far epoch, each read with other fields in its first word
    let (far, t4, t5) = (5 + (1 << 16), s.w.before(5), s.w.before(6)); let of = |a, te, t| State { a, te, t0: t4, t, ..s.ns(&b, 5, 5) }; let (l, o) = (of(5 ^ kmul(1 << 40, 1 << 24), far, t4), of(far, far + 1, t5));
    assert!([l, o].iter().all(|x| s.w.holds(x, &Default::default()))); let w = one(Lane { start: of(5, far ^ 1 << 40, t4), load: (1, vec![]), absorb: absorb(of(far ^ 1 << 40, 6, t5)), ..d() });
    for n in ["load.range", "absorb.range"] { assert_eq!(without(&[n], || s.w.judge(MG, &[l.fact(), o.fact()], &w)), None); } attack(&s, &["load.range", "absorb.range"], MG, &[l.fact(), o.fact()], w);
    // a later suffix tree than that of cm
    let s = scene(3); let e = &s.w.epochs[2]; let mut i = s.init(&s.c); (i.birth.whole, i.birth.suffix, i.birth.gap) = (false, (e.suffix[7].root(), suffix_path(e.suffix.iter().map(|t| t.root()).collect(), 7)), e.suffix[7].exclusion(&s.c.nf(2)).unwrap());
    attack(&s, &["init.period"], TAIL, &[Z], one(Lane { start: s.note(&s.c, 3), init: i, ..d() })); }
/// Real proofs forced over a false read or import in the first and in the last register.
#[test] fn forced_proofs_in_every_copy() { let s = scene(0); let run = |id: usize, lane: usize| { let r = registry(P, System::Real); let fixed = Prover::new(&r, Coins::default()).fixed().unwrap(); let d = Lane::default;
        let l = match id { FLAT => Lane { start: s.ns(&s.b, 5, 5), open: 1, reads: s.reads(&s.b, 5, 6, 0), export: 1, ..d() }, MG => Lane { start: s.ns(&s.b, 5, 6), load: (1, vec![]), export: 1, ..d() },
            _ => Lane { start: s.note(&s.c, 3), init: s.init(&s.c), export: 1, ..d() } };
        let mut lanes = vec![d(); lane]; lanes.push(l); let kids = vec![&*fixed.obj; r.entry(id).children()];
        r.step_with(id, 9, &kids, vec![], &SyncWit { lanes, keep: 0 }, &Coins::default(), &step::Cheat { force: true, ..Default::default() }).is_some_and(|o| r.check(&o)) };
    for (id, last, name) in [(FLAT, 7, "read.below"), (MG, 7, "import.root"), (TAIL, 3, "read.below")] { for lane in [0, last] { assert!(!run(id, lane) && without(&[name], || run(id, lane)), "{id} {lane}"); } } }

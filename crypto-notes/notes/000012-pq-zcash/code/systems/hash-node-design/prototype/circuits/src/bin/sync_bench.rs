//! sync_bench trees [LOG2 VALUES] | steps [small | large]: times of sync on one core, as lines of key and number.
use circuits::{registry::*, sync::{cache::*, sieve::*, sim::*}}; use facts::{epoch::*, *}; use prover::hash::prg; use std::time::Instant; use step::{Coins, System};
fn digests(seed: u64, n: usize) -> Vec<Dg> { prg(&[seed, 1, 2, 3], 0, 4 * n).chunks(4).map(|c| c.try_into().unwrap()).collect() }
fn median(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len() / 2] }
fn secs<T>(f: impl FnOnce() -> T) -> (f64, T) { let t = Instant::now(); let o = f(); (t.elapsed().as_secs_f64(), o) }
fn trees(lg: u32) { let n = 1usize << lg;
    let (s, _) = { let v = digests(1, n); secs(|| sort(v)) }; println!("sort.only.us_per_value\t{:.3}", s * 1e6 / n as f64);
    for (name, p, sw, load) in [("small", Params::SMALL, 11, 100.), ("large", Params::LARGE, 16, 50_000.)] { let epoch = load * 4. * 75. * 4096.;
        let v = digests(1, n); let (s, t) = secs(|| EpochTree::new(p.dg, sw, v, Z).unwrap()); println!("{name}.epoch_tree.us_per_value\t{:.3}\n{name}.epoch_tree.s_per_epoch\t{:.1}", s * 1e6 / n as f64, s / n as f64 * epoch);
        let x = digests(2, 64); let ms = median(x.iter().map(|x| secs(|| t.exclusion(x).unwrap().excludes(x, p.dg).unwrap()).0 * 1e3).collect());
        println!("{name}.path.ms\t{ms:.3}\n{name}.path.bytes\t{}\n{name}.list.bytes_per_epoch\t{}", t.exclusion(&x[0]).unwrap().bytes(), 32 * list_len(epoch as usize, sw)); drop(t);
        // the stream of one epoch of the small set, in pieces of 64 MB
        for k in [64, 128] { let (mut sv, mut s, piece) = (Sieve::new(sw, &digests(3, k)), 0., 1 << 21); let pieces = (100 * 4 * 75 * 4096usize >> (25 - lg.min(25))).div_ceil(piece); let mut late = 0.;
            for i in 0..pieces { let v = digests(10 + i as u64, piece); late = secs(|| sv.feed(&v)).0; s += late; }
            println!("{name}.sieve{k}.ns_per_value\t{:.2}\n{name}.sieve{k}.last_piece.ns_per_value\t{:.2}\n{name}.sieve{k}.bytes\t{}", s * 1e9 / (pieces * piece) as f64, late * 1e9 / piece as f64, sv.bytes());
            if name == "small" { let year = s / (pieces * piece) as f64 * 400. * 365.25 * 86400.; println!("small.sieve{k}.s_per_year\t{year:.0}");
                // at sx = 6: the epoch's sieve, and one for each of 34 sub-periods, which see half of the epoch on average: 35 sieves, 18 passes
                if k == 64 { println!("small.sx6.sieves.bytes\t{}\nsmall.sx6.sieves.s_per_year\t{:.0}", 35 * sv.bytes(), 18. * year); } }
            else { println!("large.sieve{k}.s_per_epoch\t{:.0}", late / piece as f64 * epoch); } } }
    let mut w = World::new(&Params::SMALL, 11, 1); let b = w.note(1); w.close(&[b.cm], &[]); println!("small.birth.bytes\t{}", w.epochs[0].birth(&w.p, &b.cm, &b.nf(0), true).unwrap().bytes());
    let mut w = World::new(&Params::LARGE, 11, 1); let b = w.note(1); w.close(&[b.cm], &[]); println!("large.birth.bytes\t{}", w.epochs[0].birth(&w.p, &b.cm, &b.nf(0), true).unwrap().bytes()); }
/// n notes born in epoch 0, and the paths up to each epoch
fn host(p: &Params, n: u64, epochs: usize) -> (World, Vec<Paths>) { let mut w = World::new(p, 11, n); let new: Vec<Note> = (0..n).map(|i| w.note(i)).collect(); let (mut h, mut v) = (Paths::new(p, 0, Z), vec![]);
    for j in 0..epochs { w.close(&if j == 0 { new.iter().map(|n| n.cm).collect() } else { vec![] }, &[]); assert!(w.serve(&mut h, &new)); v.push(h.clone()); } (w, v) }
fn steps(p: Params, shapes: Shapes) { let total = |pv: &mut Prover| { let l = std::mem::take(&mut pv.log); (l.len(), l.iter().map(|x| x.1).sum::<f64>()) };
    let r = build(&Config { p, shapes, system: System::Real, cyclic: false, tower: false }); let mut pv = Prover::new(&r, Coins { tag: Some([1; 4]), ..Default::default() }); let fixed = pv.fixed().unwrap(); pv.fixed();
    let mut all = vec![]; let (_, h) = host(&p, 9, 104); let mut c = Cache::new(2, false, 0); pv.log.clear(); for h in &h { assert!(c.session(&mut pv, h)); } all.extend(pv.log.clone());
    let (n, ms) = total(&mut pv); println!("online.9notes.104epochs.steps\t{n}\nonline.9notes.ms_per_epoch\t{:.1}", ms / 104.);
    let (_, h) = host(&p, 13, 24); let v: Vec<_> = (20..24).map(|j| { Cache::rebuild(2, false, &mut pv, &h[j]).unwrap(); total(&mut pv) }).collect(); println!("restore.13notes.steps\t{}\nrestore.13notes.ms\t{:.0}", v[0].0, median(v.iter().map(|x| x.1).collect()));
    let (_, h) = host(&p, 8, 103); let h = &h[102]; let mut c = Cache::rebuild(1, true, &mut pv, h).unwrap(); let k: Vec<Dg> = h.notes.keys().copied().collect(); let (o, f) = c.ready(&mut pv, h, &fixed, &k).unwrap(); pv.arr(&o, &f).unwrap();
    let (n, ms) = total(&mut pv); println!("catch_up.year.8notes.steps\t{n}\ncatch_up.year.8notes.ms\t{ms:.0}\ncatch_up.year.ms_per_note\t{:.0}", ms / 8.);
    let (_, h) = host(&p, 64, 2 * p.un - 1); let h = h.last().unwrap(); let mut c = Cache::rebuild(8, true, &mut pv, h).unwrap(); let k: Vec<Dg> = h.notes.keys().copied().collect(); pv.log.clear();
    for n in [4, 8, 64] { let v: Vec<_> = (0..if n == 64 { 1 } else { 5 }).map(|_| { let (o, f) = c.ready(&mut pv, h, &fixed, &k[..n]).unwrap(); pv.arr(&o, &f).unwrap(); all.extend(pv.log.clone()); total(&mut pv) }).collect();
        println!("ready.{n}.steps\t{}\nready.{n}.ms\t{:.0}", v[0].0, median(v.iter().map(|x| x.1).collect())); }
    for id in [FLAT, MG, TAIL, ARR] { println!("step.{}.ms\t{:.0}", r.entry(id).name, median(all.iter().filter(|x| x.0 == id).map(|x| x.1).collect())); } }
fn usage() -> ! { eprintln!("usage: sync_bench trees [LOG2 VALUES] | steps [small | large]"); std::process::exit(2) }
fn main() { let a: Vec<String> = std::env::args().collect(); let set = if a.get(2).is_some_and(|x| x == "large") { (Params::LARGE, Shapes::LARGE) } else { (Params::SMALL, Shapes::SMALL) };
    match a.get(1).map(|x| &x[..]) { Some("trees") => trees(a.get(2).map_or(25, |x| x.parse().unwrap_or_else(|_| usage()))), Some("steps") => steps(set.0, set.1), _ => usage() } }

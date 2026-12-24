//! free_words: the static search for unconstrained words, over every circuit of the registry at full size.
//! A word is free if no constraint defines it from earlier words. No key, counter or flag of a hash call may be free.
use circuits::registry::*; use facts::*; use prover::circuit::*; use std::collections::BTreeMap; use step::System; use wirecheck::{analyse, Def, Lc, Row, WIDE};
fn rows(c: &Circuit, s: usize, mv: &dyn Fn(u32) -> u32) -> Vec<Lc> { let mut o = vec![];
    for n in 0..c.rep[s].ptr.len() { for k in 0..1u32 << c.kb { o.push(c.rep[s].row(n).iter().map(|e| (mv(if e.0 as usize >> 8 >= c.tb { e.0 + 256 * k } else { e.0 }), e.1 .0)).collect()); } }
    for n in 0..c.top[s].ptr.len() { o.push(c.top[s].row(n).iter().map(|e| (mv(e.0), e.1 .0)).collect()); } o }
fn main() { let r = build(&Config { p: Params::SMALL, shapes: Shapes::SMALL, system: System::Real, cyclic: false, tower: true });
    for e in r.e.iter().flatten() { let ci = r.c[e.id].as_ref().unwrap(); ORDER.set(Some(vec![])); let mut c = Cx::new(Mode::Setup, &ci.sh); r.write(&mut c, e.id); c.finish(); let ord = ORDER.take().unwrap();
        // the checker keeps the second half of a wide block's output in other columns
        let wide = ci.sh.wide(); WIDE.store(wide, std::sync::atomic::Ordering::Relaxed); let mv = |x: u32| if wide && (190..194).contains(&(x & 255)) { x + 40 } else { x };
        let mut m: Vec<Vec<Lc>> = (0..NS).map(|s| rows(ci, s, &mv)).collect(); let mut v = vec![];
        for i in 0..m[0].len() { let mut f = |s: usize| std::mem::take(&mut m[s][i]); v.push(Row { p: vec![(f(0), f(1))], c: f(2) }); }
        for l in std::mem::take(&mut m[3]) { v.push(Row { p: vec![], c: l }); }
        for i in 0..m[S_DC].len() { let mut f = |s: usize| std::mem::take(&mut m[s][i]); v.push(Row { p: (0..8).map(|k| (f(S_DA + k), f(S_DB + k))).collect(), c: f(S_DC) }); }
        let ord: Vec<u32> = ord.into_iter().map(mv).collect(); let p = analyse(v, &ord, ci.sh.one(), ci.sh.zb() as u32, ci.sh.cap() as u32, 256); let mut n: BTreeMap<&str, usize> = BTreeMap::new();
        for &c in ord.iter().filter(|c| p.def[**c as usize] == Def::Free) { *n.entry(match c & 255 { 176..180 => "key", 166..168 => "counter or flags", 168..176 => "message", _ if p.boo[c as usize] => "bit", _ => "other" }).or_default() += 1; }
        println!("{}: {} words, {} checks, free {n:?}, errors {:?}", e.name, ord.len(), p.chk.len(), &p.err[..p.err.len().min(4)]);
        assert!(p.err.is_empty() && !n.contains_key("key") && !n.contains_key("counter or flags"), "{}", e.name); } }

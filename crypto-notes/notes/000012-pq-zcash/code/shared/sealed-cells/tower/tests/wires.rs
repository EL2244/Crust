//! The free words of every circuit of both towers, by the static checker of the cell prototype.
use prover::circuit::*;
use std::collections::{BTreeMap, HashMap, HashSet};
use step::{Registry, System::Real};
use tower::*;
use wirecheck::{self as chk, analyse, Chk, Def, Row, WIDE};

fn rows(c: &Circuit, s: usize) -> Vec<chk::Lc> {
    let copies = (0..c.rep[s].ptr.len()).flat_map(|n| (0..1u32 << c.kb).map(move |k| c.rep[s].row(n).iter().map(|e| (if e.0 as usize >> 8 >= c.tb { e.0 + 256 * k } else { e.0 }, e.1 .0)).collect()));
    copies.chain((0..c.top[s].ptr.len()).map(|n| c.top[s].row(n).iter().map(|e| (e.0, e.1 .0)).collect())).collect()
}
/// The number of words of each kind, and of checks.
fn census(r: &Registry, id: usize) -> BTreeMap<String, usize> {
    let ci = r.c[id].as_ref().unwrap();
    ORDER.set(Some(vec![]));
    let mut c = Cx::new(Mode::Setup, &ci.sh); r.write(&mut c, id); c.finish();
    let wide = ci.sh.wide(); WIDE.store(wide, std::sync::atomic::Ordering::Relaxed);
    // the checker expects the upper half of a wide block's output from word 230
    let mv = |x: u32| if wide && (190..194).contains(&(x & 255)) { x + 40 } else { x };
    let order: Vec<u32> = ORDER.take().unwrap().into_iter().map(mv).collect();
    let mut m: Vec<Vec<chk::Lc>> = (0..NS).map(|s| rows(ci, s).into_iter().map(|l| l.into_iter().map(|e| (mv(e.0), e.1)).collect()).collect()).collect();
    let mut all = vec![];
    for i in 0..m[0].len() { let mut f = |s: usize| std::mem::take(&mut m[s][i]); all.push(Row { p: vec![(f(0), f(1))], c: f(2) }); }
    for l in std::mem::take(&mut m[3]) { all.push(Row { p: vec![], c: l }); }
    for i in 0..m[S_DC].len() { let mut f = |s: usize| std::mem::take(&mut m[s][i]); all.push(Row { p: (0..8).map(|k| (f(S_DA + k), f(S_DB + k))).collect(), c: f(S_DC) }); }
    let p = analyse(all, &order, ci.sh.one(), ci.sh.zb() as u32, ci.sh.cap() as u32, 256);
    assert!(p.err.is_empty(), "{id}: {:?}", &p.err[..p.err.len().min(9)]);
    // a free element is a root if 63 squarings lead from it to a checked row whose right side is a challenge
    let squares: HashMap<&chk::Lc, (usize, &chk::Lc)> = p.rows.iter().enumerate().filter(|r| r.1.p.len() == 1 && r.1.p[0].0 == r.1.p[0].1 && r.1.p[0].0.len() == 3).map(|(i, r)| (&r.p[0].0, (i, &r.c))).collect();
    let checked: HashSet<(u32, u8)> = p.chk.iter().filter_map(|k| if let Chk::Comp(i, q) = k { Some((*i, *q)) } else { None }).collect();
    let mut roots = HashSet::new();
    for l in squares.keys().filter(|l| l.iter().all(|e| p.def[e.0 as usize] == Def::Free)) {
        let (mut x, mut i, mut s) = (*l, 0, 0);
        while s < 63 { let Some(y) = squares.get(x) else { break }; (i, x) = *y; s += 1; }
        if s == 63 && (0..3).all(|q| checked.contains(&(i as u32, q))) && x.iter().all(|e| p.def[e.0 as usize] == Def::Hash) { roots.extend(l.iter().map(|e| e.0)); }
    }
    let mut n = BTreeMap::new();
    for &c in order.iter().filter(|c| p.def[**c as usize] == Def::Free) {
        let kind = match c & 255 { _ if roots.contains(&c) => "root", 166 | 167 => "control", 168..=175 => "input", 176..=179 => "key", _ if p.boo[c as usize] => "bit", _ => "word" };
        *n.entry(kind.to_string()).or_default() += 1;
    }
    *n.entry("selects".into()).or_default() += p.chk.iter().filter(|k| matches!(k, Chk::Sel(_))).count();
    n
}

#[test]
fn free_words() {
    for name in ["sealed", "standard", "pinned"] {
        let (l, w) = design(name);
        let r = l.registry(w, Real);
        for k in KINDS {
            let (e, n) = (r.entry(l.id(k)), census(&r, l.id(k)));
            let d = r.format[e.id].unwrap();
            let (values, climb) = if matches!(k, Kind::Wc | Kind::Wa | Kind::Da) { k.canon() } else { (0, 0) };
            // reg, the rank, the accumulator's values, T' and the trapdoor's root; the fold's messages, and what the pads' and the trapdoor's hashes read
            let mut words = 4 + (e.band.0 < e.band.1) as usize + 3 * (d.len() - d.rounds()) + 11 * e.padded as usize + 4 * e.trapdoor as usize + values * (4 + climb);
            let mut inputs = 6 * d.rounds() + (3 * d.rounds() + 12) * e.padded as usize + 8 * e.trapdoor as usize + 8 * values * climb + 64 * (k == Kind::Wm) as usize;
            let (mut selects, mut roots) = (values * climb, 0);
            for s in &e.slots {
                let (child, sh) = (r.entry(s.ids[0]), &r.entry(s.ids[0]).shape);
                let paths: usize = sh.lv.iter().map(|v| v.t * v.d).sum();
                // the hints, the choice of id, and for a pinned level one inverse and three words a query
                words += e.copies * (6 + 6 * child.region.is_some() as usize + s.ids.len() - 1 + sh.pin.map_or(0, |_| 1 + 3 * sh.lv.last().unwrap().t));
                inputs += e.copies * (r.proof_words(child.id) + 4 * paths + s.exact.is_none() as usize + 4 + 3 * r.format[child.id].map_or(0, |d| d.len()));
                selects += e.copies * paths;
                roots += e.copies * 3 * (sh.nb + 8) * sh.wide() as usize;
            }
            let lanes = match k { Kind::Wx | Kind::Ws | Kind::Wm | Kind::Dr => 2 * (k.copies() - 1), Kind::Wp => 63, _ if values > 0 => k.copies() - 1 + values, _ => 0 };
            let want = [("bit", lanes + values * climb + e.trapdoor as usize), ("input", inputs), ("root", roots), ("selects", selects), ("word", words)];
            assert_eq!(n, want.into_iter().filter(|x| x.1 > 0).map(|x| (x.0.to_string(), x.1)).collect(), "{name} {}", k.name());
        }
    }
    println!("> 36 circuits: no key or control word is free, and the free words are those expected");
}

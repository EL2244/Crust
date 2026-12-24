//! Plans gathers and walks for a block from lone stamps and prints the least rank at which this search forms the list.
use nodes::base::prf;
use std::collections::*;
/// least rank of a bundle; c cells need rank base + lg c; words a walk opens; top rank of a walk
fn low() -> u64 {
    5
}
fn base() -> u64 {
    3
}
fn walk() -> usize {
    1800
}
fn top() -> u64 {
    19
}
fn lg(n: usize) -> u64 {
    n.next_power_of_two().trailing_zeros() as u64
}
/// a bundle of c cells
pub fn rank1(c: usize) -> u64 {
    low().max(base() + lg(c))
}
/// A plan on numbered words: w all words, k the kept ones
#[derive(Clone)]
pub struct Pl {
    pub r: u64,
    w: Vec<u32>,
    k: Vec<u32>,
    pub s: St,
}
#[derive(Clone)]
pub enum St {
    In(usize),
    Gather(Vec<usize>),
    Walk(Box<[Pl; 2]>, Vec<(usize, bool)>, usize),
}
impl Pl {
    pub fn steps(&self) -> usize {
        match &self.s {
            St::In(_) => 0,
            St::Gather(_) => 1,
            St::Walk(p, ..) => 1 + p[0].steps() + p[1].steps() * (p[0].w != p[1].w) as usize,
        }
    }
}
/// pops (side, emit) and the list whose rest stays (2: none)
fn pops(l: [&[u32]; 2], o: &[u32]) -> Option<(Vec<(usize, bool)>, usize)> {
    let ix = l.map(|x| x.iter().copied().zip(0..).collect::<HashMap<u32, usize>>());
    (0..2)
        .filter_map(|e| {
            let k = l[e].iter().zip(o).take_while(|x| x.0 == x.1).count();
            let (mut at, mut v) = (l.map(|x| x.len()), vec![]);
            for y in o[k..].iter().rev() {
                let (j, i) = [e, 1 - e].into_iter().find_map(|j| Some((j, *ix[j].get(y).filter(|i| **i < at[j])?)))?;
                v.extend((i..at[j]).rev().map(|q| (j, q == i)));
                at[j] = i;
                if v.len() > walk() {
                    return None;
                }
            }
            if k > 0 {
                v.extend((k..at[e]).map(|_| (e, false)))
            }
            (v.len() <= walk()).then_some((v, if k > 0 { e } else { 2 }))
        })
        .min_by_key(|x| x.0.len())
}
/// a list cut to its kept words or, if that is too far, to the prefix that holds them
fn pre(a: Pl) -> Pl {
    if a.w == a.k {
        return a;
    }
    join(a.clone(), a.clone()).unwrap_or_else(|| {
        let n = (1 + a.w.iter().position(|x| Some(x) == a.k.last()).unwrap()).max(a.w.len() - walk());
        if n == a.w.len() {
            a
        } else {
            Pl {
                r: a.r + 1,
                w: a.w[..n].to_vec(),
                k: a.k.clone(),
                s: St::Walk([a.clone(), a.clone()].into(), vec![(0, false); a.w.len() - n], 0),
            }
        }
    })
}
fn join(a: Pl, b: Pl) -> Option<Pl> {
    let mut k = [&a.k[..], &b.k].concat();
    k.sort();
    k.dedup();
    let (v, e) = pops([&a.w, &b.w], &k)?;
    Some(Pl { r: a.r.max(b.r) + 1, w: k.clone(), k, s: St::Walk([a, b].into(), v, e) })
}
/// inputs (rank, list, words); the words lo..hi as one list of rank at most r
fn fit(v: &[(u64, bool, Vec<u32>)], lo: u32, hi: u32, r: u64, d: usize) -> Option<Pl> {
    let (n, mut off) = ((hi - lo) as usize, vec![false; v.len()]);
    let live = |i: usize| v[i].2.iter().copied().filter(|x| (lo..hi).contains(x));
    let one: HashMap<u32, usize> = (0..v.len()).filter(|i| !v[*i].1 && v[*i].0 < r).map(|i| (v[i].2[0], i)).collect();
    loop {
        let (mut need, mut p): (_, Vec<Pl>) = (vec![true; n], vec![]);
        let mut o: Vec<usize> = (0..v.len()).filter(|i| v[*i].1 && !off[*i] && v[*i].0 <= r).collect();
        o.sort_by_key(|i| (!live(*i).count(), v[*i].0));
        for i in o {
            let k: Vec<u32> = live(i).filter(|x| need[(x - lo) as usize]).collect();
            if k.len() > 2 || k.iter().any(|x| !one.contains_key(x)) {
                for x in &k {
                    need[(x - lo) as usize] = false
                }
                p.push(Pl { r: v[i].0, w: v[i].2.clone(), k, s: St::In(i) })
            }
        }
        let (used, mut s): (Vec<_>, Vec<usize>) = (
            p.iter().map(|x| if let St::In(i) = x.s { (x.r, i) } else { panic!() }).collect(),
            (lo..hi).filter(|x| need[(x - lo) as usize]).map(|x| one.get(&x).copied()).collect::<Option<_>>()?,
        );
        s.sort_by_key(|i| !v[*i].0);
        for g in s.chunks(4) {
            let mut g = g.to_vec();
            let r = v[g[0]].0 + 1;
            g.sort_by_key(|i| v[*i].2[0]);
            let k: Vec<u32> = g.iter().map(|i| v[*i].2[0]).collect();
            p.push(Pl { r, w: k.clone(), k, s: St::Gather(g) })
        }
        if p.iter().map(|x| 1u64 << x.r).sum::<u64>() <= 1 << r {
            for t in 0..1 + 2 * !used.is_empty() as usize {
                let mut h: BTreeMap<(u64, u32), Pl> = p
                    .iter()
                    .map(|x| if t == 2 || t == 1 && 2 * x.w.len() > walk() { pre(x.clone()) } else { x.clone() })
                    .map(|x| ((x.r, x.k[0]), x))
                    .collect();
                let y = loop {
                    let a = h.pop_first().unwrap().1;
                    let Some((_, b)) = h.pop_first() else { break if a.w == a.k { Some(a) } else { join(a.clone(), a) } };
                    let Some(y) = join(a, b) else { break None };
                    h.insert((y.r, y.k[0]), y);
                };
                if let Some(y) = y.filter(|y| y.r <= r) {
                    return Some(y);
                }
            }
            if d > 0 && n > 1 {
                let l = &p.iter().max_by_key(|x| x.w.len()).unwrap().w;
                let at = |i: usize| l.iter().skip(i).find(|x| (lo..hi).contains(x)).map_or(0, |x| (hi - x) as usize);
                for m in [
                    at(l.len() / 2) * (l.len() > 4) as usize,
                    at(l.len().saturating_sub(walk())),
                    at(walk()),
                    n.div_ceil(2),
                    n.div_ceil(3),
                    walk(),
                    n.saturating_sub(walk()),
                    n.div_ceil(4),
                    n.div_ceil(8),
                ] {
                    if 0 < m && m < n && m <= walk() {
                        let m = hi - m as u32;
                        if let Some(y) = fit(v, m, hi, r - 1, 0).and_then(|b| join(fit(v, lo, m, r - 1, d - 1)?, b)) {
                            return Some(y);
                        }
                    }
                }
            }
        }
        off[used.iter().max()?.1] = true
    }
}
/// the last step is a new walk of rank r
pub fn plan(v: &[(u64, bool, Vec<u32>)], n: u32, r: u64) -> Option<Pl> {
    let v: Vec<_> = v.iter().map(|x| (if x.0 < r { x.0 } else { !0 }, x.1, x.2.clone())).collect();
    let y = fit(&v, 0, n, r, 3)?;
    if let St::Walk(..) = y.s { Some(y) } else { join(y.clone(), y).filter(|y| y.r <= r) }.map(|y| Pl { r, ..y })
}
fn main() {
    let go = |s: &str, c: &[usize]| {
        let v: Vec<_> = c.iter().zip(0..).map(|(c, i)| (rank1(*c), false, vec![i])).collect();
        let l = (low() + 2..=top() + 3).find_map(|r| plan(&v, c.len() as u32, r));
        if !s.is_empty() {
            println!(
                "{s}: {} bundles, weight {}, least rank {:?} (top {}), steps {:?}",
                c.len(),
                c.iter().map(|c| c.next_power_of_two()).sum::<usize>(),
                l.as_ref().map(|l| l.r),
                top(),
                l.as_ref().map(|l| l.steps())
            )
        }
        l.map_or(99, |l| l.r)
    };
    for c in [1, 2, 3, 5, 17, 65, 129, 257, 513, 1024usize] {
        go(&format!("all {c}"), &vec![c; 4095.min(4096 / c.next_power_of_two())]);
    }
    for k in [1, 2, 3] {
        for at in [0, 1, 2] {
            let n = 4096 - 1024 * k;
            let mut c = vec![1; n];
            for i in 0..k {
                c.insert([0, n * (i + 1) / (k + 1), n][at], 1024)
            }
            go(&format!("{k} x 1024 at {at}"), &c);
        }
    }
    let mut c = vec![1; 2049];
    for i in 1..11 {
        c.insert(2049 - 150 * i, 1 << i)
    }
    go("one of each", &c[1..]);
    for act in [false, true] {
        let mut h = std::collections::BTreeMap::new();
        for l in 1..11 {
            let (c0, u) = ((1 << l - 1) + 1, if act { (4 << l - 1) + 1 } else { 1 << l });
            for k in [1, 2, 3, 4, 5, 8, 9, 12, 13, 17, 33, 65, 129, 257, 513] {
                if k * u < 4096 {
                    let n = 4095.min(4096 - act as usize - k * u + k) - k;
                    for at in 0..4 {
                        let mut c = vec![1; n];
                        for i in 0..k {
                            c.insert([0, n * (i + 1) / (k + 1), n, n * (i % 3) / 2][at], c0)
                        }
                        h.entry(go("", &c)).or_insert(vec![]).push((c0, k, at))
                    }
                }
            }
        }
        println!(
            "k wide + singles, by {}: {:?}",
            ["weight", "actions"][act as usize],
            h.iter().map(|x| (x.0, x.1.len(), &x.1[..x.1.len().min(5)])).collect::<Vec<_>>()
        )
    }
    let mut h = std::collections::BTreeMap::new();
    for s in 0..150u64 {
        let (mut c, mut w, q) = (vec![], 0, prf(&[8; 4], s, 0));
        for i in 0.. {
            let x = prf(&q, i, 0);
            let u = if x[0] % 1024 < [0, 2, 10, 60, 300, 1000][q[0] as usize % 6] { 1 << x[1] % (1 + q[1] % 11) } else { 1 };
            if w + u > 4096 || c.len() == 4095 {
                break;
            }
            w += u;
            c.push(u as usize)
        }
        while w < 4096 && c.len() < 4095 {
            c.push(1);
            w += 1
        }
        if q[2] % 3 == 0 {
            c.sort()
        }
        if q[2] % 6 == 0 {
            c.reverse()
        }
        *h.entry(go("", &c)).or_insert(0) += 1
    }
    println!("random mixes of weight 4,096, least rank: {h:?}");
}

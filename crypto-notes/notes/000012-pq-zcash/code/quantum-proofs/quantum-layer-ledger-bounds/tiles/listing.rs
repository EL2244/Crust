// rustc --edition 2021 -O listing.rs
// The listing rule (C6): exhaustive checker (mc), simulator at the specified parameters (real) and trace.
// usage: listing real ITER | trace SEED | MODE EPOCHS JOBS, MODE = mut, full, fullscale (chain: no notes)
// Mutants. Tile list: parse (an extension need not start at a boundary), fdrop (later tiles are deleted too), fragopen
// (a fragment may end above U), nofrag (no fragments), nocanon (no test that the lane is canonical), skipera (native
// era tiles are not placed).
// Covers: nou (no unit runs), nopad (no short runs), lastonly (last run of the lane only).
// Timing: early1, early2 (nodes ready 1, 2 blocks early), certearly (certificate a block early), win1, winD (window 1,
// D blocks short), ggrow (anchor life grows).
// Eras: noera (frontier without the era term), oneway (a new entry's bridge id is not tested), latebridge (bridge
// starts a block late), QltB (era shorter than its bridge).
// Slots: gap (pointer skips an epoch), ckplus (checkpoint an epoch ahead), s0late (first epoch of a note one late),
// porth (ports cross anchors), port0 (free first port).
// Reorganisations r/keep: depth r, and entries pruned in all but the last keep blocks do not return. cache (native
// tiles are kept), certfree (certificates are not bound to the closing block).
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
#[derive(Clone, Copy, PartialEq, Debug)]
enum Kd {
    Era,
    Inner,
    Unit,
}
#[derive(Clone, Copy, Debug)]
struct Node {
    a: i32,
    b: i32,
    era: i32,
    k: Kd,
}
struct Sch {
    n: Vec<Node>,
    st: Vec<i32>,
    era: Vec<i32>,
    cl: Vec<usize>,
    un: Vec<usize>,
    at: Vec<Vec<usize>>,
}
fn bl(w: i32, k: i32) -> i32 {
    if w == 0 || k == 0 { 1 } else { bl(w - 1, k) + bl(w, k - 1) }
}
fn rec(a: i32, w: i32, k: i32, o: &mut Vec<(i32, i32)>) {
    if w == 0 || k == 0 {
        return;
    }
    let m = a + bl(w - 1, k);
    o.push((a, m));
    rec(a, w - 1, k, o);
    rec(m, w, k - 1, o)
}
// Era j = B(start,w,k), of Q_j = C(w+k,k) epochs.
type Row = (i32, i32, i32, i32); // era row: shape (w,k), length Q=C(w+k,k), bridge width
fn row(s: (i32, i32), b: i32) -> Row {
    (s.0, s.1, bl(s.0, s.1), b)
}
fn sch(q: &[Row]) -> Sch {
    let mut s = Sch { n: vec![], st: vec![0], era: vec![], cl: vec![], un: vec![], at: vec![] };
    let tot: i32 = q.iter().map(|r| r.2).sum();
    s.cl = vec![0; tot as usize];
    s.un = s.cl.clone();
    s.at = vec![vec![]; tot as usize];
    for (j, &(w, k, qj, _)) in q.iter().enumerate() {
        assert!(qj == bl(w, k));
        let a = s.st[j];
        let e = a + qj;
        s.st.push(e);
        let mut o = vec![];
        rec(a, w, k, &mut o);
        let mut one = vec![false; qj as usize];
        for (x, y) in o {
            let id = s.n.len();
            s.n.push(Node { a: x, b: y, era: j as i32, k: Kd::Inner });
            s.cl[(y - 1) as usize] = id;
            if y - x == 1 {
                one[(x - a) as usize] = true;
                s.un[x as usize] = id
            }
        }
        s.cl[(e - 1) as usize] = s.n.len();
        s.n.push(Node { a, b: e, era: j as i32, k: Kd::Era });
        for y in a..e {
            s.era.push(j as i32);
            if !one[(y - a) as usize] {
                s.un[y as usize] = s.n.len();
                s.n.push(Node { a: y, b: y + 1, era: j as i32, k: Kd::Unit })
            }
        }
    }
    for (i, v) in s.n.iter().enumerate() {
        for x in v.a..v.b {
            s.at[x as usize].push(i)
        }
    }
    for x in 0..tot {
        let c = s.at[x as usize].iter().filter(|&&i| s.n[i].k != Kd::Era).count();
        assert!(c as i32 <= q[s.era[x as usize] as usize].0);
    }
    s
}
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
struct Tile {
    lo: i16,
    hi: i16,
    v: u16,
}
impl Sch {
    fn writes(&self, v: usize, x: i32) -> bool {
        let n = self.n[v];
        n.a <= x && x < n.b && self.era[x as usize] == n.era
    }
    fn canon(&self, l: &[Tile]) -> bool {
        l.iter().rev().all(|t| self.n[self.cl[t.hi as usize - 1]].a == t.lo as i32)
    }
}
fn ff(l: &[Tile]) -> i32 {
    l.last().map(|t| t.hi as i32).unwrap_or(0)
}
fn under(l: &[Tile], a: i32, b: i32) -> bool {
    l.iter().rev().take_while(|t| t.hi as i32 >= b).any(|t| t.lo as i32 <= a)
}
fn bnd(l: &[Tile], x: i32) -> bool {
    x == 0 || l.iter().rev().take_while(|t| t.hi as i32 >= x).any(|t| t.hi as i32 == x)
}
// cand: available schedule/era nodes. Returns the number of tiles placed.
fn place(s: &Sch, l: &mut Vec<Tile>, cand: &[usize], u: i32, x: i32, m: &str) -> usize {
    let mut n = 0;
    loop {
        let f = ff(l);
        let mut best: Option<usize> = None;
        let mut can: Option<bool> = None;
        for &w in cand {
            let v = s.n[w];
            if under(l, v.a, v.b) {
                continue;
            }
            let ext = v.b > f && (v.b - v.a > 1 || m == "nocanon" || *can.get_or_insert_with(|| s.canon(l)));
            let ok = if m == "parse" { bnd(l, v.a) && bnd(l, v.b) || ext } else { bnd(l, v.a) && (bnd(l, v.b) || ext) };
            if ok && best.map_or(true, |b| v.b < s.n[b].b) {
                best = Some(w)
            }
        }
        if let Some(w) = best {
            let v = s.n[w];
            l.retain(|t| !(v.a <= t.lo as i32 && t.hi as i32 <= v.b) && !(m == "fdrop" && t.hi as i32 > v.b));
            let p = l.partition_point(|t| (t.hi as i32) < v.b);
            l.insert(p, Tile { lo: v.a as i16, hi: v.b as i16, v: w as u16 });
            n += 1;
            continue;
        }
        if u - f > x && m != "nofrag" {
            let lim = u + if m == "fragopen" { 1 } else { 0 };
            let w =
                *s.at[f as usize].iter().filter(|&&i| s.n[i].b <= lim).max_by_key(|&&i| (s.n[i].b, s.n[i].a)).unwrap();
            l.push(Tile { lo: f as i16, hi: s.n[w].b as i16, v: w as u16 });
            n += 1;
            continue;
        }
        return n;
    }
}
fn windows(s: &Sch, l: &[Tile], u: i32, k: usize, m: &str, from: usize) -> Vec<Vec<Tile>> {
    let mut o = vec![];
    if m == "lastonly" {
        if !l.is_empty() {
            o.push(l[l.len().saturating_sub(k)..].to_vec())
        }
    } else if l.len() <= k {
        if !l.is_empty() && (m != "nopad" || l.len() == k) {
            o.push(l.to_vec())
        }
    } else {
        for i in from..=l.len() - k {
            o.push(l[i..i + k].to_vec())
        }
    }
    if u > 0 && m != "nou" && m != "lastonly" && (m != "nopad" || u as usize >= k) {
        o.push(
            ((u - k as i32).max(0)..u)
                .map(|y| Tile { lo: y as i16, hi: y as i16 + 1, v: s.un[y as usize] as u16 })
                .collect(),
        )
    }
    o
}
// best pointer one slot reaches from z in one cover (pointer without max; inner tiles of at most two eras); (z,
// lookups)
fn slot(s: &Sch, c: &[Tile], z0: i32, tgt: i32) -> (i32, i32) {
    let mut z = z0;
    let mut er = [-1, -1];
    let mut n = 0;
    for t in c {
        if z >= tgt {
            break;
        }
        if t.hi as i32 <= z || t.lo as i32 > z {
            continue;
        }
        let v = s.n[t.v as usize];
        if v.k != Kd::Era && !er.contains(&v.era) {
            if er[0] < 0 {
                er[0] = v.era
            } else if er[1] < 0 {
                er[1] = v.era
            } else {
                continue;
            }
        }
        z = t.hi as i32;
        n += 1
    }
    (z, n)
}

#[derive(Clone, Debug)]
struct C {
    e: i32,
    g: i32,
    l: i32,
    d: i32,
    x: i32,
    q: Vec<Row>,
    kw: usize,
    sn: i32,
    h: i32,
    grid: i32,
    r: i32,
    keep: i32,
    m: String,
}
#[derive(Clone, PartialEq, Eq, Hash)]
struct Ch {
    lane: Vec<Tile>,
    cov: Vec<(u32, i16)>,
    cert: Vec<u16>,
    fh: Vec<i16>,
    wm: i16,
} // after block t; fh[i]=F(t-i); wm = pruning mark used in block t
#[derive(Clone, PartialEq, Eq, Hash)]
struct Wd {
    s0: i16,
    t0: i16,
    sp: i16,
    br: bool,
    ck: Vec<i16>,
    clean: Vec<Tile>,
    rt: i16,
    wm: i16,
}
struct Tr {
    p: Option<Rc<Tr>>,
    s: String,
}
fn tr(p: &Option<Rc<Tr>>, s: String) -> Option<Rc<Tr>> {
    Some(Rc::new(Tr { p: p.clone(), s }))
}
fn show(p: &Option<Rc<Tr>>) -> String {
    let mut o = vec![];
    let mut q = p.clone();
    while let Some(x) = q {
        o.push(x.s.clone());
        q = x.p.clone()
    }
    o.reverse();
    o.join(" ")
}
#[derive(Default, Debug)]
struct St {
    chains: usize,
    states: usize,
    inv: Vec<String>,
    stuck: Option<String>,
    stuck_sync: Option<String>,
    slots: i32,
    lane: usize,
    win: i32,
    cov: usize,
    covblk: usize,
    frag: i32,
    dbl: Option<String>,
}
struct M<'a> {
    c: &'a C,
    s: Sch,
    ci: HashMap<Vec<Tile>, u32>,
    cv: Vec<Vec<Tile>>,
    nh: usize,
}
impl<'a> M<'a> {
    fn g(&self, t: i32) -> i32 {
        if self.c.m == "ggrow" && t >= self.c.h / 2 / self.c.e * self.c.e + self.c.g + self.c.e - 1 {
            self.c.g + self.c.e - 1
        } else {
            self.c.g
        }
    }
    fn close(&self, b: i32, t: i32) -> i32 {
        b * self.c.e + self.g(t)
    }
    fn av(&self, b: i32, t: i32) -> bool {
        t >= self.close(b, t) + self.c.l
            - match &*self.c.m {
                "early1" => 1,
                "early2" => 2,
                _ => 0,
            }
    }
    fn u(&self, t: i32) -> i32 {
        let mut u = 0;
        for tt in [t, (self.c.h / 2 / self.c.e * self.c.e + self.c.g + self.c.e - 2).min(t)] {
            while self.av(u + 1, tt) {
                u += 1
            }
        }
        u
    }
    fn fat(&self, ch: &Ch, t: i32, h: i32) -> i32 {
        ch.fh[((t - h) as usize).min(self.nh - 1)] as i32
    }
    fn f(&self, ch: &Ch, t: i32, h: i32) -> i32 {
        let f0 = self.fat(ch, t, h - self.c.d);
        if self.c.m == "noera" {
            f0
        } else {
            let j = self.s.era[(h / self.c.e) as usize] as usize;
            if j == 0 { f0 } else { f0.max(self.s.st[j] - self.c.q[j - 1].3) }
        }
    }
    // window low end for block t+1 given the chain after block t
    fn low(&self, ch: &Ch, t: i32) -> i32 {
        let c = self.c;
        let h = t + 1 - self.g(t + 1) - c.d
            + match &*c.m {
                "win1" => 1,
                "winD" => c.d,
                _ => 0,
            };
        self.fat(ch, t, h.min(t)).max(ch.wm as i32)
    }
    fn pend(&self, ch: &Ch, t: i32) -> Vec<u16> {
        let ea = if self.c.m == "certearly" { 1 } else { 0 };
        (0..self.s.n.len())
            .filter(|&i| {
                let v = self.s.n[i];
                v.b - v.a > self.c.sn
                    && t >= self.close(v.b, t) - ea
                    && !ch.cert.contains(&(i as u16))
                    && !under(&ch.lane, v.a, v.b)
            })
            .map(|i| i as u16)
            .collect()
    }
    fn next(&mut self, ch: &Ch, t0: i32, new: &[u16], st: &mut St) -> Ch {
        let c = self.c;
        let t = t0 + 1;
        let mut n = ch.clone();
        n.wm = self.low(ch, t0) as i16;
        n.cert.extend(new);
        n.cert.sort();
        let u = self.u(t);
        let cand: Vec<usize> = (0..self.s.n.len())
            .filter(|&i| {
                let v = self.s.n[i];
                v.k != Kd::Unit
                    && !(c.m == "skipera" && v.k == Kd::Era)
                    && v.b <= u
                    && (v.b - v.a <= c.sn || n.cert.contains(&(i as u16)))
            })
            .collect();
        place(&self.s, &mut n.lane, &cand, u, c.x, &c.m);
        let f = ff(&n.lane);
        let mut bad = |s: &str| {
            if !st.inv.iter().any(|x| x == s) {
                st.inv.push(s.into())
            }
        };
        let mut p = 0;
        for x in &n.lane {
            if x.lo != p || x.hi <= x.lo {
                bad("tiling")
            }
            p = x.hi;
            if !(x.lo..x.hi).all(|y| self.s.writes(x.v as usize, y as i32)) {
                bad("J-in-I")
            }
            let v = self.s.n[x.v as usize];
            if v.b > u || t < v.b * c.e + c.g {
                bad("closed")
            }
            if !ch.lane.contains(x) {
                if !cand.contains(&(x.v as usize)) || x.lo as i32 != v.a {
                    if x.lo < n.wm {
                        bad("frag-window")
                    }
                    st.frag = st.frag.max((x.hi - x.lo) as i32)
                }
                if x.hi - x.lo > 1 && ch.cov.iter().any(|y| self.cv[y.0 as usize].contains(x)) {
                    bad("returns")
                }
            }
        }
        if f < ch.fh[0] as i32 {
            bad("F-mono")
        }
        if u - f > c.x {
            bad("U-F")
        }
        if f > u {
            bad("F<=U")
        }
        if u > self.u(t0) && u - 1 < n.wm as i32 {
            bad("unit-window")
        }
        if c.sn >= 99 && (f != u || !self.s.canon(&n.lane)) {
            bad("native")
        }
        n.fh.pop();
        n.fh.insert(0, f as i16);
        let lo = (t - self.nh as i32) as i16;
        for x in n.cov.iter_mut() {
            if x.1 < lo {
                x.1 = lo
            }
        }
        let mut add = 0;
        for w in windows(&self.s, &n.lane, u, c.kw, &c.m, 0) {
            let id = match self.ci.get(&w) {
                Some(&i) => i,
                None => {
                    let i = self.cv.len() as u32;
                    self.cv.push(w.clone());
                    self.ci.insert(w, i);
                    i
                }
            };
            if !n.cov.iter().any(|x| x.0 == id) {
                n.cov.push((id, t as i16));
                add += 1
            }
        }
        {
            let listed = |lo: i32, hi: i32, era: bool| {
                n.cov.iter().any(|x| {
                    self.cv[x.0 as usize].iter().any(|y| {
                        y.lo as i32 == lo && y.hi as i32 == hi && (!era || self.s.n[y.v as usize].k == Kd::Era)
                    })
                })
            };
            for y in self.u(t0)..u {
                if !listed(y, y + 1, false) {
                    bad("T3")
                }
                let v = self.s.n[self.s.cl[y as usize]];
                if c.sn >= 99 && v.k == Kd::Era && !listed(v.a, v.b, true) {
                    bad("T4")
                }
            }
        }
        n.cov.sort();
        let ln = n.lane.clone();
        n.cert.retain(|&i| {
            let v = self.s.n[i as usize];
            !under(&ln, v.a, v.b)
        });
        st.covblk = st.covblk.max(add);
        n
    }
    fn live(&self, ch: &Ch, t: i32, st: &mut St, trc: &Option<Rc<Tr>>) {
        let f = self.f(ch, t, t);
        st.lane = st.lane.max(ch.lane.len());
        st.cov = st.cov.max(ch.cov.len());
        st.win = st.win.max((t + 1) / self.c.e + 1 - self.low(ch, t));
        if t % self.c.grid != 0 {
            return;
        }
        for (lim, sy) in [(t, false), (t - self.c.d, true)] {
            for c0 in 0..f {
                let mut z = c0;
                let mut k = 0;
                while z < f {
                    let mut b = z;
                    for x in &ch.cov {
                        if x.1 as i32 <= lim {
                            b = b.max(slot(&self.s, &self.cv[x.0 as usize], z, f).0)
                        }
                    }
                    if b == z {
                        break;
                    }
                    z = b;
                    k += 1
                }
                if z < f {
                    let r = if sy { &mut st.stuck_sync } else { &mut st.stuck };
                    if r.is_none() {
                        *r = Some(format!("h={} c={} z={} f={} [{}]", t, c0, z, f, show(trc)))
                    }
                } else if !sy {
                    st.slots = st.slots.max(k)
                }
            }
        }
    }
    fn succ(&mut self, ch: &Ch, t: i32, st: &mut St) -> Vec<(Vec<u16>, Ch)> {
        let p = self.pend(ch, t + 1);
        (0..1u32 << p.len())
            .map(|m| {
                let nw: Vec<u16> = (0..p.len()).filter(|&i| m >> i & 1 == 1).map(|i| p[i]).collect();
                let n = self.next(ch, t, &nw, st);
                (nw, n)
            })
            .collect()
    }
    fn exc(&mut self, ch: &Ch, t: i32, r: i32, st: &mut St) -> i16 {
        if r == 0 {
            return ch.wm;
        }
        let mut b = 0;
        for (_, n) in self.succ(ch, t, st) {
            b = b.max(self.exc(&n, t + 1, r - 1, st))
        }
        b
    }
}
fn check(c: &C, notes: bool) -> St {
    let mut st = St::default();
    let nh = (c.g + c.d + 1 + if c.m == "ggrow" { c.e } else { 0 }) as usize;
    let mut m = M { c, s: sch(&c.q), ci: HashMap::new(), cv: vec![], nh };
    let mu = |s: &str| c.m == s;
    let w0 = Wd { s0: -1, t0: 0, sp: -1, br: false, ck: vec![-1; nh], clean: vec![], rt: -1, wm: 0 };
    let mut lay: HashMap<Ch, (Option<Rc<Tr>>, HashMap<Wd, Option<Rc<Tr>>>)> = HashMap::new();
    lay.insert(
        Ch { lane: vec![], cov: vec![], cert: vec![], fh: vec![0; nh], wm: 0 },
        (None, HashMap::from([(w0, None)])),
    );
    let trace = !c.m.is_empty() || c.r > 0;
    for t0 in -1..c.h {
        let t = t0 + 1;
        let mut nx: HashMap<Ch, (Option<Rc<Tr>>, HashMap<Wd, Option<Rc<Tr>>>)> = HashMap::new();
        for (ch, (ct, ws)) in lay.iter() {
            st.chains += 1;
            st.states += ws.len();
            if t0 >= 0 {
                m.live(ch, t0, &mut st, ct)
            }
            let su = m.succ(ch, t0, &mut st);
            let mut tl: Vec<(Tile, i16)> = vec![];
            for x in &ch.cov {
                for y in &m.cv[x.0 as usize] {
                    if let Some(q) = tl.iter_mut().find(|q| q.0 == *y) {
                        q.1 = q.1.min(x.1)
                    } else {
                        tl.push((*y, x.1))
                    }
                }
            }
            tl.sort();
            let hs: Vec<i32> = ((t - m.g(t)).max(0)..t - 1).filter(|h| h % c.grid == 0).collect();
            let low = m.low(ch, t0);
            let exw = if c.r > c.keep { m.exc(ch, t0, c.r - c.keep, &mut st) } else { 0 };
            let mut out: Vec<(Wd, Option<Rc<Tr>>, bool)> = vec![]; // bool: first spend in this block
            if notes {
                for (w, wt) in ws {
                    let mut stack = vec![(w.clone(), wt.clone(), false)];
                    if c.r > 0 {
                        let mut v = w.clone();
                        if v.sp < 0 && (mu("cache") || mu("certfree")) {
                            v.rt = (t0 + c.r) as i16
                        }
                        v.wm = v.wm.max(exw);
                        if v != *w {
                            stack.push((v, if trace { tr(wt, format!("reorg@{}+{}", t0, c.r)) } else { None }, false))
                        }
                    }
                    while let Some((w, wt, fresh)) = stack.pop() {
                        if w.s0 < 0 {
                            let mut v = w.clone();
                            v.s0 = (t / c.e) as i16 + mu("s0late") as i16;
                            v.t0 = t as i16;
                            out.push((v, if trace { tr(&wt, format!("born@{}", t)) } else { None }, false));
                            out.push((w, wt, false));
                            continue;
                        }
                        let reach = |z0: i32, h: i32| {
                            let mut z = z0;
                            loop {
                                let mut b = z;
                                for (x, tm) in &tl {
                                    if *tm as i32 <= h
                                        && x.lo as i32 <= b + mu("gap") as i32
                                        && x.hi as i32 > b
                                        && !(w.sp >= x.lo
                                            && w.sp < x.hi
                                            && m.s.writes(x.v as usize, w.sp as i32)
                                            && !w.clean.contains(x)
                                            && !fresh)
                                    {
                                        b = x.hi as i32
                                    }
                                }
                                if b == z {
                                    return z;
                                }
                                z = b
                            }
                        };
                        let mut top: Vec<i32> = hs
                            .iter()
                            .map(|&h| {
                                let mut z = -1;
                                if w.t0 as i32 <= h {
                                    z = w.s0 as i32
                                }
                                z = z.max(w.ck[(t0 - h) as usize] as i32);
                                if mu("port0") {
                                    z = 99
                                }
                                if z < 0 { -1 } else { reach(z, h) }
                            })
                            .collect();
                        if mu("porth") {
                            let b = top.iter().cloned().max().unwrap_or(-1);
                            for z in top.iter_mut() {
                                *z = b
                            }
                        }
                        for (i, &h) in hs.iter().enumerate() {
                            if top[i] < 0 || top[i] < m.f(ch, t0, h) {
                                continue;
                            }
                            let e = h / c.e;
                            let j = m.s.era[e as usize];
                            let late = mu("latebridge") && j == 0 && h < (m.s.st[1] - c.q[0].3) * c.e + 1;
                            let br = e >= m.s.st[j as usize + 1] - c.q[j as usize].3 && !late;
                            if w.sp < 0 {
                                let mut v = w.clone();
                                v.sp = e as i16;
                                v.br = br;
                                stack.push((
                                    v,
                                    if trace { tr(&wt, format!("spend@{}(h={})", t, h)) } else { None },
                                    true,
                                ))
                            } else {
                                let j1 = m.s.era[w.sp as usize];
                                let conf = j == j1 || (j1 + 1 == j && w.br) || (j + 1 == j1 && br && !mu("oneway"));
                                if !conf || (!fresh && (w.sp as i32) < low.max(w.wm as i32)) {
                                    st.dbl = Some(format!("{} spend2@{}(h={}) certs[{}]", show(&wt), t, h, show(ct)));
                                    return st;
                                }
                            }
                        }
                        let mut v = w;
                        let b = top.iter().cloned().max().unwrap_or(-1);
                        let b = if b >= 0 && mu("ckplus") { b + 1 } else { b };
                        let nb = v.ck[0].max(b.min(90) as i16);
                        v.ck.pop();
                        v.ck.insert(0, nb);
                        let lo = (t - nh as i32) as i16;
                        if v.t0 < lo {
                            v.t0 = lo
                        }
                        if v.wm as i32 <= low {
                            v.wm = 0
                        }
                        out.push((v, wt, fresh))
                    }
                }
            }
            for (nw, n) in su {
                let en = nx.entry(n).or_insert_with(|| {
                    (
                        if nw.is_empty() {
                            ct.clone()
                        } else {
                            tr(
                                ct,
                                format!(
                                    "{}:{:?}",
                                    t,
                                    nw.iter().map(|&i| (m.s.n[i as usize].a, m.s.n[i as usize].b)).collect::<Vec<_>>()
                                ),
                            )
                        },
                        HashMap::new(),
                    )
                });
                for (w, wt, fresh) in &out {
                    let mut v = w.clone();
                    if *fresh {
                        let sp = v.sp as i32; // tiles fixed before this spend lack its key
                        for (x, _) in &tl {
                            if x.lo as i32 <= sp && sp < x.hi as i32 {
                                v.clean.push(*x)
                            }
                        }
                        for &i in &m.s.at[sp as usize] {
                            let y = m.s.n[i];
                            let nat = y.b - y.a <= c.sn;
                            let rt = v.rt as i32;
                            if (nat && (y.b <= m.u(t0) || mu("cache") && m.av(y.b, rt)))
                                || (!nat
                                    && (ch.cert.contains(&(i as u16))
                                        || nw.contains(&(i as u16))
                                        || mu("certfree") && rt >= m.close(y.b, rt)))
                            {
                                v.clean.push(Tile { lo: y.a as i16, hi: y.b as i16, v: i as u16 })
                            }
                        }
                        v.clean.sort();
                        v.clean.dedup();
                        v.rt = -1
                    } else if v.rt as i32 <= t {
                        v.rt = -1
                    }
                    en.1.entry(v).or_insert_with(|| wt.clone());
                }
            }
        }
        lay = nx
    }
    st
}
fn line(c: &C, notes: bool) -> String {
    let s = check(c, notes);
    let idle = c.q.iter().map(|r| r.3).min().unwrap() * c.e >= c.g + c.l + c.d + c.x * c.e;
    format!(
        "m={} E{} G{} L{} D{} X{} Q[{}] k{} Sn{} H{} grid{} r{}/{} idle={} | chains={} states={} inv={:?} slots={} lane={} win={} cov={} covblk={} frag={} stuck={} sync={} {}",
        c.m,
        c.e,
        c.g,
        c.l,
        c.d,
        c.x,
        c.q[..3].iter().map(|r| format!("{}{}:{}b{}", r.0, r.1, r.2, r.3)).collect::<Vec<_>>().join(","),
        c.kw,
        c.sn,
        c.h,
        c.grid,
        c.r,
        c.keep,
        idle,
        s.chains,
        s.states,
        s.inv,
        s.slots,
        s.lane,
        s.win,
        s.cov,
        s.covblk,
        s.frag,
        s.stuck.unwrap_or("no".into()),
        s.stuck_sync.unwrap_or("no".into()),
        s.dbl.map(|x| "DOUBLE ".to_string() + &x).unwrap_or(if notes { "safe" } else { "-" }.into())
    )
}
fn runall(mut j: Vec<(C, bool)>, th: usize) {
    j.reverse();
    let q = std::sync::Mutex::new(j);
    std::thread::scope(|s| {
        for _ in 0..th {
            s.spawn(|| {
                loop {
                    let c = match q.lock().unwrap().pop() {
                        Some(c) => c,
                        None => break,
                    };
                    println!("{}", line(&c.0, c.1));
                }
            });
        }
    });
}
fn qs(v: &[(i32, i32)], b: i32) -> Vec<Row> {
    let mut q: Vec<Row> = v.iter().map(|&s| row(s, b)).collect();
    for _ in 0..12 {
        q.push(row((2, 2), b))
    }
    q
}
fn mc(mode: &str, ne: i32, th: usize) {
    let base =
        C { e: 2, g: 2, l: 0, d: 1, x: 1, q: qs(&[], 1), kw: 3, sn: 1, h: 0, grid: 1, r: 0, keep: 0, m: "".into() };
    let mut j = vec![];
    if mode == "mut" {
        for m in [
            "", "parse", "fdrop", "fragopen", "nofrag", "nocanon", "nou", "nopad", "lastonly", "early1", "early2",
            "certearly", "noera", "oneway", "latebridge", "win1", "winD", "ggrow", "gap", "ckplus", "s0late", "porth",
            "port0",
        ] {
            for (e, g, l, d, x, b) in [(2, 3, 0, 1, 1, 1), (3, 2, 0, 1, 1, 2), (3, 3, 1, 1, 0, 1)] {
                for q in [vec![], vec![(1, 1)], vec![(1, 3), (1, 1)]] {
                    j.push((C { m: m.into(), e, g, l, d, x, q: qs(&q, b), h: ne * e, ..base.clone() }, true))
                }
            }
        }
        for q in [vec![(1, 3), (1, 1)], vec![(1, 3), (1, 2)]] {
            j.push((C { m: "QltB".into(), e: 1, g: 2, x: 3, q: qs(&q, 3), h: ne, ..base.clone() }, true))
        }
        for q in [vec![], vec![(1, 1)]] {
            j.push((C { m: "skipera".into(), sn: 99, q: qs(&q, 1), h: ne * 2, ..base.clone() }, true))
        }
        for r in 1..4 {
            for keep in 0..4 {
                j.push((C { r, keep, g: 3, h: ne * 2, ..base.clone() }, true))
            }
            for l in 0..4 {
                j.push((C { r, keep: r, l, m: "cache".into(), h: ne * 2, ..base.clone() }, true));
                j.push((C { r, keep: r, l, m: "certfree".into(), h: ne * 2, ..base.clone() }, true))
            }
        }
    } else {
        let tm: Vec<(i32, i32, i32, i32, i32)> = if mode.contains("scale") {
            vec![(8, 2, 1, 3, 1), (8, 3, 1, 1, 1)]
        } else {
            vec![(1, 2, 0, 0, 1), (1, 3, 0, 1, 1), (2, 3, 1, 1, 1), (3, 3, 0, 1, 1), (4, 4, 0, 1, 2)]
        };
        let sh = [(1, 1), (1, 2), (2, 1), (3, 1), (1, 3), (2, 2), (3, 2), (2, 3)];
        let mut tabs: Vec<Vec<Row>> = vec![];
        for s1 in sh {
            for s2 in sh {
                for s3 in [(1, 1), (2, 1), (2, 2)] {
                    for (b1, b2) in [(0, 0), (1, 2), (2, 1), (3, 3)] {
                        let r = |s: (i32, i32), b: i32| row(s, b.min(bl(s.0, s.1)));
                        let mut q = vec![r(s1, b1), r(s2, b2)];
                        for _ in 0..12 {
                            q.push(r(s3, b1))
                        }
                        if q[0].2 + q[1].2 >= ne - 1 && s3 != (1, 1)
                            || q[0].2 >= ne - 1 && s2 != (1, 1)
                            || mode.contains("scale")
                                && (b1 != 3
                                    || s3 == (2, 2)
                                    || q[0].2 < 3
                                    || q[1].2 < 3
                                    || q[0].2 + q[1].2 < ne - 1 && s3 == (1, 1))
                        {
                            continue;
                        }
                        tabs.push(q)
                    }
                }
            }
        }
        for q in &tabs {
            for (e, g, l, d, grid) in tm.clone() {
                for x in 0..3 {
                    for (sn, kw) in [(1, 2), (2, 3), (99, 3)] {
                        if mode.contains("scale") && x != 2 {
                            continue;
                        }
                        j.push((
                            C { e, g, l, d, x, q: q.clone(), kw, sn, grid, h: ne * e + g + l, ..base.clone() },
                            mode.starts_with("full"),
                        ))
                    }
                }
            }
        }
    }
    eprintln!("jobs {}", j.len());
    runall(j, th)
}

// Real parameters in units of 512 blocks: E=8, G=1, fin+lag=2, D_s=4, width 7. delay(node)= units after close+fin+lag,
// or NEVER.
const NEVER: i32 = 1 << 28;
struct Rn(u64);
impl Rn {
    fn n(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn f(&mut self) -> f64 {
        (self.n() >> 11) as f64 / (1u64 << 53) as f64
    }
}
#[derive(Default, Clone)]
struct R {
    h1: i32,
    h2: i32,
    h1c: i32,
    dip: f64,
    lane: usize,
    lk1: usize,
    lk252: usize,
    sl252: i32,
    slall: i32,
    win: f64,
    winav: f64,
    gb: f64,
    cov: usize,
    covblk: usize,
    adm: usize,
    frag: usize,
    rep: usize,
    era: bool,
    ep: i32,
}
fn sim(s: &Sch, q: &[Row], sn: i32, x: i32, m: &str, dl: &[i32], ne: i32, warm: i32, fast: bool) -> R {
    let (e, g, l, d, kw) = (8, 1, 2, 4, 7usize);
    let mut r = R { h1: 9999, h2: 9999, h1c: 9999, ep: ne, ..Default::default() };
    let tn = ne * e;
    let mut arr: Vec<Vec<usize>> = vec![vec![]; tn as usize + 1];
    for (i, v) in s.n.iter().enumerate() {
        if v.k == Kd::Unit {
            continue;
        }
        let a = v.b * e + g + l + if v.b - v.a <= sn { 0 } else { dl[i] };
        if a <= tn {
            arr[a as usize].push(i)
        }
    }
    let mut lane: Vec<Tile> = vec![];
    let mut cand: Vec<usize> = vec![];
    let mut fh = vec![];
    let mut seen: HashSet<Vec<Tile>> = HashSet::new();
    let mut qu: Vec<Vec<Vec<Tile>>> = vec![];
    let mut lh: Vec<Rc<Vec<Tile>>> = vec![];
    let mut cur = Rc::new(vec![]);
    let mut r1: Vec<i32> = (0..=ne + 1).collect();
    let mut lab: HashSet<u16> = HashSet::new();
    let mut cnt = 0;
    let mut pu = 0;
    for t in 0..=tn {
        let u = ((t - g - l).max(0)) / e;
        let mut nw = vec![];
        if !arr[t as usize].is_empty() || u != pu {
            cand.extend(&arr[t as usize]);
            let old = lane.clone();
            let n = place(s, &mut lane, &cand, u, x, m);
            cand.retain(|&i| !under(&lane, s.n[i].a, s.n[i].b));
            pu = u;
            if n > 0 {
                cur = Rc::new(lane.clone())
            }
            let p = old.iter().zip(lane.iter()).take_while(|(a, b)| a == b).count();
            for y in &lane[p..] {
                if !old[p.min(old.len())..].contains(y) {
                    r.adm += 1;
                    if y.lo as i32 != s.n[y.v as usize].a {
                        r.frag += 1
                    }
                    if !lab.insert(y.v) {
                        r.rep += 1
                    }
                }
            }
            if !fast {
                for w in windows(s, &lane, u, kw, m, p.saturating_sub(kw).min(lane.len().saturating_sub(kw))) {
                    if seen.insert(w.clone()) {
                        nw.push(w)
                    }
                }
                r.covblk = r.covblk.max(nw.len())
            }
        }
        let f = ff(&lane);
        assert!(u - f <= x && f <= u);
        fh.push(f);
        qu.push(nw);
        lh.push(cur.clone());
        if t < g + d {
            continue;
        }
        let ls = &lh[(t - d) as usize];
        let ep = t / e;
        let j = s.era[ep as usize] as usize;
        let f0 = fh[(t - d) as usize];
        let fr = if j > 0 { f0.max(s.st[j] - q[j - 1].3) } else { f0 };
        if fr > f0 {
            r.era = true
        }
        let ch = t == g + d || !Rc::ptr_eq(ls, &lh[(t - d - 1) as usize]) || !qu[(t - d) as usize].is_empty();
        for c in &qu[(t - d) as usize] {
            for z in c[0].lo as i32..c[c.len() - 1].hi as i32 {
                let y = slot(s, c, z, 9999).0;
                if y > r1[z as usize] {
                    r1[z as usize] = y
                }
            }
        }
        let low = fh[(t - g - d) as usize];
        let w = (t + 1) as f64 / e as f64 - low as f64;
        r.win = r.win.max(w);
        let mut by = 0.;
        for y in low..=ep {
            let jj = s.era[y as usize] as usize;
            let fr = if y == ep { ((t + 1 - ep * e) as f64) / e as f64 } else { 1. };
            by += fr * if y >= s.st[jj + 1] - q[jj].3 { 80. } else { 48. }
        }
        r.gb = r.gb.max(by * 0.06144);
        if ep < warm {
            continue;
        }
        cnt += 1;
        r.winav += w;
        let k = ls.len().saturating_sub(kw);
        let mut hc = 0;
        for i in k..ls.len() {
            if slot(s, &ls[i..], ls[i].lo as i32, fr).0 >= fr {
                hc = fr - ls[i].lo as i32;
                break;
            }
        }
        if hc < 252 {
            r.dip += 1.
        }
        if !ch {
            continue;
        }
        r.h1c = r.h1c.min(hc);
        r.lane = r.lane.max(ls.len());
        let lk = |a: i32| ls.iter().filter(|y| y.hi as i32 > fr - a).count();
        r.lk1 = r.lk1.max(lk(103));
        r.lk252 = r.lk252.max(lk(252));
        if fast {
            continue;
        }
        let mut c = fr;
        while c > 0 && r1[c as usize - 1] >= fr {
            c -= 1
        }
        if c > 0 {
            r.h1 = r.h1.min(fr - c)
        }
        let c1 = c;
        while c > 0 && r1[c as usize - 1] >= c1 {
            c -= 1
        }
        if c > 0 {
            r.h2 = r.h2.min(fr - c)
        }
        let sl = |mut z: i32| {
            let mut n = 0;
            while z < fr {
                let y = r1[z as usize];
                assert!(y > z, "STUCK");
                z = y;
                n += 1
            }
            n
        };
        r.sl252 = r.sl252.max(sl((fr - 252).max(0)));
        r.slall = r.slall.max(sl(0));
    }
    r.cov = seen.len();
    r.winav /= cnt as f64;
    r.dip /= cnt as f64;
    r
}
fn pr(n: &str, r: &R) {
    println!(
        "{:30} H1={} H1lane={} H2={} dip={:.3} lookups(103)={} (252)={} lane={} slots(252)={} all={} win={:.2} avg={:.2} GB={:.1} cov/ep={:.2} maxblk={} adm/ep={:.2} frag/ep={:.3} rep/ep={:.3} eraTerm={}",
        n,
        r.h1,
        r.h1c,
        r.h2,
        r.dip,
        r.lk1,
        r.lk252,
        r.lane,
        r.sl252,
        r.slall,
        r.win,
        r.winav,
        r.gb,
        r.cov as f64 / r.ep as f64,
        r.covblk,
        r.adm as f64 / r.ep as f64,
        r.frag as f64 / r.ep as f64,
        r.rep as f64 / r.ep as f64,
        r.era
    )
}
fn real(it: usize) {
    let q: Vec<Row> = vec![(4, 5, 126, 3); 14];
    let s = sch(&q);
    let n = s.n.len();
    let len = |i: usize| s.n[i].b - s.n[i].a;
    let (ne, wm) = (126 * 12, 126 * 10);
    pr("all native", &sim(&s, &q, 126, 2, "", &vec![0; n], ne, wm, false));
    let (ne, wm) = (126 * 5, 126 * 3);
    for m in ["", "nocanon"] {
        for sn in [1, 3, 6, 21, 56] {
            pr(&format!("{} Sn{} no certs", m, sn), &sim(&s, &q, sn, 2, m, &vec![NEVER; n], ne, wm, false))
        }
        for dd in [0, 4, 8, 16, 17, 24, 40, 80, 320] {
            pr(&format!("{} Sn1 delay {}/8 ep", m, dd), &sim(&s, &q, 1, 2, m, &vec![dd; n], ne, wm, false))
        }
        for c in [64, 32, 16, 8, 4] {
            let dl: Vec<i32> = (0..n).map(|i| len(i) * 8 / c).collect();
            pr(&format!("{} Sn1 delay len/{}", m, c), &sim(&s, &q, 1, 2, m, &dl, ne, wm, false))
        }
        let dl: Vec<i32> = (0..n).map(|i| if s.n[i].k == Kd::Era && s.n[i].era == 0 { NEVER } else { 0 }).collect();
        pr(&format!("{} Sn1 era 0 never", m), &sim(&s, &q, 1, 2, m, &dl, ne, wm, false));
        let dl: Vec<i32> = (0..n).map(|i| if s.n[i].k == Kd::Era { NEVER } else { 0 }).collect();
        pr(&format!("{} Sn1 eras never", m), &sim(&s, &q, 1, 2, m, &dl, ne, wm, false));
    }
    for x in [0, 1, 3, 7] {
        pr(
            &format!("X={} Sn1 no certs", x),
            &sim(&s, &vec![row((4, 5), 3.max(x + 1)); 14], 1, x, "", &vec![NEVER; n], ne, wm, false),
        )
    }
    let dl: Vec<i32> = (0..n).map(|i| (126 * 4 * 8 - s.n[i].b * 8).max(0)).collect();
    pr("all certs at epoch 504", &sim(&s, &q, 1, 2, "", &dl, ne, wm, false));
    let dl: Vec<i32> = (0..n).map(|i| if len(i) > 3 { NEVER } else { (126 * 4 * 8 - s.n[i].b * 8).max(0) }).collect();
    pr("small certs at epoch 504", &sim(&s, &q, 1, 2, "", &dl, ne, wm, false));
    // random delays and random era tables; extremes
    let mut g = Rn(88172645463325252);
    let sh = [(4, 5), (4, 4), (3, 5), (4, 3), (2, 5), (4, 1), (1, 2), (2, 1), (2, 2), (3, 4), (1, 5)];
    for var in 0..2 {
        let mut w = R { h1: 9999, h2: 9999, h1c: 9999, ep: ne, ..Default::default() };
        for _ in 0..it {
            let mut qq = vec![];
            let mut tot = 0;
            while tot < ne + 5 {
                let (a, b) = if var == 0 { (4, 5) } else { sh[g.n() as usize % sh.len()] };
                let ql = bl(a, b);
                qq.push((a, b, ql, 3 + if var == 1 && ql > 5 { (g.n() % 3) as i32 } else { 0 }));
                tot += ql
            }
            let ss = sch(&qq);
            let pn = g.f();
            let sc = (g.f() * 8.).exp();
            let dl: Vec<i32> =
                (0..ss.n.len()).map(|_| if g.f() < pn * pn { NEVER } else { (sc * g.f()) as i32 }).collect();
            let sn = [1, 2, 3, 6, 21, 126][g.n() as usize % 6];
            let r = sim(&ss, &qq, sn, 2, "", &dl, ne, wm, false);
            w.h1 = w.h1.min(r.h1);
            w.h1c = w.h1c.min(r.h1c);
            w.h2 = w.h2.min(r.h2);
            w.lk1 = w.lk1.max(r.lk1);
            w.lk252 = w.lk252.max(r.lk252);
            w.lane = w.lane.max(r.lane);
            w.sl252 = w.sl252.max(r.sl252);
            w.slall = w.slall.max(r.slall);
            w.win = w.win.max(r.win);
            w.winav = w.winav.max(r.winav);
            w.gb = w.gb.max(r.gb);
            w.cov = w.cov.max(r.cov);
            w.covblk = w.covblk.max(r.covblk);
            w.adm = w.adm.max(r.adm);
            w.frag = w.frag.max(r.frag);
            w.rep = w.rep.max(r.rep);
            w.era |= r.era;
            w.dip = w.dip.max(r.dip)
        }
        pr(&format!("worst of {} random, {}", it, ["fixed eras", "random shapes"][var]), &w)
    }
    // hill climbing on certificate times
    let (ne, wm) = (126 * 2 + 10, 126);
    for obj in 0..5 {
        let mut dl = vec![NEVER; n];
        let sc = |r: &R| match obj {
            0 => r.lk1 as i64,
            1 => -(r.h1c as i64),
            2 => r.cov as i64,
            3 => r.rep as i64,
            _ => -(r.h1 as i64),
        };
        let fast = obj != 2 && obj != 4;
        let mut br = sim(&s, &q, 1, 2, "", &dl, ne, wm, fast);
        let c: Vec<usize> = (0..n).filter(|&i| len(i) > 1 && s.n[i].b < ne).collect();
        for _ in 0..it * (if fast { 40 } else { 10 }) {
            let mut d2 = dl.clone();
            for _ in 0..1 + g.n() % 3 {
                let i = c[g.n() as usize % c.len()];
                d2[i] = match g.n() % 4 {
                    0 => NEVER,
                    1 => (g.n() % 32) as i32,
                    2 => (g.n() % 4 * 8) as i32,
                    _ => (g.n() % 400) as i32,
                }
            }
            let r = sim(&s, &q, 1, 2, "", &d2, ne, wm, fast);
            if sc(&r) >= sc(&br) {
                br = r;
                dl = d2
            }
        }
        pr(
            &format!("climb {}", ["lookups", "lane horizon", "covers", "repeats", "horizon"][obj]),
            &sim(&s, &q, 1, 2, "", &dl, ne, wm, false),
        )
    }
}

// trace for differential tests: one line per block that changes something
fn trace(seed: i64) {
    let sh = [(4, 5), (2, 2), (1, 2), (3, 3), (4, 1), (2, 4)];
    let q: Vec<Row> = (0..12)
        .map(|j| {
            let (a, b) = sh[((seed + j * j) % 6) as usize];
            (a, b, bl(a, b), 3)
        })
        .collect();
    let s = sch(&q);
    let sn = [1, 2, 3, 6, 126][(seed % 5) as usize];
    let x = (seed % 4) as i32;
    let ne = s.st[12].min(200);
    let mut lane: Vec<Tile> = vec![];
    let mut pu = 0;
    let nm = |t: &Tile| {
        let v = s.n[t.v as usize];
        format!("{}-{}@{}", v.a, v.b, t.lo)
    };
    let mut dir: HashSet<Tile> = HashSet::new();
    for t in 0..ne * 8 {
        let u = (t - 3).max(0) / 8;
        let cand: Vec<usize> = (0..s.n.len())
            .filter(|&i| {
                let v = s.n[i];
                let h = (v.a as i64 * 7919 + v.b as i64 * 104729 + seed * 31337) % 97;
                v.k != Kd::Unit
                    && v.b <= u
                    && (v.b - v.a <= sn || (h < 80 && t as i64 >= v.b as i64 * 8 + 1 + h * (seed % 3)))
            })
            .collect();
        let old = lane.clone();
        place(&s, &mut lane, &cand, u, x, "");
        let mut w = windows(&s, &lane, u, 7, "", 0);
        let uw = if u > 0 { w.pop() } else { None };
        w.retain(|c| c.iter().any(|y| !old.contains(y)));
        let mut d: Vec<Tile> = lane.iter().filter(|y| !old.contains(y)).cloned().collect();
        if u > pu {
            let c = uw.unwrap();
            d.push(*c.last().unwrap());
            w.push(c)
        }
        pu = u;
        d.retain(|y| dir.insert(*y));
        if !w.is_empty() {
            println!(
                "{} F={} covers={} dir={}",
                t,
                ff(&lane),
                w.iter().map(|c| c.iter().map(nm).collect::<Vec<_>>().join(",")).collect::<Vec<_>>().join(";"),
                d.iter().map(nm).collect::<Vec<_>>().join(",")
            )
        }
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() < 3 || a.len() < 4 && a[1] != "real" && a[1] != "trace" {
        eprintln!("usage: listing real|trace N, or listing MODE EPOCHS THREADS");
        std::process::exit(2)
    }
    if a[1] == "real" {
        real(a[2].parse().unwrap())
    } else if a[1] == "trace" {
        trace(a[2].parse().unwrap())
    } else {
        mc(&a[1], a[2].parse().unwrap(), a[3].parse().unwrap())
    }
}

// rustc -O --edition 2021 node_model.rs
// Explicit-state check with unit tiles (mode 0) and pair tiles (mode 1). Node state is incremental, pruned and rewound
// on reorgs.
// Pointer Z in half epochs: a spend mined at y with expiry x has position y+x. args: mode E L fin grid K NE notes cks
// mut
use std::collections::HashSet;
#[derive(Clone, Hash, PartialEq, Eq, Debug)]
struct V {
    born: [i8; 2],
    sp: [(i8, i8); 2],
    ck: [(i8, u8, i8); 2],
    tile: [u8; 9],
    pt: [u8; 5],
    nt: i8,
    t: i8,
}
#[derive(Clone, Hash, PartialEq, Eq, Debug)]
struct S {
    v: V,
    fz: i8,
    set: [u8; 9],
    ps: [u8; 5],
    have: u16,
    pend: u8,
    op: bool,
    or: Option<Box<V>>,
}
struct P {
    md: i8,
    e: i8,
    l: i8,
    fin: i8,
    g: i8,
    k: i8,
    ne: i8,
    nn: usize,
    nck: usize,
    m: String,
}
impl P {
    fn is(&self, s: &str) -> bool {
        self.m == s
    }
    fn i(&self, s: &str) -> i8 {
        (self.m == s) as i8
    }
    fn u(&self, h: i8) -> i8 {
        ((h - self.l + 2 * self.i("early_tile")).div_euclid(self.e)).max(0)
    }
    fn st(&self) -> i8 {
        if self.md == 0 { 2 } else { 1 }
    }
    fn rd(&self, z: u32, lo: i8, hi: i8) -> u32 {
        if z >> lo.max(0) != 0 { 1 << hi } else { 0 }
    }
    fn catch(&self, v: &V, live: &S, h: i8, n: usize, mut z: u32) -> u32 {
        let (u, b) = (self.u(h), 1u8 << n);
        let gp = self.st() * self.i("cu_gap");
        loop {
            let o = z;
            let mut w = z;
            for _ in 0..2 {
                let q = w;
                if self.md == 0 {
                    for y in 0..u + self.i("cu_open") {
                        let t = if y < u { v.tile[y as usize] } else { snap(self, live, h, y) };
                        let t = if self.is("tile_no_y") {
                            (0..u).map(|a| v.tile[a as usize]).fold(t, |a, c| a & c)
                        } else {
                            t
                        };
                        if t & b == 0 {
                            w |= self.rd(q, 2 * y - gp, 2 * y + 2)
                        }
                    }
                } else {
                    for i in 0..u / 2 {
                        let t = v.pt[i as usize];
                        if t & b == 0 {
                            w |= self.rd(q, 4 * i - 1 - gp, 4 * i + 3 + self.i("pair_end"))
                        }
                    }
                }
            }
            if self.is("cu_over") {
                w |= w << self.st() & 0xfffff
            }
            z = down(w);
            if z == o {
                return z;
            }
        }
    }
    fn reach(&self, s: &S, h: i8, n: usize) -> u32 {
        let v = &s.v;
        let u = self.u(h);
        let mut z = 0u32;
        let bn = v.born[n];
        let mut s0 = -1;
        if bn >= 0 && (bn <= h || self.is("no_incl")) {
            s0 = bn / self.e
        }
        if let Some(o) = &s.or {
            if self.is("stale_forest") && o.born[n] >= 0 && bn < 0 {
                s0 = o.born[n] / self.e
            }
        }
        if s0 >= 0 {
            z |= 1 << 2 * s0
        }
        let mut c = 0u32;
        for &(t, m, q) in &v.ck {
            if t >= 0 && t <= h && (m as usize == n || self.is("ck_mk") && bn >= 0) {
                c |= 1 << q
            }
        }
        if !self.is("no_cu") {
            let any = self.is("port_no_lam");
            let base = z | c;
            for st in 0..=2 * self.ne {
                if st % self.st() != 0 {
                    continue;
                }
                if !(base >> st != 0
                    || any
                    || s0 >= 0 && (self.is("port_s_free") || self.is("port_s_gt") && st <= 2 * s0 + self.st()))
                {
                    continue;
                }
                let mut pz = 0;
                for m in 0..self.nn {
                    if m == n || self.is("port_mk") {
                        pz |= self.catch(v, s, h, m, 1 << st);
                        for h2 in 0..s.v.t {
                            if h2 > 0 && self.u(h2) == self.u(h2 - 1) && !self.is("cu_open") {
                                continue;
                            }
                            pz |= self.catch(v, s, h, m, self.catch(v, s, h2, m, 1 << st))
                        }
                        if let Some(o) = &s.or {
                            if self.is("stale_X") {
                                pz |= self.catch(v, s, h, m, self.catch(o, s, o.t - 1, m, 1 << st))
                            }
                        }
                    }
                }
                if self.is("port_loop") {
                    pz = 0xfffff
                }
                c |= pz
            }
        }
        z |= c;
        for _ in 0..self.k {
            let q = z;
            for y in (u - self.k).max(0)..u + self.i("rd_open") {
                let t = if y < u { v.tile[y as usize] } else { snap(self, s, h, y) };
                if t >> n & 1 == 0 {
                    z |= self.rd(q, 2 * y - self.st() * self.i("rd_gap"), 2 * y + 2)
                }
            }
        }
        z
    }
    fn ok(&self, s: &S, h: i8, x: i8, n: usize, z: u32) -> bool {
        let (f, e) = (self.u(h), s.v.t / self.e);
        let exact = !self.is("var_shape");
        if f < x - 1 - self.i("old_anchor") || f > x || exact && f > x - 1 {
            return false;
        }
        if z >> (2 * f - self.st() * self.i("z_short")).max(0) == 0 {
            return false;
        }
        for y in f..=e.min(x) {
            if y < e && self.is("no_back") {
                continue;
            }
            let st = s.set[y as usize] & !if self.is("in_block") && y == e { s.pend } else { 0 };
            if s.have >> y & 1 == 1 && st >> n & 1 == 1 {
                return false;
            }
            assert!(s.have >> y & 1 == 1 || !self.m.is_empty(), "probe of a pruned set {:?}", s)
        }
        true
    }
    fn file(&self, s: &mut S, f: i8, x: i8, n: usize, on: bool, t: i8) {
        let e = t / self.e;
        let y = if self.is("file_anchor") {
            f
        } else if self.is("file_exp") {
            x
        } else {
            e
        };
        let b = 1u8 << n;
        let w = |a: &mut u8| if on { *a |= b } else { *a &= !b };
        if y <= x {
            w(&mut s.set[y as usize])
        }
        if self.md > 0 && (x & !1 >= f || !on) && !(self.is("pair_mined") && e % 2 == 1) {
            w(&mut s.ps[x as usize / 2])
        }
    }
}
fn down(w: u32) -> u32 {
    if w == 0 { 0 } else { (2u32 << (31 - w.leading_zeros())) - 1 }
}
fn snap(p: &P, s: &S, h: i8, y: i8) -> u8 {
    (0..2)
        .filter(|&n| {
            let t = s.v.sp[n].0;
            t >= 0 && t <= h && t / p.e == y
        })
        .map(|n| 1 << n)
        .sum()
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() < 10 {
        eprintln!("usage: node_model mode E L fin grid K NE notes cks [mut]");
        std::process::exit(2)
    }
    let n = |i: usize| a[i].parse::<i8>().unwrap();
    let p = P {
        md: n(1),
        e: n(2),
        l: n(3),
        fin: n(4),
        g: n(5),
        k: n(6),
        ne: n(7),
        nn: n(8) as usize,
        nck: n(9) as usize,
        m: a.get(10).cloned().unwrap_or_default(),
    };
    let s0 = S {
        v: V { born: [-1; 2], sp: [(-1, 0); 2], ck: [(-1, 0, 0); 2], tile: [0; 9], pt: [0; 5], nt: 0, t: 0 },
        fz: -1,
        set: [0; 9],
        ps: [0; 5],
        have: !0,
        pend: 0,
        op: false,
        or: None,
    };
    let mut seen = HashSet::new();
    let mut q = vec![s0.clone()];
    seen.insert(s0);
    let (mut tries, mut live, mut dead, mut ro) = (0u64, 0u64, 0u64, 0u64);
    let tm = p.e * p.ne;
    while let Some(s) = q.pop() {
        let t = s.v.t;
        let e = t / p.e;
        let mut nx = vec![];
        if !s.op {
            for d in 1..=p.fin + 1 {
                let r = t - d;
                if r <= s.fz || r < 0 {
                    break;
                } // fork: blocks r..t-1 leave; never below the finalised height
                let mut w = s.clone();
                ro += 1;
                if p.m.starts_with("stale") {
                    if w.or.is_some() {
                        continue;
                    }
                    w.or = Some(Box::new(s.v.clone()))
                }
                for n in 0..2 {
                    let (h, x) = w.v.sp[n];
                    if h >= r {
                        if !p.is("no_undo") {
                            p.file(&mut w, (x - 1).max(0), x, n, false, h);
                            if p.m.starts_with("file") {
                                for y in 0..9 {
                                    w.set[y] &= !(1 << n)
                                }
                            }
                        }
                        w.v.sp[n] = (-1, 0)
                    }
                    if w.v.born[n] >= r {
                        w.v.born[n] = -1
                    }
                    if w.v.ck[n].0 >= r && !p.is("ck_no_rewind") {
                        w.v.ck[n] = (-1, 0, 0)
                    }
                }
                if !p.is("tile_no_rewind") {
                    let u = p.u(r - 1);
                    for y in u..w.v.nt {
                        w.v.tile[y as usize] = 0
                    }
                    for i in (u + p.i("pair_early")) / 2..5 {
                        w.v.pt[i as usize] = 0
                    }
                    w.v.nt = w.v.nt.min(u)
                }
                w.v.t = r;
                if p.is("fz_slides") {
                    w.fz = r - 1 - p.fin
                }
                nx.push(w)
            }
        }
        if t < tm {
            let mut w = s.clone();
            w.op = false;
            w.pend = 0;
            w.fz = w.fz.max(t - p.fin);
            while w.v.nt < p.u(t) {
                let y = w.v.nt as usize;
                assert!(w.have >> y & 1 == 1 || !p.m.is_empty(), "tile cut from a pruned set");
                w.v.tile[y] = w.set[y];
                if y % 2 == 1 - p.i("pair_early") as usize {
                    w.v.pt[y / 2] = w.ps[y / 2]
                }
                w.v.nt += 1
            }
            w.v.t = t + 1;
            let kp = (t + 1 - if p.is("no_fin_keep") { 0 } else { p.fin }).div_euclid(p.e);
            for y in 0..9 {
                if y <= kp - 2 + p.i("short_window") {
                    w.have &= !(1 << y);
                    w.set[y as usize] = 0
                }
            }
            nx.push(w);
            for n in 0..p.nn {
                if s.v.born[n] < 0 && s.or.as_ref().map_or(true, |o| o.born[n] < 0 || !p.is("stale_forest")) {
                    let mut w = s.clone();
                    w.op = true;
                    w.v.born[n] = t;
                    nx.push(w)
                }
                let hl = (t - 2).div_euclid(p.g) * p.g;
                for h in (0..t - 1).filter(|h| h % p.g == 0) {
                    if p.u(h) < e - 3 {
                        continue;
                    }
                    let z = p.reach(&s, h, n);
                    if h == hl && s.v.born[n] >= 0 && s.v.born[n] <= h && s.v.sp[n].0 < 0 {
                        let x = p.u(h) + 1;
                        if x >= e && x <= e + 1 && p.ok(&s, h, x, n, z) { live += 1 } else { dead += 1 }
                    }
                    if z == 0 {
                        continue;
                    }
                    for x in e - p.i("late")..=e + 1 + p.i("far_exp") {
                        if x < 0 {
                            continue;
                        }
                        if s.v.sp[n].0 >= 0 {
                            tries += 1
                        }
                        if p.ok(&s, h, x, n, z) {
                            if s.v.born[n] < 0 {
                                println!("{} | BREAK unborn note spent, t{}", a[1..].join(" "), t);
                                return;
                            }
                            if s.v.sp[n].0 >= 0 {
                                println!(
                                    "{} | BREAK double spend, born {} first {:?} second t{} h{} x{}",
                                    a[1..].join(" "),
                                    s.v.born[n],
                                    s.v.sp[n],
                                    t,
                                    h,
                                    x
                                );
                                return;
                            }
                            let mut w = s.clone();
                            w.op = true;
                            w.pend |= 1 << n;
                            w.v.sp[n] = (t, if p.md > 0 { x } else { e });
                            p.file(&mut w, p.u(h), x, n, true, t);
                            nx.push(w)
                        }
                        if x == e.max(p.u(h)) && p.u(h) >= e - 1 {
                            if let Some(i) = (0..p.nck).find(|&i| s.v.ck[i].0 < 0) {
                                let zz = down(if p.is("ck_over") { z << p.st() } else { z });
                                for c in (0..20).step_by(p.st() as usize) {
                                    if zz >> c & 1 == 1 && (c > 2 * (s.v.born[n] / p.e) || c == 0) {
                                        let mut w = s.clone();
                                        w.op = true;
                                        w.v.ck[i] = (t, n as u8, c);
                                        nx.push(w)
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        for w in nx {
            if !seen.contains(&w) {
                seen.insert(w.clone());
                q.push(w)
            }
        }
    }
    println!(
        "{} | safe: states {} reorgs {} second spends refused {} live {} dead {}{}",
        a[1..].join(" "),
        seen.len(),
        ro,
        tries,
        live,
        dead,
        if dead > 0 { " BREAK not live" } else { "" }
    )
}

// Exhaustive model checker for the consensus rule (one root note; adversary picks anchors, order inside blocks,
// time of every unit certificate, checkpoints, time of birth). A reorg returns to an earlier state of the
// same search. full: every (node, sub-interval) certificate is also adversarially timed; otherwise those are issued
// at the first legal moment (they only add options and are emptiest then).
// free: the frontier is any monotone value behind the unit tiles. m names a mutation of the rule.
// Argument "general": the general rule (evidence at older anchors; any open filing epoch e(h)<=e<=e(t)).
use std::collections::HashMap;
fn t(w: i32, k: i32) -> i32 {
    if w == 0 || k == 0 { 1 } else { t(w - 1, k) + t(w, k - 1) }
}
fn rec(a: i32, w: i32, k: i32, n: &mut Vec<i32>) {
    if w == 0 || k == 0 {
        return;
    }
    let m = a + t(w - 1, k);
    n[m as usize] = a;
    rec(a, w - 1, k, n);
    rec(m, w, k - 1, n);
}
#[derive(Clone, PartialEq, Eq, Hash)]
struct S {
    t: i8,
    f: [i8; 10],
    lv: [i8; 14],
    sp: i8,
    tsp: i8,
    s0: i8,
    uh: bool,
    ct: Vec<(u8, bool, i8)>,
} // lv[c]=inclusion height or -1
#[derive(Clone)]
struct C {
    e: i32,
    g: i32,
    d: i32,
    w: i32,
    k: i32,
    h: i32,
    kk: i32,
    ck: i32,
    b: i32,
    m: &'static str,
    full: bool,
    free: bool,
    general: bool,
}
fn check(c: &C) -> (usize, Option<Vec<String>>) {
    let p = t(c.w, c.k);
    let mut na = vec![0; p as usize + 1];
    rec(0, c.w, c.k, &mut na);
    let a_of = |v: i32| {
        let j = (v - 1) / p;
        na[(v - j * p) as usize] + j * p
    };
    let m = |s: &str| (c.m == s) as i32;
    let first = |x: i32| (x + 1) * c.e + c.g - m("tile_early");
    let ne = c.h / c.e + 1;
    let l = (c.g + c.d + if c.general { 5 } else { 2 }) as usize;
    let mut tl = vec![];
    for v in 1..=ne + p {
        for a in (a_of(v) - m("tile_outside")).max(0)..v {
            for b in a + 1..=v.min(ne) {
                if !(b == v && a == v - 1) {
                    tl.push((v, a, b))
                }
            }
        }
    }
    let gg = c.g + if c.general { 3 } else { m("anchor_old") };
    let init = S { t: 1, f: [0; 10], lv: [-1; 14], sp: -1, tsp: 0, s0: -1, uh: false, ct: vec![] };
    let mut seen: HashMap<S, usize> = HashMap::new();
    let mut par: Vec<(u32, [i8; 4])> = vec![(0, [0; 4])];
    seen.insert(init.clone(), 0);
    let mut st = std::collections::VecDeque::from([(init, 0usize)]);
    while let Some((s, id)) = st.pop_front() {
        let t = s.t as i32;
        let sp = s.sp as i32;
        let mut su: Vec<(S, [i8; 4])> = vec![];
        let fat = |h: i32| s.f[((t - h) as usize).min(l - 1)] as i32;
        let ins = |v: i32, a: i32, b: i32| sp >= 0 && a <= sp && sp < b && a_of(v) <= sp;
        if t < c.h {
            let mut n = s.clone();
            n.t += 1;
            for i in (1..l).rev() {
                n.f[i] = s.f[i - 1]
            }
            let lo = (t + 1 - gg) as i8;
            for x in n.lv.iter_mut() {
                if *x >= 0 && *x < lo {
                    *x = lo
                }
            }
            for x in n.ct.iter_mut() {
                if x.2 < lo {
                    x.2 = lo
                }
            }
            su.push((n, [0, s.t + 1, 0, 0]));
        }
        if t >= first(s.f[0] as i32) {
            let mut n = s.clone();
            if s.f[0] == s.sp {
                n.uh = true
            }
            n.f[0] += 1;
            su.push((n, [1, s.f[0], 0, 0]));
        }
        if c.full {
            for (i, &(v, a, b)) in tl.iter().enumerate() {
                if t >= first(b - 1) && !s.ct.iter().any(|x| x.0 == i as u8) {
                    let mut n = s.clone();
                    n.ct.push((i as u8, ins(v, a, b), s.t));
                    n.ct.sort();
                    su.push((n, [2, v as i8, a as i8, b as i8]));
                }
            }
        }
        for h in (t - gg).max(0)..t {
            let eh = h / c.e;
            let mut ok: Vec<(i32, i32)> = (0..fat(h)).filter(|&x| !(x == sp && s.uh)).map(|x| (x, x + 1)).collect();
            if c.free {
                for x in 0..ne {
                    if first(x) <= h && x != sp {
                        ok.push((x, x + 1))
                    }
                }
            }
            if c.full {
                for x in &s.ct {
                    if !x.1 && x.2 as i32 <= h {
                        let y = tl[x.0 as usize];
                        ok.push((y.1, y.2))
                    }
                }
            } else {
                for &(v, a, b) in &tl {
                    if first(b - 1) <= h && !(ins(v, a, b) && (s.tsp as i32) < first(b - 1)) {
                        ok.push((a, b))
                    }
                }
            }
            let reach = |c0: i32, k: i32| {
                let mut q = c0;
                for i in 0..k {
                    let sl = if i == 0 { m("cover_start") } else { m("cover_gap") };
                    let mut b = q;
                    for &(x, y) in &ok {
                        if x <= q + sl && y > b {
                            b = y
                        }
                    }
                    if b == q {
                        break;
                    }
                    q = b
                }
                q
            };
            if s.s0 < 0 {
                let z = t / c.e + m("birth_late");
                let mut n = s.clone();
                n.s0 = z as i8;
                n.lv[z as usize] = s.t;
                su.push((n, [3, h as i8, z as i8, 0]));
                continue;
            }
            let nl = s.lv.iter().filter(|&&x| x >= 0).count() as i32;
            for c0 in 0..14 {
                let hi = s.lv[c0 as usize] as i32;
                if hi < 0 || hi > h {
                    continue;
                }
                let mut top = reach(c0, c.kk);
                loop {
                    let n = reach(top, c.kk);
                    if n == top {
                        break;
                    }
                    top = n
                } // in-transaction chaining
                if nl - 1 < c.ck {
                    for c2 in 0..=top + m("ck_beyond") {
                        if s.lv[c2 as usize] < 0 {
                            let mut n = s.clone();
                            n.lv[c2 as usize] = s.t;
                            su.push((n, [4, h as i8, c0 as i8, c2 as i8]));
                        }
                    }
                }
                for e in (eh - m("file_before_anchor")).max(0)..=(if c.general { t / c.e } else { eh }) {
                    if c.general && t >= first(e) && m("file_closed") == 0 {
                        continue;
                    }
                    let mut need =
                        if !c.general || m("frontier_at_anchor") == 1 { fat(h - c.d) } else { fat(t - c.g - c.d) }
                            - m("frontier_off");
                    if m("no_era_term") == 0 {
                        need =
                            need.max((if m("era_at_anchor") == 1 { eh } else { e }) / p * p - c.b - m("era_term_off"))
                    }
                    if top >= need {
                        if sp < 0 {
                            let mut n = s.clone();
                            n.sp = e as i8;
                            n.tsp = (t.max(first(e) - 1)) as i8;
                            su.push((n, [5, h as i8, c0 as i8, 0]));
                        } else {
                            let low = if m("window_F") == 1 {
                                fat(t - 1)
                            } else {
                                fat(t - c.g + m("window_block") - c.d) + m("window_epoch")
                            };
                            let (x, y) = (sp.min(e), sp.max(e));
                            let conf = x / p == y / p
                                || (x / p + 1 == y / p && x >= y / p * p - c.b && !(m("one_way") == 1 && e < sp));
                            if sp < low || !conf {
                                let nm = ["block", "unit", "tile", "out", "ckpt", "spend"];
                                let mut o = vec![format!("spend2(h={},c={})", h, c0)];
                                let mut i = id;
                                while i > 0 {
                                    let (q, ev) = par[i];
                                    o.push(format!(
                                        "{}{:?}",
                                        nm[ev[0] as usize],
                                        &ev[1..if ev[0] < 2 { 2 } else { 4 }]
                                    ));
                                    i = q as usize
                                }
                                o.reverse();
                                return (seen.len(), Some(o));
                            }
                        }
                    }
                }
            }
        }
        for (n, ev) in su {
            if !seen.contains_key(&n) {
                let i = par.len();
                par.push((id as u32, ev));
                seen.insert(n.clone(), i);
                st.push_back((n, i));
            }
        }
    }
    (seen.len(), None)
}
fn main() {
    let mut j = vec![];
    let base =
        C { e: 2, g: 2, d: 1, w: 1, k: 2, h: 0, kk: 9, ck: 1, b: 2, m: "", full: false, free: false, general: false };
    if std::env::args().nth(1).as_deref() == Some("general") {
        for m in ["frontier_at_anchor", "no_era_term", "era_at_anchor", "file_closed", "file_before_anchor"] {
            j.push(C { m, b: 1, h: 13, general: true, ..base.clone() })
        }
        for e in 1..3 {
            for (g, d) in [(0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1)] {
                for (w, k) in [(1, 1), (1, 2), (2, 1)] {
                    for b in 0..=t(w, k) {
                        j.push(C { e, g, d, w, k, h: 4 * e + g + d, kk: 1, b, general: true, ..base.clone() })
                    }
                }
            }
        }
    } else {
        for m in [
            "birth_late", "window_block", "window_epoch", "window_F", "tile_early", "tile_outside", "cover_gap",
            "cover_start", "frontier_off", "ck_beyond", "anchor_old", "no_era_term", "era_term_off", "one_way",
        ] {
            j.push(C { m, h: 14, ..base.clone() })
        }
        for e in 1..4 {
            for g in 1..5 {
                for b in 0..4 {
                    j.push(C { e, g, d: 0, b, h: 5 * e + g + 1, ..base.clone() })
                }
            }
        }
        for e in 1..4 {
            for g in 1..4 {
                for d in 0..3 {
                    for (w, k) in [(1, 1), (1, 2), (2, 1)] {
                        for free in [false, true] {
                            for b in 0..=t(w, k) {
                                j.push(C {
                                    e,
                                    g,
                                    d,
                                    w,
                                    k,
                                    h: 4 * e + g + d + 1,
                                    kk: 1,
                                    ck: if (4 * e + g + d + 1) / e > 6 { 1 } else { 2 },
                                    b,
                                    free,
                                    ..base.clone()
                                })
                            }
                        }
                    }
                }
            }
        }
        for b in 0..3 {
            j.push(C { e: 1, g: 1, d: 0, w: 2, k: 2, h: 12, b, ..base.clone() });
            j.push(C { e: 1, g: 1, d: 0, w: 1, k: 1, h: 6, b, full: true, ..base.clone() });
            j.push(C { e: 1, g: 1, d: 0, h: 5, b, full: true, ..base.clone() });
        }
    }
    let q = std::sync::Mutex::new((j.into_iter().enumerate().collect::<Vec<_>>(), 0usize));
    let out = std::sync::Mutex::new(vec![]);
    q.lock().unwrap().0.reverse();
    std::thread::scope(|s| {
        for _ in 0..std::env::var("JOBS").map_or(1, |x| x.parse().unwrap()) {
            s.spawn(|| {
                loop {
                    let (i, c) = match q.lock().unwrap().0.pop() {
                        Some(c) => c,
                        None => break,
                    };
                    let (n, r) = check(&c);
                    q.lock().unwrap().1 += n;
                    out.lock().unwrap().push((
                        i,
                        r.is_some(),
                        !c.m.is_empty(),
                        format!(
                            "{} E{} G{} D{} W{} K{} H{} cover={} B={} full={} states={} {}",
                            c.m,
                            c.e,
                            c.g,
                            c.d,
                            c.w,
                            c.k,
                            c.h,
                            c.kk,
                            c.b,
                            c.full,
                            n,
                            r.map(|x| "DOUBLE ".to_string() + &x.join(" ")).unwrap_or("safe".into())
                        ),
                    ));
                }
            });
        }
    });
    let mut o = out.into_inner().unwrap();
    o.sort();
    for x in &o {
        if x.1 || x.2 {
            println!("{}", x.3)
        }
    }
    println!("safe {} unsafe {}", o.iter().filter(|x| !x.1).count(), o.iter().filter(|x| x.1).count());
    println!("total states {}", q.lock().unwrap().1);
}

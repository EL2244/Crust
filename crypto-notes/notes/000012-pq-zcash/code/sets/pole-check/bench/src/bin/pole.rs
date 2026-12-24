// holder LOG_H LOG_COLUMNS LENGTH PROBES PARTS | ledger LOG_H LOG_V0 LOG_V1 N EPOCH BLOCKS LAG
#![allow(dead_code)]
include!("../field.rs");
const T: u64 = 1 << 35;
#[inline(always)]
fn pay(y: usize, u: u64) -> u64 {
    T | (((y as u64) & 0x7ff) << 24) | u
}
fn rhs(c: &[u64], d: &[(u32, u64)], w: &[E]) -> E {
    let (mut a, mut b) = (0u64, 0u64);
    for ch in 0..(c.len() + 31) / 32 {
        let (mut x, mut y) = (0u128, 0u128);
        for i in ch * 32..c.len().min(ch * 32 + 32) {
            x += c[i] as u128 * w[i].0 as u128;
            y += c[i] as u128 * w[i].1 as u128
        }
        a = red(a + r128(x));
        b = red(b + r128(y))
    }
    let mut e = E(a, b);
    for &(x, v) in d {
        let q = w[x as usize];
        e = eadd(e, esc(emul(q, q), v))
    }
    e
}

// closed column format: Elias-Fano, low lb bits + 24 payload bits fixed width, unary highs
struct EFc {
    lo: Vec<u8>,
    hi: Vec<u64>,
    off: Vec<u64>,
    lb: u32,
    hw: usize,
}
#[inline(always)]
fn rd(b: &[u8], bit: usize, w: u32) -> u64 {
    unsafe { (std::ptr::read_unaligned(b.as_ptr().add(bit >> 3) as *const u64) >> (bit & 7)) & ((1u64 << w) - 1) }
}
#[inline(always)]
fn wr(b: &mut [u8], bit: usize, v: u64) {
    unsafe {
        let p = b.as_mut_ptr().add(bit >> 3) as *mut u64;
        std::ptr::write_unaligned(p, std::ptr::read_unaligned(p) | (v << (bit & 7)))
    }
}
fn hold(lh: u32, lc: u32, len: usize, n: usize, np: usize) {
    // holder on a shard of 2^lc columns, mean length len
    assert!(len >= 30);
    let (h, v) = (1usize << lh, 1usize << lc);
    let mut g = R(2);
    let r = E(g.n() % P, g.n() % P);
    let w = wtab(r, h);
    let inv = itab(h);
    let lb = (h / len).ilog2();
    let wd = lb + 24;
    let nb = h >> lb;
    let tot = v * len;
    let mut ef = EFc {
        lo: huge((tot + tot / 50) * wd as usize / 8 + 64),
        hi: huge(((tot + tot / 50) + v * nb) / 64 + 2),
        off: vec![0; v + 1],
        lb,
        hw: nb,
    };
    let mut s = huge::<E>(v);
    let mut cnt = 0usize;
    let mut col: Vec<u64> = vec![];
    let mut tb = 0.0;
    let mut tj = 0.0;
    for y in 0..v {
        col.clear();
        let l = len - 30 + (g.n() % 61) as usize;
        for _ in 0..l {
            col.push(g.n() & ((1u64 << (lh + 24)) - 1))
        }
        assert!(cnt + l <= tot + tot / 50);
        let t = Instant::now();
        col.sort_unstable();
        col.dedup_by_key(|e| *e >> 24);
        for (i, &e) in col.iter().enumerate() {
            wr(&mut ef.lo, (cnt + i) * wd as usize, e & ((1 << wd) - 1));
            let p = cnt + y * nb + i + (e >> wd) as usize;
            ef.hi[p >> 6] |= 1 << (p & 63);
        }
        tb += t.elapsed().as_secs_f64();
        let t = Instant::now();
        let (mut a, mut b) = (0u128, 0u128);
        for &e in &col {
            let q = w[(e >> 24) as usize];
            let p = pay(y, e & 0xffffff) as u128;
            a += q.0 as u128 * p;
            b += q.1 as u128 * p
        }
        s[y] = E(r128(a), r128(b));
        tj += t.elapsed().as_secs_f64();
        cnt += col.len();
        ef.off[y + 1] = cnt as u64;
    }
    println!(
        "entries {} bits/entry {:.2}; close (sort+EF) {:.1} ns/entry; join/column-list check {:.2} ns/entry",
        cnt,
        (cnt * wd as usize + cnt + v * nb + v * 40) as f64 / cnt as f64,
        tb * 1e9 / cnt as f64,
        tj * 1e9 / cnt as f64
    );
    let mut b: Vec<(u32, u32)> = (0..n)
        .map(|_| {
            let a = g.n();
            ((a as usize & (h - 1)) as u32, ((a >> 32) as usize & (v - 1)) as u32)
        })
        .collect();
    let run = |b: &[(u32, u32)]| -> (Vec<u64>, Vec<(u32, u64)>, usize) {
        let mut c = huge::<u64>(h);
        let mut d = vec![];
        let mut pairs = 0;
        let mut buf = vec![0u64; 4 * len];
        for &(x, y) in b {
            let (x, y) = (x as usize, y as usize);
            let (o, l) = (ef.off[y] as usize, (ef.off[y + 1] - ef.off[y]) as usize);
            let base = o + y * ef.hw;
            let mut wi = base >> 6;
            let mut wd_ = ef.hi[wi] & (!0u64 << (base & 63));
            for i in 0..l {
                while wd_ == 0 {
                    wi += 1;
                    wd_ = ef.hi[wi]
                }
                let p = wi * 64 + wd_.trailing_zeros() as usize;
                wd_ &= wd_ - 1;
                buf[i] = (((p - base - i) as u64) << (ef.lb + 24)) | rd(&ef.lo, (o + i) * wd as usize, wd);
            }
            let mut acc = 0u128;
            let py = pay(y, 0);
            for i in 0..l {
                unsafe {
                    let e2 = (*buf.get_unchecked(i + 12) >> 24) as usize;
                    pf(inv.as_ptr().wrapping_add(h + x - e2));
                    pf(c.as_ptr().wrapping_add(e2));
                    let e = *buf.get_unchecked(i);
                    let xp = (e >> 24) as usize;
                    let p = py | (e & 0xffffff);
                    if xp == x {
                        d.push((x as u32, p))
                    }
                    let m = *inv.get_unchecked(h + x - xp) as u128 * p as u128;
                    acc += m;
                    let t = ((m as u64) & P) + ((m >> 61) as u64);
                    let q = c.get_unchecked_mut(xp);
                    *q = lazy(*q + 2 * P - t);
                }
            }
            c[x] = lazy(c[x] + r128(acc));
            pairs += l;
        }
        for q in c.iter_mut() {
            *q = red(*q)
        }
        (c, d, pairs)
    };
    for mode in 0..2 {
        if mode == 1 {
            b.sort_unstable()
        }
        let t = Instant::now();
        let (c, d, pairs) = run(&b);
        let dt = t.elapsed().as_secs_f64();
        let mut l = E(0, 0);
        for &(x, y) in &b {
            l = eadd(l, emul(s[y as usize], w[x as usize]))
        }
        println!(
            "mode {}: {:.2} ns/pair, {:.2} us/probe, collisions {}, identity {}",
            mode,
            dt * 1e9 / pairs as f64,
            dt * 1e6 / n as f64,
            d.len(),
            l == rhs(&c, &d, &w)
        );
        assert!(l == rhs(&c, &d, &w));
        if !d.is_empty() {
            println!("  drop one double pole -> accepted? {}", l == rhs(&c, &d[1..], &w));
            assert!(l != rhs(&c, &d[1..], &w));
        }
    }
    let runb = |b: &[(u32, u32)], bs: usize, ls: u32| -> (Vec<u64>, Vec<(u32, u64)>, usize) {
        let mut c = huge::<u64>(h);
        let mut d = vec![];
        let mut pairs = 0;
        let st = len + 40;
        let mut buf = huge::<u64>(bs * st + 64);
        let mut ptr = vec![0usize; bs];
        let mut acc = vec![0u128; bs];
        for ch in b.chunks(bs) {
            for (k, &(_, y)) in ch.iter().enumerate() {
                let y = y as usize;
                let (o, l) = (ef.off[y] as usize, (ef.off[y + 1] - ef.off[y]) as usize);
                let base = o + y * ef.hw;
                let mut wi = base >> 6;
                let mut w_ = ef.hi[wi] & (!0u64 << (base & 63));
                if k + 1 < ch.len() {
                    let y2 = ch[k + 1].1 as usize;
                    let o2 = ef.off[y2] as usize;
                    for j in 0..6 {
                        pf(ef.lo.as_ptr().wrapping_add(o2 * wd as usize / 8 + 64 * j));
                        pf(ef.hi.as_ptr().wrapping_add((o2 + y2 * ef.hw) / 64 + 8 * j))
                    }
                }
                for i in 0..l {
                    unsafe {
                        while w_ == 0 {
                            wi += 1;
                            w_ = *ef.hi.get_unchecked(wi)
                        }
                        let p = wi * 64 + w_.trailing_zeros() as usize;
                        w_ &= w_ - 1;
                        *buf.get_unchecked_mut(k * st + i) =
                            (((p - base - i) as u64) << wd) | rd(&ef.lo, (o + i) * wd as usize, wd);
                    }
                }
                buf[k * st + l] = !0;
                ptr[k] = k * st;
                acc[k] = 0;
                pairs += l
            }
            for sg in 1..=(h >> ls) {
                let lim = ((sg as u64) << ls) << 24;
                for (k, &(x, y)) in ch.iter().enumerate() {
                    unsafe {
                        if k + 4 < ch.len() {
                            let q = buf.as_ptr().add(ptr[k + 4]);
                            pf(q);
                            pf(q.add(8));
                            pf(q.add(16));
                            pf(q.add(24))
                        }
                        let x = x as usize;
                        let py = pay(y as usize, 0);
                        let mut i = ptr[k];
                        let mut a = 0u128;
                        loop {
                            let e = *buf.get_unchecked(i);
                            if e >= lim {
                                break;
                            }
                            let xp = (e >> 24) as usize;
                            let p = py | (e & 0xffffff);
                            if xp == x {
                                d.push((x as u32, p))
                            }
                            let m = *inv.get_unchecked(h + x - xp) as u128 * p as u128;
                            a += m;
                            let t = ((m as u64) & P) + ((m >> 61) as u64);
                            let q = c.get_unchecked_mut(xp);
                            *q = lazy(*q + 2 * P - t);
                            i += 1
                        }
                        ptr[k] = i;
                        acc[k] += a
                    }
                }
            }
            for (k, &(x, _)) in ch.iter().enumerate() {
                c[x as usize] = lazy(c[x as usize] + r128(acc[k]))
            }
        }
        for q in c.iter_mut() {
            *q = red(*q)
        }
        (c, d, pairs)
    };
    for (bs, ls) in [(512usize, 15u32), (2048, 14), (2048, 15), (4096, 15), (2048, 16)] {
        let ls = ls.min(lh);
        let t = Instant::now();
        let (c, d, pairs) = runb(&b, bs, ls);
        let dt = t.elapsed().as_secs_f64();
        let mut l = E(0, 0);
        for &(x, y) in &b {
            l = eadd(l, emul(s[y as usize], w[x as usize]))
        }
        println!(
            "blocked batch {} seg 2^{}: {:.2} ns/pair identity {}",
            bs,
            ls,
            dt * 1e9 / pairs as f64,
            l == rhs(&c, &d, &w)
        );
        assert!(l == rhs(&c, &d, &w));
    }
    let run = |b: &[(u32, u32)]| runb(b, 2048, 15.min(lh));
    let t = Instant::now();
    let parts: Vec<_> = b.chunks(n / np + 1).map(|ch| run(ch)).collect();
    let mut c = vec![0u64; h];
    let mut d = vec![];
    let mut pairs = 0;
    for p in parts {
        for i in 0..h {
            c[i] = red(c[i] + p.0[i])
        }
        d.extend(p.1);
        pairs += p.2
    }
    let dt = t.elapsed().as_secs_f64();
    let mut l = E(0, 0);
    for &(x, y) in &b {
        l = eadd(l, emul(s[y as usize], w[x as usize]))
    }
    println!(
        "{} parts (summed): {:.2} ns/pair, {:.0} probes/s, identity {}",
        np,
        dt * 1e9 / pairs as f64,
        n as f64 / dt,
        l == rhs(&c, &d, &w)
    );
    assert!(l == rhs(&c, &d, &w));
}
// ledger run with hints in the block, forced placement, an explicit overflow set and one group; a value that would add
// a second term to a row waits for the next block
#[derive(Clone, Copy)]
struct Id {
    x: [u32; 2],
    y: [u32; 2],
    u: u32,
    full: u64,
}
fn ledger(lh: u32, lv: u32, lv1: u32, n: usize, eb: usize, blocks: usize, lag: usize) {
    let h = 1usize << lh;
    let hh = h + 8;
    let vs = [1usize << lv, 1usize << lv1];
    let mut g = R(3);
    let r = E(g.n() % P, g.n() % P);
    let w = wtab(r, hh);
    let inv = itab(hh);
    let cap = [(n * eb / vs[0]) * 2 + 40, 24];
    struct Ep {
        s: [Vec<E>; 2],
        col: [Vec<u64>; 2],
        len: [Vec<u16>; 2],
        o: hashbrown::HashSet<u64>,
    }
    let mk = || Ep {
        s: [huge(vs[0]), huge(vs[1])],
        col: [huge(vs[0] * cap[0]), huge(vs[1] * cap[1])],
        len: [vec![0; vs[0]], vec![0; vs[1]]],
        o: Default::default(),
    };
    let mut eps: Vec<(usize, Ep)> = vec![];
    let mut pool: Vec<Id> = vec![];
    let mut past: Vec<(usize, Id)> = vec![];
    let (
        mut tp,
        mut tv,
        mut pairs,
        mut ent,
        mut ncol,
        mut ndef,
        mut l1,
        mut no,
        mut caught,
        mut tried,
        mut forged_ok,
        mut stuck,
        mut fullm,
    ) = (0.0, 0.0, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize);
    let mut maxtp = 0.0f64;
    let mut maxtv = 0.0f64;
    let mut maxd = 0;
    for t in 0..blocks {
        let e = t / eb;
        if t % eb == 0 {
            eps.push((e, mk()))
        }
        let f = if t >= lag { (t - lag) / eb } else { 0 };
        eps.retain(|x| x.0 >= f);
        past.retain(|x| x.0 >= f);
        let carried = pool.len();
        while pool.len() < n {
            let (a, k) = (g.n(), g.n());
            pool.push(Id {
                x: [(a as usize & (h - 1)) as u32, (k as usize & (h - 1)) as u32],
                y: [((a >> 24) as usize & (vs[0] - 1)) as u32, ((k >> 24) as usize & (vs[1] - 1)) as u32],
                u: (g.n() & 0xffffff) as u32,
                full: g.n(),
            })
        }
        let cheat = t % 16 == 7 && !past.is_empty();
        let mut ch = None;
        if cheat {
            ch = Some(past[(g.n() as usize) % past.len()].1);
        }
        let t0 = Instant::now();
        let mut c = vec![0u64; hh];
        let mut d = vec![0u64; hh];
        let mut blk = Vec::with_capacity(n);
        let mut next = vec![];
        let add = |id: &Id, c: &mut Vec<u64>, d: &mut Vec<u64>, force: bool, pairs: &mut usize| -> bool {
            // first pass: find collisions
            let mut hits: [(usize, u64); 8] = [(0, 0); 8];
            let mut nh = 0;
            for (ee, ep) in &eps {
                for l in 0..2 {
                    let y = id.y[l] as usize;
                    let x = id.x[l] as usize + ee % 8;
                    for &q in &ep.col[l][y * cap[l]..y * cap[l] + ep.len[l][y] as usize] {
                        if (q >> 24) as usize == x {
                            hits[nh] = (x, pay(y, q & 0xffffff));
                            nh += 1
                        }
                    }
                }
            }
            if !force {
                for i in 0..nh {
                    if d[hits[i].0] != 0 {
                        return false;
                    }
                    for j in 0..i {
                        if hits[j].0 == hits[i].0 {
                            return false;
                        }
                    }
                }
            }
            for i in 0..nh {
                d[hits[i].0] += hits[i].1
            }
            for (ee, ep) in &eps {
                for l in 0..2 {
                    let y = id.y[l] as usize;
                    let x = id.x[l] as usize + ee % 8;
                    let mut acc = 0u128;
                    let py = pay(y, 0);
                    let cl = &ep.col[l][y * cap[l]..y * cap[l] + ep.len[l][y] as usize];
                    *pairs += cl.len();
                    for &q in cl {
                        let xp = (q >> 24) as usize;
                        let m = inv[hh + x - xp] as u128 * (py | (q & 0xffffff)) as u128;
                        acc += m;
                        let tt = ((m as u64) & P) + ((m >> 61) as u64);
                        c[xp] = lazy(c[xp] + 2 * P - tt)
                    }
                    c[x] = lazy(c[x] + r128(acc));
                }
            }
            true
        };
        for i in 0..pool.len() {
            if i + 8 < pool.len() {
                for (_, ep) in &eps {
                    let y = pool[i + 8].y[0] as usize;
                    for k in 0..8 {
                        pf(ep.col[0].as_ptr().wrapping_add(y * cap[0] + 8 * k))
                    }
                    pf(&ep.len[0][y]);
                    let y = pool[i + 8].y[1] as usize;
                    pf(&ep.len[1][y]);
                    pf(&ep.col[1][y * cap[1]])
                }
            }
            if add(&pool[i], &mut c, &mut d, false, &mut pairs) {
                blk.push(pool[i])
            } else {
                next.push(pool[i]);
                ndef += 1;
                if i < carried {
                    stuck += 1
                }
            }
        }
        for q in c.iter_mut() {
            *q = red(*q)
        }
        let dt = t0.elapsed().as_secs_f64();
        tp += dt;
        maxtp = maxtp.max(dt);
        let check = |blk: &[Id], c: &[u64], d: &[u64]| -> bool {
            let mut lhs = E(0, 0);
            let mut ok = true;
            for i in 0..blk.len() {
                if i + 16 < blk.len() {
                    for (_, ep) in &eps {
                        pf(&ep.s[0][blk[i + 16].y[0] as usize]);
                        pf(&ep.s[1][blk[i + 16].y[1] as usize])
                    }
                }
                let id = &blk[i];
                let (mut re, mut im) = (0u128, 0u128);
                for (ee, ep) in &eps {
                    if ep.o.contains(&id.full) {
                        ok = false
                    }
                    for l in 0..2 {
                        let y = id.y[l] as usize;
                        let x = id.x[l] as usize + ee % 8;
                        if d[x] == pay(y, id.u as u64) {
                            ok = false
                        }
                        let (s, u) = (ep.s[l][y], w[x]);
                        re += s.0 as u128 * u.0 as u128 + s.1 as u128 * (P - u.1) as u128;
                        im += s.0 as u128 * u.1 as u128 + s.1 as u128 * u.0 as u128
                    }
                }
                lhs = eadd(lhs, E(r128(re), r128(im)))
            }
            let dl: Vec<(u32, u64)> = d.iter().enumerate().filter(|x| *x.1 != 0).map(|x| (x.0 as u32, *x.1)).collect();
            for x in &dl {
                if x.1 < T || x.1 >= 2 * T {
                    ok = false
                }
            }
            ok && lhs == rhs(c, &dl, &w)
        };
        if let Some(id) = ch {
            tried += 1;
            let (mut c2, mut d2, mut b2) = (c.clone(), d.clone(), blk.clone());
            let mut z = 0;
            add(&id, &mut c2, &mut d2, true, &mut z);
            for q in c2.iter_mut() {
                *q = red(*q)
            }
            b2.push(id);
            if !check(&b2, &c2, &d2) {
                caught += 1
            }
            if check(&b2, &c2, &d) {
                forged_ok += 1
            }
            let mut d3 = d2.clone();
            for x in 0..hh {
                if d3[x] != d[x] {
                    d3[x] = T | ((d3[x] ^ 1) & (T - 1))
                }
            }
            if check(&b2, &c2, &d3) {
                forged_ok += 1
            }
        }
        let t0 = Instant::now();
        if !check(&blk, &c, &d) {
            fullm += 1
        }
        let nd = d.iter().filter(|x| **x != 0).count();
        ncol += nd;
        maxd = maxd.max(nd);
        let mut seen: hashbrown::HashSet<u64> = hashbrown::HashSet::with_capacity(n);
        let ep = &mut eps.last_mut().unwrap().1;
        let mut pl = Vec::with_capacity(n);
        for id in &blk {
            let mut lv_ = 2;
            for l in 0..2 {
                let y = id.y[l] as usize;
                let x = id.x[l] as usize + e % 8;
                if d[x] >> 24 != pay(y, 0) >> 24 && seen.insert(((l as u64) << 62) | ((y as u64) << 24) | x as u64) {
                    lv_ = l;
                    ep.s[l][y] = eadd(ep.s[l][y], esc(w[x], pay(y, id.u as u64)));
                    break;
                }
            }
            if lv_ == 2 {
                ep.o.insert(id.full);
                no += 1
            }
            if lv_ == 1 {
                l1 += 1
            }
            pl.push(lv_)
        }
        let dt = t0.elapsed().as_secs_f64();
        tv += dt;
        maxtv = maxtv.max(dt);
        let t0 = Instant::now();
        for (id, &l) in blk.iter().zip(&pl) {
            if l < 2 {
                let y = id.y[l] as usize;
                let k = ep.len[l][y] as usize;
                assert!(k < cap[l]);
                ep.col[l][y * cap[l] + k] = ((id.x[l] as u64 + (e % 8) as u64) << 24) | id.u as u64;
                ep.len[l][y] += 1
            }
            if l > 0 && g.n() % (if l == 1 { 64 } else { 1 }) == 0 || g.n() % 8192 == 0 {
                past.push((e, *id))
            }
        }
        tp += t0.elapsed().as_secs_f64();
        ent += blk.len();
        pool = next;
        if t == blocks - 1 {
            // reorg: undo last block on sketch, compare with recomputation
            for (id, &l) in blk.iter().zip(&pl).rev() {
                if l < 2 {
                    let y = id.y[l] as usize;
                    ep.s[l][y] = esub(ep.s[l][y], esc(w[id.x[l] as usize + e % 8], pay(y, id.u as u64)));
                    ep.len[l][y] -= 1
                }
            }
            let mut ok = true;
            for l in 0..2 {
                for y in 0..vs[l] {
                    let mut a = E(0, 0);
                    let cl = &ep.col[l][y * cap[l]..y * cap[l] + ep.len[l][y] as usize];
                    let mut rows: Vec<u64> = cl.iter().map(|q| q >> 24).collect();
                    rows.sort();
                    rows.dedup();
                    if rows.len() != cl.len() {
                        ok = false
                    }
                    for &q in cl {
                        a = eadd(a, esc(w[(q >> 24) as usize], pay(y, q & 0xffffff)))
                    }
                    if a != ep.s[l][y] {
                        ok = false
                    }
                }
            }
            println!("undo + single occupancy ok: {}", ok);
            assert!(ok);
        }
    }
    println!(
        "blocks {} entries {} pairs/entry {:.1} holder {:.0} ns/entry (max {:.1} ms/block) validator {:.0} ns/entry (max {:.2} ms/block)",
        blocks,
        ent,
        pairs as f64 / ent as f64,
        tp * 1e9 / ent as f64,
        maxtp * 1e3,
        tv * 1e9 / ent as f64,
        maxtv * 1e3
    );
    println!(
        "D rows/entry {:.5} (max {} per block) deferred {:.2e} twice-deferred {} level1 {:.5} overflow {} honest blocks needing slow path {} double spends tried {} caught {} forged accepted {}",
        ncol as f64 / ent as f64,
        maxd,
        ndef as f64 / ent as f64,
        stuck,
        l1 as f64 / ent as f64,
        no,
        fullm,
        tried,
        caught,
        forged_ok
    );
    assert!(caught == tried && forged_ok == 0);
    println!(
        "validator state 2 epochs {:.1} MB, hint {} B/block",
        (2 * 16 * (vs[0] + vs[1]) + 16 * hh) as f64 / 1e6,
        hh * 61 / 8
    );
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let p = |i: usize| a[i].parse::<usize>().unwrap();
    match (a.get(1).map_or("", |s| s.as_str()), a.len()) {
        ("holder", 7) => hold(p(2) as u32, p(3) as u32, p(4), p(5), p(6)),
        ("ledger", 9) => ledger(p(2) as u32, p(3) as u32, p(4) as u32, p(5), p(6), p(7), p(8)),
        _ => {
            eprintln!(
                "usage: pole holder LOG_H LOG_COLUMNS LENGTH PROBES PARTS | ledger LOG_H LOG_V0 LOG_V1 N EPOCH BLOCKS LAG"
            );
            std::process::exit(2)
        }
    }
}

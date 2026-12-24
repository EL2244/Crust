#![allow(static_mut_refs)]
mod base;
mod relation;
mod times;
mod tx;
use std::time::Instant as T;
use {base::*, relation::*, tx::*};
static mut KA: usize = 32;
static mut SALT: Option<Dg> = None;
fn par(n: &str, s: (usize, usize, usize, usize)) -> Par {
    let (tau, l, topen, w2) = match n {
        "s" => (10, 12, 99, 11),
        "f" => (15, 8, 93, 11),
        _ => (2, 3, 6, 0),
    };
    let t = tau == 2;
    Par {
        ka: unsafe { KA },
        tau,
        l,
        topen,
        w1: if t { 0 } else { 12 },
        w2,
        gam: if t { 0 } else { 13 },
        kd: if t { 1 } else { 3 },
        mb: s.0,
        db: s.1,
        mt: s.2,
        dt: s.3,
    }
}
fn junk(l: &mut Ledger, n: usize) {
    let mut i = l.rows.len();
    let e = i + n;
    while i < e {
        let c = (e - i).min(4096);
        let v = xk(99, &[&i.to_le_bytes()], 5 * c);
        let sh = l.sh;
        l.push(
            &v.chunks(5)
                .map(|x| if sh.ring { [0, 0, x[2], x[3], 0] } else { [x[0], x[1], x[2], x[3], x[4] & msk(W)] })
                .collect::<Vec<_>>(),
        );
        i += c
    }
}
struct Wl {
    n: Vec<Note>,
    i: Vec<Inv>,
}
fn wal(l: &Ledger, n: u32) -> Wl {
    let sd = rnd();
    let n: Vec<Note> = (0..n).map(|i| Note::at(&l.p, &l.sh, sd, i as u64)).collect();
    let i = n.iter().map(|x| x.inv(&l.p, &l.sh)).collect();
    Wl { n, i }
}
// spend notes a,b from copy ta of each; ed edits the witness; fresh salt per session
fn mk(
    l: &Ledger,
    w: &Wl,
    ab: [usize; 2],
    ta: usize,
    o: &[(Inv, K)],
    st: &St,
    force: bool,
    ch: Option<(usize, usize, K)>,
    ed: &dyn Fn(&mut Vec<In>),
) -> Option<Vec<u8>> {
    let mut ins: Vec<In> = (0..l.sh.nin())
        .map(|s| l.input(&w.n[ab[s]], &w.i[ab[s]], ta + (s == 1 && ab[0] == ab[1]) as usize, st.r0))
        .collect();
    ed(&mut ins);
    prove(
        &l.p,
        &l.sh,
        st,
        &unsafe { SALT }.unwrap_or_else(rnd),
        &ins,
        o,
        &|r, s| {
            if l.sh.split { l.sk.check(st.r0, r, s, &l.hint(r, s)) } else { Some(fold(&l.rows[..st.r0], l.nb(), r, s)) }
        },
        force,
        ch,
    )
}
const M: Dg = [7; 32];
fn id(_: &mut Vec<In>) {}
fn vsk(l: &Ledger, tx: &[u8], bad: K) -> (bool, f64, f64) {
    let t = std::cell::Cell::new(0.);
    let t0 = T::now();
    let ok = verify(&l.p, &l.sh, tx, &M, l.rows.len(), &|r| l.anc.get(&r).copied(), &|r0, r, c| {
        let t1 = T::now();
        let mut h = row_hint(&l.rows[..r0], l.nb(), r, c);
        t.set(t1.elapsed().as_secs_f64());
        h[0][1] ^= bad;
        l.rs.check(r0, r, c, &h)
    })
    .is_some();
    (ok, t0.elapsed().as_secs_f64() - t.get(), t.get())
}
fn scen(p: Par, sh: Sh, rows: usize, neg: usize) {
    let mut l = Ledger::new(p, sh);
    l.rows.reserve_exact(rows + 16);
    junk(&mut l, rows / 2);
    let a = wal(&l, 6);
    let b = wal(&l, 4);
    if sh.ring {
        l.push(&[[0, 0, a.i[0].al[0], a.i[0].al[1], 0]]);
        junk(&mut l, rows / 2 - 1);
        let st = l.st(0, 0);
        let s = mk(&l, &a, [0, 0], 0, &[], &st, false, None, &id).unwrap();
        assert!(vsk(&l, &s, 0).0 && !vsk(&l, &s, 1).0);
        let e = l.check(&s, &M).unwrap();
        let s2 = mk(&l, &a, [0, 0], 2, &[], &St { msg: [9; 32], ..st.clone() }, false, None, &id).unwrap();
        if neg > 0 {
            for i in (0..8 * s.len()).step_by(neg) {
                let mut t = s.clone();
                t[i / 8] ^= 1 << (i % 8);
                assert!(l.check(&t, &M).is_none())
            }
            println!("ring bit flips rejected: {}", (8 * s.len()).div_ceil(neg))
        }
        assert!(l.check(&s2, &[9; 32]).unwrap().nf == e.nf && l.check(&s2, &M).is_none());
        for top in [0, unrank(0, p.mt, p.dt)] {
            assert!(
                l.check(
                    &mk(&l, &a, [1, 0], 4, &[], &st, true, None, &|i| {
                        i[0].top = top;
                        i[0].bot = unrank(1, p.mb, p.db)
                    })
                    .unwrap(),
                    &M
                )
                .is_none()
            )
        }
        println!(
            "ring kappa={} {:?} R={} sig {} B, hint {} B; links, wrong msg/non-member/zero selector/bad hint rejected",
            8 * p.ka,
            (p.tau, p.l, p.mb, p.db, p.mt, p.dt),
            rows,
            s.len(),
            16 * l.nb()
        );
        return;
    }
    let big = (1 << 50) + 12345;
    let tx = mk(
        &l,
        &a,
        [0, 1],
        0,
        &[(a.i[2].clone(), big), (a.i[3].clone(), 999)],
        &l.st(10, -(big as i64 + 1009)),
        false,
        None,
        &id,
    )
    .unwrap();
    assert!(l.apply(&tx, &M));
    junk(&mut l, rows / 2 - 2);
    let o = [(b.i[0].clone(), big - 5), (a.i[4].clone(), 990)];
    let st = l.st(14, 0);
    let tx = mk(&l, &a, [2, 3], 2, &o, &st, false, None, &id).unwrap();
    assert!(l.check(&tx, &M).is_some() && vsk(&l, &tx, 0).0);
    println!(
        "tx kappa={} {:?} split={} R={} : {} B, hint {} B, row sketch {} B, server answer {} B",
        8 * p.ka,
        (p.tau, p.l, p.mb, p.mt),
        sh.split,
        rows,
        tx.len(),
        32 * l.nb(),
        80 * l.rs.t.len(),
        64 * l.sk.w.len()
    );
    if neg == 0 {
        return;
    }
    let mut rej = 0;
    let mut no = |n: &str, t: Option<Vec<u8>>| {
        assert!(t.map_or(true, |t| l.check(&t, &M).is_none()), "{}", n);
        rej += 1
    };
    let f = |o: &[(Inv, K)], s: &St, c, e: &dyn Fn(&mut Vec<In>)| mk(&l, &a, [2, 3], 2, o, s, true, c, e);
    let ov = |x: K, y: K| [(o[0].0.clone(), x), (o[1].0.clone(), y)];
    no("sum", f(&ov(big - 4, 990), &st, None, &id));
    no("wrap", f(&ov(msk(W), big + 986), &st, None, &id));
    no("fee", f(&o, &l.st(13, 0), None, &id));
    no("pay", f(&o, &l.st(14, 1), None, &id));
    no("value", f(&ov(big - 4, 990), &st, None, &|i| i[0].v += 1));
    no("row", f(&o, &st, None, &|i| i[0].bot = unrank(0, p.mb, p.db)));
    no("weight", f(&o, &st, None, &|i| i[0].top |= 1 << (p.mt - 1)));
    no("dummy value", f(&o, &st, None, &|i| i[1].top = 0));
    no("pad", f(&o, &st, None, &|i| i[1].top = msk(p.dt) << (p.mt - p.dt)));
    no("u", f(&ov(big - 4, 990), &st, None, &|i| i[0].note.a[2] ^= 1));
    no("u2", f(&ov(big - 6, 990), &st, None, &|i| i[1].note.a[2] ^= 1));
    no("mu2", f(&o, &st, None, &|i| i[1].note.a[0] ^= 1));
    no("same note twice", mk(&l, &a, [2, 2], 2, &ov(big, big - 14), &st, true, None, &id));
    no("anchor", f(&o, &St { anc: [1; 32], ..st.clone() }, None, &id));
    no("msg", f(&o, &St { msg: [1; 32], ..st.clone() }, None, &id));
    for c in 0..sh.sw(&p, 0).0.len() {
        no("lane", f(&o, &st, Some((5, c, 1)), &id))
    }
    let mut t = tx.clone();
    t.push(0);
    no("long", Some(t));
    no("short", Some(tx[..tx.len() - 1].to_vec()));
    for i in (0..8 * tx.len()).step_by(neg) {
        let mut t = tx.clone();
        t[i / 8] ^= 1 << (i % 8);
        no("bit", Some(t))
    }
    assert!(!vsk(&l, &tx, 1).0);
    assert!(mk(&l, &a, [2, 3], 2, &ov(big - 4, 990), &st, false, None, &id).is_none());
    // mutants: each removed check admits an inflating transaction
    let mt = |k: u32, t: &dyn Fn() -> Option<Vec<u8>>| {
        unsafe { MUT = k }
        let r = l.check(&t().unwrap(), &M);
        unsafe { MUT = 0 }
        assert!(r.is_some(), "mutant {}", k);
        r.unwrap()
    };
    mt(1, &|| f(&ov(msk(W), big + 986), &st, None, &id));
    mt(2, &|| f(&ov(big - 5 + 2048, 990), &st, None, &|i| i[0].v += 1024));
    let e = mt(3, &|| f(&o, &st, None, &id));
    assert!(e.rows[0][2] == o[0].0.al[0] ^ mul(e.rows[0][0], o[0].0.al[2] ^ 1 << 40));
    mt(4, &|| mk(&l, &a, [2, 2], 2, &ov(big, big - 14), &st, true, None, &id));
    // retry on other trees with further invoices, double spend, second hop with a dummy input and a public payout
    let o2 = [(b.n[0].inv(&p, &sh), big - 5), (a.n[4].inv(&p, &sh), 980)];
    let tx2 = mk(&l, &a, [2, 3], 4, &o2, &l.st(24, 0), false, None, &id).unwrap();
    assert!(l.apply(&tx2, &M));
    assert!(!l.apply(&tx, &M));
    let mut b = b;
    b.i[0] = o2[0].0.clone();
    junk(&mut l, 5);
    let tx3 =
        mk(&l, &b, [1, 0], 0, &[(b.i[2].clone(), 0), (b.i[3].clone(), 7)], &l.st(3, big as i64 - 15), false, None, &id)
            .unwrap();
    assert!(l.apply(&tx3, &M) && l.pool == 987);
    println!("  {} negatives rejected, bad hint rejected, mutants 1-4 inflate, retry/double spend/second hop ok", rej)
}
fn weight(p: Par, sh: Sh) {
    let mut l = Ledger::new(p, sh);
    let a = wal(&l, 1);
    junk(&mut l, 2);
    let x = [0, 0, l.rows[0][2] ^ l.rows[1][2] ^ a.i[0].al[0], l.rows[0][3] ^ l.rows[1][3] ^ a.i[0].al[1], 0];
    l.push(&[x]);
    for k in [0, 5] {
        unsafe { MUT = k }
        let s = mk(&l, &a, [0, 0], 0, &[], &l.st(0, 0), true, None, &|i| {
            i[0].top = 1;
            i[0].bot = 7;
            i[0].tile = l.rows.clone()
        })
        .unwrap();
        println!("xor-of-3-rows key, weight check {}: accepted={}", k == 0, l.check(&s, &M).is_some());
        unsafe { MUT = 0 }
    }
}
fn toy(sh: Sh) {
    let p = par("t", (4, 2, 5, 3));
    let mut l = Ledger::new(p, sh);
    junk(&mut l, 20);
    let a = wal(&l, 4);
    let n = 6000;
    let (mut h, mut f, mut g) = (0, 0, 0);
    for i in 0..n {
        let st = St { msg: hd(97, &[&(i as u32).to_le_bytes()]), ..l.st(0, -9) };
        let o = |x| [(a.i[2].clone(), x), (a.i[3].clone(), 4)];
        let c = |t: Option<Vec<u8>>| l.check(&t.unwrap(), &st.msg).is_some() as u32;
        h += c(mk(&l, &a, [0, 1], 0, &o(5), &st, false, None, &id));
        unsafe { MUT = 6 }
        f += c(mk(&l, &a, [0, 1], 0, &o(6), &st, true, None, &id));
        unsafe { MUT = 0 }
        g += c(mk(&l, &a, [0, 1], 0, &o(5), &st, true, Some((1, sh.o_o(&p), 1)), &id))
    }
    println!(
        "toy tau=2,N=8 {:?}: honest {}/{}, false sum {:.4} (best last-round cheat: direct 6/64=.094, split about 5/64=.078), one bad lane {:.4} (1/8)",
        sh,
        h,
        n,
        f as f64 / n as f64,
        g as f64 / n as f64
    )
}
fn rank(mut v: Vec<Vec<u8>>) -> usize {
    let mut r = 0;
    let n = v[0].len() * 8;
    for b in 0..n {
        if let Some(i) = (r..v.len()).find(|&i| v[i][b / 8] >> (b % 8) & 1 == 1) {
            v.swap(r, i);
            let x = v[r].clone();
            for i in r + 1..v.len() {
                if v[i][b / 8] >> (b % 8) & 1 == 1 {
                    for (a, c) in v[i].iter_mut().zip(&x) {
                        *a ^= c
                    }
                }
            }
            r += 1
        }
    }
    r
}
fn setup(p: Par, sh: Sh, pre: usize, post: usize) -> (Ledger, Wl, Wl) {
    let mut l = Ledger::new(p, sh);
    junk(&mut l, pre);
    let a = wal(&l, 8);
    let b = wal(&l, 4);
    if sh.ring {
        l.push(&[[0, 0, a.i[2].al[0], a.i[2].al[1], 0]])
    } else {
        let tx =
            mk(&l, &a, [0, 1], 0, &[(a.i[2].clone(), 5000), (a.i[3].clone(), 999)], &l.st(1, -6000), false, None, &id)
                .unwrap();
        assert!(l.apply(&tx, &M));
    }
    junk(&mut l, post);
    (l, a, b)
}
fn zk(sh: Sh, dummy: bool) {
    let p = Par { ka: 32, tau: 3, l: 4, topen: 20, w1: 0, w2: 0, gam: 0, kd: 3, mb: 6, db: 2, mt: 6, dt: 3 };
    let (l, a, b) = setup(p, sh, 100, 50);
    let dl = [0x5a3 as K, 0xc71];
    unsafe {
        FIX = Some(dl);
        SALT = Some([5; 32])
    }
    let ab = if dummy { [2, 5] } else { [2, 3] };
    let o =
        if sh.ring { vec![] } else { vec![(b.i[0].clone(), if dummy { 3990 } else { 4989 }), (a.i[4].clone(), 1000)] };
    let st = l.st(if sh.ring { 0 } else { 10 }, 0);
    let run = |e: Vec<(Dg, u8, usize, usize, K, K)>| {
        unsafe { PERT = e }
        let t = mk(&l, &a, ab, 2, &o, &st, false, None, &id).unwrap();
        unsafe { PERT = vec![] }
        t
    };
    let iv = ab.map(|i| a.n[i].tree(&p, 2).iv);
    let t0 = run(vec![]);
    let df = |t: Vec<u8>| t.iter().zip(&t0).map(|(x, y)| x ^ y).collect::<Vec<u8>>();
    let (mut all, mut mask, mut me) = (vec![], vec![], vec![]);
    for t in 0..=sh.split as usize {
        let (sw, nr) = sh.sw(&p, t);
        let dm = dom(&sh, t);
        for c in 0..sw.len() {
            for i in 0..sw[c] {
                for j in 0..p.tau {
                    all.push(df(run(vec![(iv[t], dm, j, c, 1 << i, dl[t])])))
                }
                if c < nr {
                    let e: Vec<_> = (0..p.tau).map(|j| (iv[t], dm, j, c, (1 as K) << i, dl[t])).collect();
                    mask.push(df(run(e.clone())));
                    me.push(e)
                }
            }
        }
    }
    for s in 0..sh.nin() {
        for (c, w) in sh.pw().iter().enumerate() {
            for i in 0..*w {
                for j in 0..p.tau {
                    all.push(df(run(vec![(iv[s], 6, j, c, 1 << i, dl[sh.pt(s)])])))
                }
            }
        }
    }
    let sup = |v: &Vec<Vec<u8>>| (0..t0.len()).map(|i| v.iter().fold(0, |x, y| x | y[i]).count_ones()).sum::<u32>();
    let mut aff = true;
    for r in 0..20u32 {
        let z = xk(96, &[&r.to_le_bytes()], 8);
        let (mut e, mut x) = (vec![], vec![0u8; t0.len()]);
        for i in 0..me.len() {
            if z[i / 128] >> (i % 128) & 1 == 1 {
                e.extend(me[i].clone());
                for (a, c) in x.iter_mut().zip(&mask[i]) {
                    *a ^= c
                }
            }
        }
        aff &= df(run(e)) == x
    }
    println!(
        "rank test {:?} dummy={} hidden {} support {} rank {} | masks {} support {} rank {} affine {}",
        sh,
        dummy,
        all.len(),
        sup(&all),
        rank(all.clone()),
        mask.len(),
        sup(&mask),
        rank(mask.clone()),
        aff
    );
    unsafe {
        FIX = None;
        SALT = None
    }
}
fn ledger() {
    let p = par("f", (12, 2, 12, 3));
    for split in [false, true] {
        let sh = Sh { split, ring: false };
        let (mut l, a, b) = setup(p, sh, 1000, 3);
        let st = l.st(10, 0);
        let o = [(b.i[0].clone(), 4989), (a.i[4].clone(), 1000)];
        let tx = mk(&l, &a, [2, 3], 2, &o, &st, false, None, &id).unwrap();
        if split {
            let q = |l: &Ledger, salt: Dg| {
                let ins: Vec<In> = (0..2).map(|s| l.input(&a.n[2 + s], &a.i[2 + s], 2, st.r0)).collect();
                let c = std::cell::RefCell::new(vec![]);
                assert!(
                    prove(
                        &p,
                        &sh,
                        &st,
                        &salt,
                        &ins,
                        &o,
                        &|_, s| {
                            *c.borrow_mut() = s.to_vec();
                            None
                        },
                        false,
                        None
                    )
                    .is_none()
                );
                (c.into_inner(), ins[0].bot, ins[1].bot)
            };
            let rec = |x: &Sel, y: &Sel| {
                let mut m = msk(12);
                for (u, v) in x.iter().zip(y) {
                    if u == v {
                        m &= !unrank(u.0 as usize, 12, 2)
                    }
                }
                m
            };
            let q1 = q(&l, rnd());
            let f1 = q(&l, [3; 32]);
            unsafe { SKIP = 1 << 30 }
            let (q3, f3) = (q(&l, rnd()), q(&l, [3; 32]));
            unsafe { SKIP = 0 }
            junk(&mut l, 1);
            let (q2, f2) = (q(&l, rnd()), q(&l, [3; 32]));
            println!(
                "abort+retry, true selectors {:b} {:b}; fresh salt: tile grew {:b} {:b}, other ctr {:b} {:b} (all ones = nothing learnt); control, reused salt: tile grew same query {}, other ctr {:b} {:b}",
                q1.1,
                q1.2,
                rec(&q1.0[0], &q2.0[0]),
                rec(&q1.0[1], &q2.0[1]),
                rec(&q1.0[0], &q3.0[0]),
                rec(&q1.0[1], &q3.0[1]),
                f1.0 == f2.0,
                rec(&f1.0[0], &f3.0[0]),
                rec(&f1.0[1], &f3.0[1])
            );
            println!(
                "old anchor, own tile grew, honest server: prover completes and verifies {}",
                mk(&l, &a, [2, 3], 2, &o, &st, false, None, &id).map_or(false, |t| l.check(&t, &M).is_some())
            );
            let ins: Vec<In> = (0..2).map(|s| l.input(&a.n[2 + s], &a.i[2 + s], 2, st.r0)).collect();
            println!(
                "false server answer refused by wallet sketch {}",
                (0..l.sk.w.len()).all(|t| prove(
                    &p,
                    &sh,
                    &st,
                    &rnd(),
                    &ins,
                    &o,
                    &|r, s| {
                        let mut f = l.hint(r, s);
                        f[1][t][1] ^= 1;
                        l.sk.check(st.r0, r, s, &f)
                    },
                    true,
                    None
                )
                .is_none())
            )
        }
        println!("split={} before close: table {} row sketch {}", split, l.check(&tx, &M).is_some(), vsk(&l, &tx, 0).0);
        junk(&mut l, 100);
        println!(
            "  after close: table {} row sketch {} bad hint {}",
            l.check(&tx, &M).is_some(),
            vsk(&l, &tx, 0).0,
            vsk(&l, &tx, 1).0
        );
        let (n, mut c) = (std::cell::Cell::new(0), 0);
        for i in (0..8 * tx.len()).step_by(37) {
            let mut t = tx.clone();
            t[i / 8] ^= 1 << (i % 8);
            c += 1;
            assert!(
                verify(&p, &sh, &t, &M, 0, &|r| l.anc.get(&r).copied(), &|r0, r, s| {
                    n.set(n.get() + 1);
                    Some(by_table(&l.rows[..r0], l.nb(), r, s))
                })
                .is_none()
            )
        }
        println!("  {} bit-flipped copies, table passes forced: {}", c, n.get());
        {
            let r = [l.rows[0], l.rows[1]];
            let an = |g: K| {
                let mut x = Ledger::new(p, sh);
                x.tg.insert(1, g);
                x.push(&r);
                x.anc[&2]
            };
            println!("  anchor changes with a tag: {}", an(5) != an(6))
        }
        // dust on a guessed line is not credited without the tag
        let mut g = a.i[4].clone();
        g.ck = rnd();
        let t = mk(&l, &b, [1, 2], 0, &[(g, 1), (b.i[3].clone(), 0)], &l.st(0, -1), false, None, &id).unwrap();
        assert!(l.apply(&t, &M));
        println!("  untagged dust on the line credited: {}", l.scan(&a.i[4], l.rows.len()).is_some());
        let st = l.st(10, 0);
        let sp = a.n[2].inv(&p, &sh);
        let t = mk(&l, &a, [2, 3], 4, &[(b.i[0].clone(), 989), (a.i[5].clone(), 0)], &st, false, None, &|i| {
            i[0].n = sp.n;
            i[0].c = sp.c;
            i[0].top = 0;
            i[0].bot = 0;
            i[0].v = 0;
            i[0].ti = 0;
            i[0].tile = vec![]
        })
        .unwrap();
        println!(
            "  holder burns its paid note as dummy: accepted {}, then real spend {}",
            l.apply(&t, &M),
            l.apply(&tx, &M)
        );
    }
    for (x, y) in [(false, false), (true, false), (false, true)] {
        let s = Sh { split: x, ring: y };
        zk(s, false);
        if !y {
            zk(s, true)
        }
    }
}
// test | ledger | context | reopen TRIALS | wallet | pass-p2 | [time RUNS] SET(s,f) FORM(R,D,S) mb db mt dt log-rows
// kappa
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let sh = |split, ring| Sh { split, ring };
    match a[1].as_str() {
        "test" => {
            for k in [32, 16] {
                unsafe { KA = k }
                for s in [sh(false, false), sh(true, false)] {
                    scen(par("f", (12, 2, 12, 3)), s, 3000, 61);
                    toy(s)
                }
                scen(par("f", (12, 2, 12, 3)), sh(false, true), 3000, 61);
                weight(par("f", (4, 1, 4, 1)), sh(false, true))
            }
        }
        "ledger" => {
            ledger();
            ring_junk()
        }
        "context" => {
            for o in [true, false] {
                unsafe { NOCX = o }
                println!("context binding {}", if o { "off" } else { "on" });
                context()
            }
        }
        "reopen" => times::reopen_trials(a[2].parse().unwrap()),
        "wallet" => times::wallet(),
        "pass-p2" => times::pass_p2(),
        "time" => {
            let g = |i: usize| a[i].parse::<usize>().unwrap();
            unsafe { KA = g(10) / 8 }
            times::times(&a[3], par(&a[3], (g(5), g(6), g(7), g(8))), sh(a[4] == "S", a[4] == "R"), g(9), g(2))
        }
        _ => {
            let g = |i: usize| a[i].parse::<usize>().unwrap();
            unsafe { KA = g(8) / 8 }
            scen(par(&a[1], (g(3), g(4), g(5), g(6))), sh(a[2] == "S", a[2] == "R"), 1 << g(7), 0)
        }
    }
}

fn cap(l: &Ledger, s: &[u8], m: &Dg) -> (Eff, Vec<Tree>, Vec<(Dg, u32, K, Vec<Dg>, Vec<Vec<K>>)>) {
    unsafe {
        HOOK = true;
        CAP.clear();
        CPI.clear()
    }
    let e = l.check(s, m).unwrap();
    (e, unsafe { CAP.clone() }, unsafe { CPI.clone() })
}
fn ringof(p: Par, sd: Dg, pre: usize, post: usize) -> (Ledger, Wl) {
    let sh = Sh { split: false, ring: true };
    let mut l = Ledger::new(p, sh);
    let n = Note::new(&p, &sh, sd);
    let i = n.inv(&p, &sh);
    let rr = |n: usize| {
        (0..n)
            .map(|_| {
                let v = xk(98, &[&rnd()], 2);
                [0, 0, v[0], v[1], 0]
            })
            .collect::<Vec<Row>>()
    };
    l.push(&rr(pre));
    l.push(&[[0, 0, i.al[0], i.al[1], 0]]);
    l.push(&rr(post));
    (l, Wl { n: vec![n], i: vec![i] })
}
fn merge(p: &Par, a: &Tree, b: &Tree) -> Tree {
    let mut t = a.clone();
    for i in 0..t.node.len().min(b.node.len()) {
        if t.node[i].is_none() {
            t.node[i] = b.node[i]
        }
    }
    let kn: Vec<_> = t.node.iter().enumerate().filter_map(|(i, x)| x.map(|y| (i, y))).collect();
    let n = p.tau << p.l;
    let g = Tree::grow(p, a.iv, &kn, &[]);
    let hid: Vec<_> = (0..n).filter(|i| g.node[n - 1 + i].is_none()).map(|i| (i, a.com[i])).collect();
    Tree::grow(p, a.iv, &kn, &hid)
}
fn context() {
    let rs = Sh { split: false, ring: true };
    let b = par("s", (32, 1, 32, 1));
    // one seed, two contexts, different copies; observer joins the two rings
    for (nm, q) in [
        ("zX 13 vs 8", Par { gam: 8, ..b }),
        ("k 8 vs 16", Par { kd: 4, ..b }),
        ("kappa 256 vs 128", Par { ka: 16, ..b }),
    ] {
        let sd = rnd();
        let (l1, w1) = ringof(b, sd, 300, 700);
        let (l2, w2) = ringof(q, sd, 611, 400);
        let s1 = mk(&l1, &w1, [0, 0], 0, &[], &l1.st(0, 0), false, None, &id).unwrap();
        let s2 = mk(&l2, &w2, [0, 0], 5, &[], &l2.st(0, 0), false, None, &id).unwrap();
        let (e1, _, p1) = cap(&l1, &s1, &M);
        let (e2, _, p2) = cap(&l2, &s2, &M);
        let x1 = xh(&b, &rs, &e1.nf[0], &[0; 32], p1[0].1).unwrap();
        let x2 = xh(&q, &rs, &e2.nf[0], &[0; 32], p2[0].1).unwrap();
        let hm: std::collections::HashMap<_, _> =
            l1.rows.iter().enumerate().map(|(i, r)| ((r[2] ^ x1[0], r[3] ^ x1[1]), i)).collect();
        let f: Vec<_> = l2
            .rows
            .iter()
            .enumerate()
            .filter_map(|(j, r)| hm.get(&(r[2] ^ x2[0], r[3] ^ x2[1])).map(|i| (*i, j)))
            .collect();
        println!(
            "two contexts, {}: keys differ {}, tags equal {}, iv of copy 0 equal {}, join finds {:?} (true (300,611))",
            nm,
            w1.i[0].al != w2.i[0].al,
            e1.nf == e2.nf,
            w1.n[0].tree(&b, 0).iv == w2.n[0].tree(&q, 0).iv,
            f
        )
    }
    // one seed as ring key and as ledger note, same set
    {
        let p = par("s", (12, 2, 12, 3));
        let ts = Sh { split: false, ring: false };
        let sd = rnd();
        let (lr, wr) = ringof(b, sd, 300, 700);
        let mut l = Ledger::new(p, ts);
        junk(&mut l, 500);
        let mut a = wal(&l, 6);
        a.n[2] = Note::new(&p, &ts, sd);
        a.i[2] = a.n[2].inv(&p, &ts);
        let t =
            mk(&l, &a, [0, 1], 0, &[(a.i[2].clone(), 5000), (a.i[3].clone(), 999)], &l.st(1, -6000), false, None, &id)
                .unwrap();
        assert!(l.apply(&t, &M));
        junk(&mut l, 500);
        let o = [(a.i[4].clone(), 4989), (a.i[5].clone(), 1000)];
        for (cr, ct) in [(1, 4), (0, 0)] {
            let s = mk(&lr, &wr, [0, 0], cr, &[], &lr.st(0, 0), false, None, &id).unwrap();
            let t = mk(&l, &a, [2, 3], ct, &o, &l.st(10, 0), false, None, &id).unwrap();
            let (e1, t1, p1) = cap(&lr, &s, &M);
            let (e2, t2, p2) = cap(&l, &t, &M);
            let x1 = xh(&b, &rs, &e1.nf[0], &[0; 32], p1[0].1).unwrap();
            let x2 = xh(&p, &ts, &e2.nf[0], &p2[0].0, p2[0].1).unwrap();
            let ic: Vec<K> = l.rows.iter().map(|r| inv(r[0])).collect();
            let mut f = vec![];
            for (i, k) in lr.rows.iter().enumerate() {
                let al = k[2] ^ x1[0] ^ x2[0];
                for (j, r) in l.rows.iter().enumerate() {
                    let u = mul(r[2] ^ al, ic[j]);
                    if u >> W == 0 {
                        f.push((i, j, r[4] ^ u))
                    }
                }
            }
            println!(
                "ring copy {} + spend copy {}: iv equal {}, observer finds (signer,row,value) {:?} (true (300,500,5000))",
                cr,
                ct,
                t1[0].iv == t2[0].iv,
                f
            );
        }
    }
}
// rollback: one copy is released twice, and an observer signs under its tag. One trial:
// the forger's grinding queries and seconds, or None if it gave up or a lane kept its hidden seed.
fn reopen() -> Option<(u32, f64)> {
    let rs = Sh { split: false, ring: true };
    let p = par("s", (32, 1, 32, 1));
    let (l, w) = ringof(p, rnd(), 300, 700);
    let st = l.st(0, 0);
    let s1 = mk(&l, &w, [0, 0], 0, &[], &st, false, None, &id).unwrap();
    let s2 = mk(&l, &w, [0, 0], 0, &[], &St { msg: [1; 32], ..st.clone() }, false, None, &id).unwrap();
    let (e1, t1, p1) = cap(&l, &s1, &M);
    let (_, t2, _) = cap(&l, &s2, &[1; 32]);
    let g = merge(&p, &t1[0], &t2[0]);
    let nn = p.tau << p.l;
    if g.node[nn - 1..].iter().any(|x| x.is_none()) {
        return None;
    }
    let su = g.vole(&p, 6, &[], &rs.pw(), 0).0;
    let pp: Vec<K> = su[0].iter().zip(&p1[0].4[0]).map(|(x, y)| x ^ y).collect();
    let x = xh(&p, &rs, &e1.nf[0], &[0; 32], p1[0].1).unwrap();
    let j = l.rows.iter().position(|r| r[2] == pp[0] ^ x[0]).unwrap();
    assert!(j == 300);
    let mut perm = vec![0; 8];
    perm[0] = p1[0].2 as usize;
    unsafe { OVR = vec![(e1.nf[0], g, p1[0].3.clone())] }
    let i0 = In {
        note: Note { a: pp, sd: [0; 32], id: 0, ring: true, ni: 0.into(), perm, lv: vec![], h: e1.nf[0] },
        n: [0; 32],
        c: p1[0].1,
        cp: 0,
        top: unrank(j / 32, 32, 1),
        bot: unrank(j % 32, 32, 1),
        ti: 0,
        tile: vec![],
        v: 0,
    };
    let t0 = T::now();
    unsafe { STOP = times::FORGER_QUERIES }
    let f = prove(
        &p,
        &rs,
        &St { msg: [2; 32], ..st.clone() },
        &rnd(),
        &[i0],
        &[],
        &|r, s| Some(fold(&l.rows, 32, r, s)),
        false,
        None,
    );
    let r = (unsafe { USED } + 1, t0.elapsed().as_secs_f64());
    unsafe {
        OVR.clear();
        STOP = u32::MAX
    }
    assert!(l.check(&f?, &[2; 32]).unwrap().nf == e1.nf);
    Some(r)
}
// altered ring signatures: how many force a table pass
fn ring_junk() {
    let rs = Sh { split: false, ring: true };
    let p = par("f", (32, 1, 32, 1));
    let (l, w) = ringof(p, rnd(), 300, 700);
    let s = mk(&l, &w, [0, 0], 0, &[], &l.st(0, 0), false, None, &id).unwrap();
    let (n, mut c) = (std::cell::Cell::new(0), 0);
    for i in (0..8 * s.len()).step_by(7) {
        let mut t = s.clone();
        t[i / 8] ^= 1 << (i % 8);
        c += 1;
        unsafe {
            CAP.clear();
            CPI.clear()
        }
        assert!(
            verify(&p, &rs, &t, &M, l.rows.len(), &|r| l.anc.get(&r).copied(), &|r0, r, s| {
                n.set(n.get() + 1);
                Some(by_table(&l.rows[..r0], l.nb(), r, s))
            })
            .is_none()
        )
    }
    println!("ring: {} bit-flipped copies, table passes forced: {}", c, n.get())
}

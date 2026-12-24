#![allow(static_mut_refs)]
mod attacks;
mod base;
mod relation;
mod tx;
use std::time::Instant as T;
use {base::*, relation::*, tx::*};
fn par(n: &str, s: (usize, usize, usize, usize)) -> Par {
    let (tau, l, topen, w2) = match n {
        "s" => (10, 12, 99, 11),
        "f" => (15, 8, 93, 11),
        _ => (2, 3, 6, 0),
    };
    let t = tau == 2;
    Par {
        tau,
        l,
        topen,
        w1: if t { 0 } else { 18 },
        w2,
        gam: if t { 0 } else { 8 },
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
                .map(|x| {
                    if sh.ring {
                        [0, 0, x[2], x[3], 0]
                    } else {
                        [x[0], if sh.full { x[1] } else { 0 }, x[2], x[3], x[4] & msk(W)]
                    }
                })
                .collect::<Vec<_>>(),
        );
        i += c
    }
}
#[derive(Clone)]
struct Wl {
    t: Vec<Tree>,
    n: Vec<Note>,
    i: Vec<Inv>,
}
fn wal(l: &Ledger, seed: u8, n: K) -> Wl {
    let seed = &wseed(&hd(95, &[&[seed]]), &l.p, &l.sh);
    let t: Vec<Tree> = (0..1 << l.p.kd).map(|i| tree(&l.p, seed, i)).collect();
    let f: Vec<&Tree> = t.iter().collect();
    let n: Vec<Note> = (0..n).map(|i| Note::new(&l.p, &l.sh, seed, i, &f, (99, 0))).collect();
    let i = n.iter().map(|x| x.inv(&l.p, &l.sh, 0)).collect();
    Wl { t, n, i }
}
// spend notes a,b using trees ta (and ta+1 in the split and two-tree forms); ed edits the witness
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
    let mut ins: Vec<In> =
        (0..l.sh.nin()).map(|s| l.input(&w.n[ab[s]], &w.i[ab[s]], ta + l.sh.po(s), 0, st.r0)).collect();
    ed(&mut ins);
    let tr: Vec<&Tree> = w.t[ta..ta + l.sh.nt()].iter().collect();
    // secret and content-derived: equal inputs repeat the same bytes, different inputs get independent streams
    // the wallet's own tiles, cut at r0, are checked and hashed into the salt with the first counter
    // (MUT = 14 skips this; see relation.rs)
    let (nb, m14) = (l.nb(), mu(14));
    if l.sh.split
        && !force
        && !m14
        && ins.iter().any(|i| {
            let t = l.tile(i.ti * nb, l.rows.len());
            !i.tile.is_empty()
                && (i.tile.len() != nb.min(st.r0 - i.ti * nb)
                    || !l.rs.tile_ok(i.ti, &[&i.tile[..], &t[i.tile.len()..]].concat()))
        })
    {
        return None;
    }
    let ex = if m14 {
        [0; 32]
    } else {
        hd(94, &[&unsafe { SKIP }.to_le_bytes(), &kb(&ins.iter().flat_map(|i| i.tile.concat()).collect::<Vec<_>>())])
    };
    let salt = if l.sh.split {
        xk(
            98,
            &[
                &ins[0].note.seed,
                &tr[0].dig,
                &tr[1].dig,
                &ex,
                format!(
                    "{:?}",
                    (
                        l.p,
                        l.sh,
                        st.r0,
                        st.anc,
                        st.msg,
                        st.fee,
                        st.pay,
                        ins.iter().map(|i| (i.note.h, i.n, i.top, i.bot, i.v, i.z)).collect::<Vec<_>>(),
                        o.iter().map(|x| (x.0.al.clone(), x.1)).collect::<Vec<_>>()
                    )
                )
                .as_bytes(),
            ],
            1,
        )[0]
    } else {
        0
    };
    prove(
        &l.p,
        &l.sh,
        st,
        &tr,
        salt,
        &ins,
        o,
        &|r, s| {
            if l.sh.split {
                unsafe {
                    QRY = s.to_vec();
                    if ABORT {
                        return None;
                    }
                }
                l.sk.check(st.r0, r, s, &l.hint(r, s), l.tile(st.r0, st.r0))
            } else {
                Some(fold(&l.rows[..st.r0], nb, r, s))
            }
        },
        force,
        ch,
    )
}
static mut QRY: Vec<Sel> = vec![];
static mut ABORT: bool = false;
const M: Dg = [7; 32];
fn id(_: &mut Vec<In>) {}
fn vsk(l: &Ledger, tx: &[u8], bad: K) -> (bool, f64, f64) {
    let t = std::cell::Cell::new(0.);
    let t0 = T::now();
    let ok = verify(
        &l.p,
        &l.sh,
        tx,
        &M,
        &|r| l.anc.get(&r).copied(),
        &|r0, r, s, u| {
            if mu(13) {
                return l
                    .sk
                    .check(r0, r, s, &l.hint(r, s), l.tile(r0, r0))
                    .map(|f| f.iter().zip(u).map(|(f, t)| dot(t, f)).collect());
            }
            let t1 = T::now();
            let mut h = rowhint(&l.rows[..r0], l.nb(), r, u);
            let mut x = l.tile(r0, l.rows.len()).to_vec();
            t.set(t1.elapsed().as_secs_f64());
            h[0][3][0] ^= bad & 1;
            if bad > 1 {
                x[0][2] ^= 1
            }
            l.rs.check(r0, r, s, u, &h, &x)
        },
        &|_| true,
    )
    .is_some();
    (ok, t0.elapsed().as_secs_f64() - t.get(), t.get())
}
fn scen(p: Par, sh: Sh, rows: usize, neg: usize) {
    let mut l = Ledger::new(p, sh);
    l.rows.reserve_exact(rows + 16);
    junk(&mut l, rows / 2);
    let t0 = T::now();
    let a = wal(&l, 1, 6);
    let ts = t0.elapsed().as_secs_f64();
    let b = wal(&l, 2, 4);
    if sh.ring {
        l.push(&[[0, 0, a.i[0].al[0], a.i[0].al[1], 0]]);
        junk(&mut l, rows / 2 - 1);
        let st = l.st(0, 0);
        let t0 = T::now();
        let s = mk(&l, &a, [0, 0], 0, &[], &st, false, None, &id).unwrap();
        let tp = t0.elapsed().as_secs_f64();
        let t0 = T::now();
        let e = l.check(&s, &M).unwrap();
        let tv = t0.elapsed().as_secs_f64();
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
            "ring {:?} split={} R={} sig {} B; links, wrong msg/non-member/zero selector rejected",
            (p.tau, p.l, p.mb, p.db, p.mt, p.dt),
            sh.split,
            rows,
            s.len()
        );
        eprintln!("sign {:.3}s verify {:.3}s", tp, tv);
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
    let t0 = T::now();
    let tx = mk(&l, &a, [2, 3], 2, &o, &st, false, None, &id).unwrap();
    let tp = t0.elapsed().as_secs_f64();
    let t0 = T::now();
    assert!(l.check(&tx, &M).is_some());
    let tv = t0.elapsed().as_secs_f64();
    let v = vsk(&l, &tx, 0);
    assert!(v.0);
    println!("tx {:?} {:?} R={} : {} B, hint {} B", (p.tau, p.l, p.mb, p.mt), sh, rows, tx.len(), 64 * l.nb());
    eprintln!(
        "8 trees+6 notes {:.3}s, prove {:.3}s (incl. table pass), verify own table {:.3}s, row sketch+hint {:.4}s, hint made in {:.3}s",
        ts, tp, tv, v.1, v.2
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
    no("z", f(&o, &st, None, &|i| i[1].z ^= 4));
    no(
        "r",
        f(&o, &st, None, &|i| {
            i[0].note.a[3] ^= 1;
            i[0].z ^= 1
        }),
    );
    no("u", f(&ov(big - 4, 990), &st, None, &|i| i[0].note.a[2] ^= 1));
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
    assert!(!vsk(&l, &tx, 1).0 && !vsk(&l, &tx, 2).0);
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
    {
        let e = mt(3, &|| f(&o, &st, None, &id));
        assert!(e.rows[0][2] == o[0].0.al[0] ^ mul(e.rows[0][0], o[0].0.al[2] ^ 1 << 40))
    }
    mt(4, &|| mk(&l, &a, [2, 2], 2, &ov(big, big - 14), &st, true, None, &id));
    // retry on other trees with further invoices, double spend, second hop with a dummy input and a public payout
    let o2 = [(b.n[0].inv(&p, &sh, 1), big - 5), (a.n[4].inv(&p, &sh, 1), 980)];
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
    let a = wal(&l, 1, 1);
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
    let a = wal(&l, 1, 4);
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
        "toy tau=2,N=8 {:?}: honest {}/{}, false sum {:.4} (best last-round cheat D/64; split + 1/64 at Delta_B), one bad lane {:.4} (1/8)",
        sh,
        h,
        n,
        f as f64 / n as f64,
        g as f64 / n as f64
    )
}
// test | attacks | rank | SET(s,f) FLAGS(S split, R ring, C full coin, 2 two trees) mb db mt dt log-rows; sizes on
// stdout, times on stderr
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let sh = |split, ring, full| Sh { split, ring, full, two: false };
    match a[1].as_str() {
        "test" => {
            assert!(mul(inv(12345), 12345) == 1);
            for s in [sh(false, false, false), sh(true, false, false), sh(false, false, true), sh(true, false, true)] {
                scen(par("f", (12, 2, 12, 3)), s, 3000, 61);
                toy(s)
            }
            {
                let s = Sh { two: true, ..sh(false, false, true) };
                scen(par("f", (12, 2, 12, 3)), s, 3000, 61);
                toy(s)
            }
            for x in [false, true] {
                scen(par("f", (12, 2, 12, 3)), sh(x, true, false), 3000, 61)
            }
            weight(par("f", (4, 1, 4, 1)), sh(false, true, false))
        }
        "attacks" => attacks::all(),
        "rank" => attacks::zks(),
        _ => {
            let g = |i: usize| a[i].parse::<usize>().unwrap();
            scen(
                par(&a[1], (g(3), g(4), g(5), g(6))),
                Sh { two: a[2].contains('2'), ..sh(a[2].contains('S'), a[2].contains('R'), a[2].contains('C')) },
                1 << g(7),
                0,
            )
        }
    }
}

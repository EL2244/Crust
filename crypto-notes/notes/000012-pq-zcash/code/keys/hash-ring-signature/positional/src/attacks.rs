// rank test and attacks (each run with one check off = mutant, and on)
use crate::*;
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
    let a = wal(&l, 1, 8);
    let b = wal(&l, 2, 4);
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
    let p = Par { tau: 3, l: 4, topen: 20, w1: 0, w2: 0, gam: 0, kd: 3, mb: 6, db: 2, mt: 6, dt: 3 };
    let (l, a, b) = setup(p, sh, 100, 50);
    let dl = [0x5a3 as K, 0xc71];
    unsafe { FIX = Some(dl) }
    let ab = if dummy { [2, 5] } else { [2, 3] };
    let o =
        if sh.ring { vec![] } else { vec![(b.i[0].clone(), if dummy { 3990 } else { 4989 }), (a.i[4].clone(), 1000)] };
    let st = l.st(if sh.ring { 0 } else { 10 }, 0);
    let run = |e: Vec<(K, u8, K, usize, usize, K, K)>| {
        unsafe { PERT = e }
        let t = mk(&l, &a, ab, 2, &o, &st, false, None, &id).unwrap();
        unsafe { PERT = vec![] }
        t
    };
    let t0 = run(vec![]);
    let a0 =
        8 * t0.len() - if sh.split { 0 } else { 4 } - 128 * sh.da(&p) - 44 - (1 + sh.two as usize) * (20 * 128 + 768); // a_0 is a function of the rest, so the test masks it
    let df = |t: Vec<u8>| {
        let mut v = t.iter().zip(&t0).map(|(x, y)| x ^ y).collect::<Vec<u8>>();
        for i in a0..a0 + 128 {
            v[i / 8] &= !(1 << (i % 8))
        }
        v
    };
    let (mut all, mut mask, mut me) = (vec![], vec![], vec![]);
    for t in 0..=sh.split as usize {
        let (sw, nr) = sh.sw(&p, t);
        let iv = a.t[2 + t].iv;
        for c in 0..sw.len() {
            for i in 0..sw[c] {
                for j in 0..p.tau {
                    all.push(df(run(vec![(iv, 7, 0, j, c, 1 << i, dl[t])])))
                }
                if c < nr {
                    let e: Vec<_> = (0..p.tau).map(|j| (iv, 7u8, 0 as K, j, c, (1 as K) << i, dl[t])).collect();
                    mask.push(df(run(e.clone())));
                    me.push(e)
                }
            }
        }
    }
    for s in 0..sh.nin() {
        let (t, u) = (sh.pt(s), sh.po(s));
        for (c, w) in sh.pw().iter().enumerate() {
            for i in 0..*w {
                for j in 0..p.tau {
                    all.push(df(run(vec![(a.t[2 + u].iv, 6, a.n[ab[s]].lab[2 + u], j, c, 1 << i, dl[t])])))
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
    assert!(
        aff && rank(all.clone()) == all.len() && sup(&all) as usize == all.len() && sup(&mask) as usize == rank(mask)
    );
    unsafe { FIX = None }
}
pub fn zks() {
    for (x, y, z, two) in [
        (false, false, false, false),
        (true, false, false, false),
        (false, false, true, false),
        (true, false, true, false),
        (false, false, true, true),
        (false, true, false, false),
        (true, true, false, false),
    ] {
        let s = Sh { split: x, ring: y, full: z, two };
        zk(s, false);
        if !y {
            zk(s, true)
        }
    }
}
fn both(n: &str, k: u32, f: &dyn Fn() -> bool) {
    unsafe { MUT = k }
    let a = f();
    unsafe { MUT = 0 }
    let b = f();
    println!("{:<58} check off: {:<5} check on: {}", n, a, b);
    assert!(a && !b, "{}", n)
}
fn dum(i: &mut In) {
    i.top = 0;
    i.bot = 0;
    i.v = 0;
    i.ti = 0;
    i.tile = vec![];
    i.z = i.note.a[3]
}
fn pay(l: &mut Ledger, s: u8, i: &Inv, v: K) -> usize {
    let c = wal(l, s, 3);
    let t =
        mk(l, &c, [0, 1], 0, &[(i.clone(), v), (c.i[2].clone(), 0)], &l.st(0, -(v as i64)), false, None, &id).unwrap();
    assert!(l.apply(&t, &M));
    l.rows.len() - 2
}
fn renote(l: &Ledger, a: &mut Wl, j: usize, k: (usize, K)) {
    a.n[j] = Note::new(&l.p, &l.sh, &a.n[j].seed, j as K, &a.t.iter().collect::<Vec<_>>(), k);
    a.i[j] = a.n[j].inv(&l.p, &l.sh, 0)
}
fn ex(
    l: &mut Ledger,
    a: &Wl,
    ab: [usize; 2],
    ta: usize,
    v: i64,
    r0: Option<St>,
    force: bool,
    e: &dyn Fn(&mut Vec<In>),
) -> bool {
    let o = [(a.n[7].inv(&l.p, &l.sh, ta as u32 + 1), 0), (a.n[7].inv(&l.p, &l.sh, ta as u32 + 20), 0)];
    mk(l, a, ab, ta, &o, &St { pay: v, ..r0.unwrap_or(l.st(0, 0)) }, force, None, e).map_or(false, |t| l.apply(&t, &M))
}
pub fn all() {
    let p = par("f", (12, 2, 12, 3));
    for (split, full, two) in [(false, false, false), (true, true, false), (false, true, true)] {
        let sh = Sh { split, ring: false, full, two };
        println!("{:?}  (true = attack succeeds)", sh);
        let su = || {
            let (l, a, b) = setup(p, sh, 1000, 3);
            let o = [(b.i[0].clone(), 4989), (a.i[4].clone(), 1000)];
            let st = l.st(10, 0);
            (l, a, o, st)
        };
        if split {
            let q = |l: &Ledger, a: &Wl, o: &[(Inv, K)], st: &St, e: &dyn Fn(&mut Vec<In>)| unsafe {
                ABORT = true;
                QRY = vec![];
                mk(l, a, [2, 3], 2, o, st, false, None, e);
                ABORT = false;
                QRY.clone()
            };
            let rec = |x: &[Sel], y: &[Sel]| {
                let mut m = msk(12);
                for (u, v) in x[0].iter().zip(&y[0]) {
                    if u == v {
                        m &= !unrank(u.0 as usize, 12, 2)
                    }
                }
                m == unrank(1000 % 66, 12, 2)
            };
            both("server recovers selector after the tile grew", 14, &|| {
                let (mut l, a, o, st) = su();
                let x = q(&l, &a, &o, &st, &id);
                junk(&mut l, 1);
                rec(&x, &q(&l, &a, &o, &st, &id))
            });
            both("same with another grinding start", 14, &|| {
                let (l, a, o, st) = su();
                let x = q(&l, &a, &o, &st, &id);
                unsafe { SKIP = 1 << 30 }
                let y = q(&l, &a, &o, &st, &id);
                unsafe { SKIP = 0 }
                rec(&x, &y)
            });
            both("abort after a true F (old anchor, open tile)", 14, &|| {
                let (mut l, a, o, st) = su();
                junk(&mut l, 1);
                mk(&l, &a, [2, 3], 2, &o, &st, false, None, &id).is_none()
            });
            both("query leaves with a truncated own tile", 14, &|| {
                let (l, a, o, st) = su();
                !q(&l, &a, &o, &st, &|i| {
                    i[0].tile.pop();
                })
                .is_empty()
            });
            both("query leaves with a corrupted own tile", 14, &|| {
                let (l, a, o, st) = su();
                !q(&l, &a, &o, &st, &|i| i[0].tile[0][2] ^= 1).is_empty()
            })
        }
        both("table and sketch validators split on an old anchor", 13, &|| {
            let (mut l, a, o, st) = su();
            let t = mk(&l, &a, [2, 3], 2, &o, &st, false, None, &id).unwrap();
            assert!(vsk(&l, &t, 0).0);
            junk(&mut l, 100);
            l.check(&t, &M).is_some() != vsk(&l, &t, 0).0
        });
        both("spam: free variants force table passes", 12, &|| {
            let (l, a, o, st) = su();
            let t = mk(&l, &a, [2, 3], 2, &o, &st, false, None, &id).unwrap();
            unsafe { WORK = [0; 2] }
            for i in (0..t.len()).step_by(37) {
                let mut u = t.clone();
                u[i] ^= 1;
                assert!(l.check(&u, &M).is_none())
            }
            unsafe { WORK[1] > 0 }
        });
        both("spam: free variants force tree rebuilds (20-bit stamp)", 15, &|| {
            let (l, a, o, st) = su();
            let t = mk(&l, &a, [2, 3], 2, &o, &st, false, None, &id).unwrap();
            let c = stamp(&hd(19, &[&t]), 20);
            let rl = |u: &[u8]| (mu(15) || stamp_ok(&hd(19, &[u]), c, 20)) && l.check(u, &M).is_some();
            assert!(rl(&t));
            unsafe { WORK = [0; 2] }
            for i in 99..115 {
                let mut u = t.clone();
                u[i] ^= 1;
                assert!(!rl(&u))
            }
            unsafe { WORK[0] > 0 }
        });
        both("spam: replay of a mined tx forces a pass", 12, &|| {
            let (mut l, a, o, st) = su();
            let t = mk(&l, &a, [2, 3], 2, &o, &st, false, None, &id).unwrap();
            assert!(l.apply(&t, &M));
            unsafe { WORK = [0; 2] }
            assert!(!l.apply(&t, &M));
            unsafe { WORK[1] > 0 }
        });
        both("paid note used as dummy (other nonce) is burnt", 11, &|| {
            let (mut l, a, _, _) = su();
            let n = a.n[2].inv(&p, &sh, 9).n;
            assert!(ex(&mut l, &a, [2, 3], 4, 999, None, false, &|i| {
                dum(&mut i[0]);
                i[0].n = n
            }));
            !ex(&mut l, &a, [2, 5], 2, 5000, None, false, &id)
        });
        both("invoice paid twice: second row is burnt", 11, &|| {
            let (mut l, a, _, _) = su();
            let x = pay(&mut l, 3, &a.i[2], 77);
            assert!(ex(&mut l, &a, [2, 5], 2, 5000, None, false, &id));
            let i = l.input(&a.n[2], &a.i[2], 4, x, x + 4);
            let r = ex(&mut l, &a, [2, 6], 4, 77, None, false, &|v| v[0] = i.clone());
            assert!(!ex(&mut l, &a, [2, 4], 6, 5000, None, false, &id));
            !r
        });
        both("both rows of one invoice in one tx refused", 11, &|| {
            let (mut l, a, _, _) = su();
            let x = pay(&mut l, 3, &a.i[2], 77);
            let i = l.input(&a.n[2], &a.i[2], 2 + sh.po(1), x, x + 2);
            !ex(&mut l, &a, [2, 2], 2, 5077, None, false, &|v| v[1] = i.clone())
        });
        both("dummy under an old anchor names a later row: burn", 9, &|| {
            let (mut l, a, _, _) = su();
            let st = St { r0: 1000, anc: l.anc[&1000], ..l.st(0, 0) };
            let mut i = l.input(&a.n[2], &a.i[2], 2, 0, 1005);
            i.v = 0;
            i.tile.truncate(1000 % 66);
            ex(&mut l, &a, [2, 5], 2, 0, Some(st), true, &|v| v[0] = i.clone());
            !ex(&mut l, &a, [2, 6], 4, 5000, None, false, &id)
        });
        both("free z: double spend", 10, &|| {
            let (mut l, a, _, _) = su();
            assert!(ex(&mut l, &a, [2, 5], 2, 5000, None, false, &id));
            ex(&mut l, &a, [2, 6], 4, 5000, None, true, &|i| i[0].z ^= 1)
        });
        both("respend after nb changes (same rows, same set)", 16, &|| {
            let (mut l, a, _, _) = su();
            assert!(ex(&mut l, &a, [2, 3], 2, 5999, None, false, &id));
            let q = par("f", (13, 2, 12, 3));
            assert!(!l.grow(q));
            let mut m = Ledger::new(q, sh);
            m.push(&l.rows);
            m.nf = l.nf.clone();
            m.pool = l.pool;
            let r = ex(&mut m, &a, [2, 3], 4, 5999, None, false, &id)
                || ex(&mut m, &a, [2, 3], 6, 5999, None, true, &|i| {
                    for x in i.iter_mut() {
                        x.n = x.note.inv(&q, &sh, 0).n
                    }
                }); // also with a nonce valid under the new nb, forced proof
            assert!(r == (m.pool < 0));
            r
        });
        for q in [(12, 2, 14, 3), (12, 2, 12, 4)] {
            let (mut l, a, _, _) = su();
            assert!(ex(&mut l, &a, [2, 5], 2, 5000, None, false, &id) && l.grow(par("f", q)));
            let b = wal(&l, 1, 8);
            assert!(
                b.n[3].h == a.n[3].h
                    && !ex(&mut l, &b, [2, 6], 4, 5000, None, true, &id)
                    && ex(&mut l, &b, [3, 6], 6, 999, None, false, &id)
            );
            println!("top grown to {:?}: same notes from the seed, respend refused, unspent note is spent", q)
        }
        both("cap: row past the tag width is credited (toy width 11)", 8, &|| {
            let (mut l, a, o, _) = su();
            l.rw = 11;
            junk(&mut l, 1055 - 1005);
            let t = mk(&l, &a, [2, 3], 2, &o, &l.st(10, 0), false, None, &id).unwrap();
            l.apply(&t, &M)
        });
        both("two r under one h: double spend", 7, &|| {
            let (mut l, mut a, _, _) = su();
            renote(&l, &mut a, 4, (4, 5));
            pay(&mut l, 3, &a.i[4], 77);
            assert!(ex(&mut l, &a, [4, 5], 2, 77, None, false, &id));
            ex(&mut l, &a, [4, 6], 4, 77, None, true, &|i| {
                i[0].note.a[3] ^= 5;
                i[0].z ^= 5
            })
        })
    }
}

use rowcarry::{field::*, hash::*, link::*, pcs::*, poly::*};
use std::time::Instant;
use {Chk::*, Fmt::*, Kind::*, Mode::*};
/// Largest agreement bound a that t queries cover, and the pins it needs.
/// Each pin gives 243 = 256 - 13 bits, for a field of 2^256 elements and degree below 2^13.
fn size(mut p: Lp, lam: f64) -> Option<(Lp, usize)> {
    if p.kind == Exact {
        return (p.bits(0, 256).0 >= lam).then_some((p, 0));
    }
    let a = (p.n() as f64 * 2f64.powf(-(lam - p.g as f64) / p.t as f64)) as usize + 1;
    if a < (8192 + p.c() - 1) / p.c() {
        return None;
    }
    p.u = 0;
    p.u = ((lam - p.bits(a, 256).1) / 243.).ceil() as usize;
    Some((p, a))
}
/// Calls plus mu times products, the price that the shape search minimises.
fn model(p: &Lp, mu: f64) -> f64 {
    let (c, t, u) = (p.c(), p.t, p.u);
    let tern = (p.mode == Tern) as usize;
    let both = if p.kind == Stored { 2 } else { 1 };
    let m = if p.chk == One {
        14
    } else if let Pts(_) = p.fmt {
        13 + c * (1 + lg(c))
    } else {
        13 + c - lg(c)
    };
    (t * (((c + 1 - tern) / 2).max(1) + p.h) + t * p.q / 2 + u * both) as f64
        + (t * (lg(p.s()) + 12 * !p.s().is_power_of_two() as usize)) as f64 / 256.
        + mu * (t * m + 26 * u * both) as f64
}
/// Cheapest shape of blow-up at most b; odd = leaf widths are not rounded up to a power of two.
fn best(mode: Mode, kind: Kind, b: usize, g: u32, lam: f64, odd: bool) -> (Lp, usize) {
    let mut o: Option<(f64, (Lp, usize))> = None;
    for fmt in [Pts(1), Pts(2), Pts(3), Pts(5), Pts(7), Inter(1), Inter(2), Inter(3), Inter(4), Inter(5)] {
        for t in 14..100 {
            for q in 1..6 {
                for h in 2..14 {
                    let p = Lp {
                        ln: 13,
                        mode,
                        fmt,
                        t,
                        q,
                        h,
                        u: 0,
                        kind,
                        chk: if kind == Exact && matches!(fmt, Pts(_)) { One } else { Whole },
                        g,
                    };
                    if p.n() * if odd { p.c() } else { 1 << lg(p.c()) } > 8192 * b
                        || o.map_or(false, |o| model(&p, 0.04) > o.0)
                    {
                        continue;
                    }
                    if let Some(x) = size(p, lam) {
                        let c = model(&x.0, 0.04);
                        if o.map_or(true, |o| c < o.0) {
                            o = Some((c, x));
                        }
                    }
                }
            }
        }
    }
    o.unwrap().1
}
fn ms(mut f: impl FnMut()) -> f64 {
    (0..7)
        .map(|_| {
            let t = Instant::now();
            f();
            t.elapsed().as_secs_f64() * 1e3
        })
        .fold(1e9, f64::min)
}
/// Prints shape | bits of the query and pin terms (999: no pin term) | calls + products beyond the bare host, priced at
/// mu = 0.02 and 0.04 | bytes | times.
fn go(name: &str, (p, a): (Lp, usize)) {
    let w = Weak::default();
    let f = from_roots(&Rng::new(1).fs::<F256>(8191), 8192);
    let rt = [1, 2, 3, 4];
    let sg = if p.kind == Stored { start(&w, &[], &rt, &f).0.chal() } else { Z };
    let u = U::exact(&p, &w, &f);
    let o = Obj::pinned(&p, &w, u.clone(), sg, &f);
    let d = [o.d(&p)];
    let run = |r: Role| {
        let pf = prove(&p, &w, r, &[&o], &rt, &f, &mut |_| None).pf;
        let ds = &d[..(r == Role::Load) as usize];
        let a = verify::<F256>(&p, &w, r, ds, 13, pf.clone()).unwrap().0;
        assert!(mle(&f, &a.rho) == a.v);
        let c = counted(|| verify::<C<F256>>(&p, &w, r, ds, 13, pf.clone()).unwrap()).1;
        (
            c[0] as f64,
            (c[1] + c[2] + c[3]) as f64,
            32. * pf.len() as f64,
            ms(|| {
                prove(&p, &w, r, &[&o], &rt, &f, &mut |_| None);
            }),
            ms(|| {
                verify::<F256>(&p, &w, r, ds, 13, pf.clone()).unwrap();
            }),
        )
    };
    let (h, i) = (run(Role::Host), run(Role::Load));
    let s = if p.kind == Stored { run(Role::Store) } else { h };
    let b = p.bits(a, 256);
    let (te, tu) = (
        ms(|| {
            word(&p, &f);
        }),
        ms(|| {
            U::exact(&p, &w, &f);
        }),
    );
    let tp = ms(|| {
        Obj::pinned(&p, &w, u.clone(), sg, &f);
    }) - ms(|| {
        std::hint::black_box(u.clone());
    });
    println!(
        "{name} | {:?} {:?} t{} q{} h{} u{} x{:.1} g{} | bits {:.1}/{:.0} | load {}+{}m = {:.0}/{:.0} | store {}+{}m = {:.0}/{:.0} | {:.1} KB | enc {:.1} hash {:.1} pins {:.1} P-load {:.1} P-store {:.1} V {:.3} ms",
        p.mode,
        p.fmt,
        p.t,
        p.q,
        p.h,
        p.u,
        (p.n() * p.c()) as f64 / 8192.,
        p.g,
        b.0,
        b.1.min(999.),
        i.0 - h.0,
        i.1 - h.1,
        i.0 - h.0 + 0.02 * (i.1 - h.1),
        i.0 - h.0 + 0.04 * (i.1 - h.1),
        s.0 - h.0,
        s.1 - h.1,
        s.0 - h.0 + 0.02 * (s.1 - h.1),
        s.0 - h.0 + 0.04 * (s.1 - h.1),
        (i.2 - h.2) / 1024.,
        te,
        tu - te,
        tp.max(0.),
        i.3 - h.3,
        s.3 - h.3,
        i.4 - h.4
    );
}
fn main() {
    let s = Rng::new(1).fs::<F256>(8191);
    println!(
        "from_roots 8191: {:.2} ms; list_hash {:.2} ms",
        ms(|| {
            from_roots(&s, 8192);
        }),
        ms(|| {
            list_hash(&s);
        })
    );
    let l =
        |mode, fmt, t, q, h, kind, chk| size(Lp { ln: 13, mode, fmt, t, q, h, u: 0, kind, chk, g: 0 }, 128.).unwrap();
    go("Stored, 8 rows", l(Bin, Inter(3), 32, 1, 9, Stored, Whole));
    go("Stored, 16 rows", l(Bin, Inter(4), 22, 3, 9, Stored, Whole));
    go("Stored, Johnson radius", l(Bin, Inter(1), 67, 1, 10, Stored, Whole));
    for b in [16, 64] {
        for k in [Exact, Stored, Canon] {
            for m in [Bin, Tern] {
                go(&format!("{k:?}"), best(m, k, b, 0, 128., false));
            }
            go(&format!("{k:?} odd"), best(Tern, k, b, 0, 128., true));
        }
    }
    for k in [Exact, Stored, Canon] {
        go(&format!("{k:?} grind"), best(Tern, k, 16, 16, 128., true));
    }
}

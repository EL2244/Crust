// arguments: m a b nf kr xw n bits wallet-zeros mode repetitions
use demo_seal::{base::*, leaf::*};
use std::time::Instant;
fn main() {
    let a: Vec<usize> = std::env::args().skip(1).map(|s| s.parse().unwrap()).collect();
    let sh = Sh::new(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7] as f64, a[8] as u32, a[9] as u8);
    let up = 16 * (16 * sh.k + sh.k - sh.k0 + 2 * sh.d) + 2 * sh.nv * sh.d + 32 + DG;
    println!(
        "m {} calls {}+{}prg+{}W P {} k {} D {} t {} L {:.0} ns {} h {} rows {} nv {} col {} Ng {} MB {} sealcalls {} up1 {} up2 {} KB total {}",
        sh.m,
        sh.m * a[1],
        sh.m * a[2],
        sh.m * a[4] / 12,
        sh.p,
        sh.k,
        sh.d,
        sh.t,
        need_t(a[6], sh.k0, sh.p, a[7] as f64).1,
        sh.ns,
        sh.h,
        sh.rows,
        sh.nv,
        sh.cl,
        sh.ng,
        sh.t * sh.ns * sh.cl / 1000000,
        sh.calls(),
        up / 1000,
        sh.t * (sh.cl + SB * sh.h) / 1000,
        (up + sh.t * (sh.cl + SB * sh.h)) / 1000
    );
    println!(
        "pat {} len {} runs {}",
        sh.pat.len(),
        sh.pat.iter().map(|p| p.2).sum::<usize>(),
        sh.run.iter().map(|r| r.len()).sum::<usize>()
    );
    let mut best = [9e9; 11];
    let mut gs = (0., 0u64);
    for it in 0..a[10] {
        let mut rg = Rng::new(&[it as u8]);
        let mut t = Instant::now();
        let mut lap = || {
            let e = t.elapsed().as_secs_f64() * 1e3;
            t = Instant::now();
            e
        };
        let (mut w, x) = sh.wit(&mut rg, None);
        let t0 = lap();
        if it == 0 {
            println!("check {:?}", sh.check(&mut w, &x))
        }
        lap();
        let (mut r, sr) = coins(&sh, &mut w, &x, b"ctx", &[it as u8]);
        let c = sh.rowsm(&w, &mut r);
        let t1 = lap();
        let mut tm = [0.; 3];
        let mut wl = commit(&sh, c, sr, &mut tm);
        lap();
        let id = sh.id(&x, b"ctx");
        let nu = grind(sh.b, &wl.rt, &id, 0);
        gs.0 += lap();
        gs.1 += nu + 8;
        let d1 = d1of(&wl.rt, nu);
        let ch = Ch::derive(sh.b, &id, &d1).unwrap();
        let f = record(&sh, &ch, &x);
        lap();
        for i in 0..200u8 {
            let id = sh.id(&x, &[i]);
            let c = Ch::derive(0, &id, &d1).unwrap();
            let f = record(&sh, &c, &x);
            let mut r = [0u8; 208];
            r[..16].copy_from_slice(&(f[5] ^ f[6] ^ f[7] ^ f[8]).to_le_bytes());
            let mut o = [0u8; 32];
            ts(&r, D_REC, &mut o);
            ts(&[o[0]; 128], D_RT, &mut o);
            std::hint::black_box(o);
        }
        let tv = lap() / 200.;
        let m = respond(&sh, &wl.c, &Tab::new(&sh, &f));
        let t2 = lap();
        let pos: Vec<usize> = (0..sh.t).map(|_| rg.f() as usize % sh.ns).collect();
        let o = wl.open(&sh, &pos).unwrap();
        let t3 = lap();
        let z: Vec<F> = (0..sh.t + 16).map(|_| rg.f()).collect();
        let se = Ses::new(&sh, &pos, &z[16..], &z[..16], false);
        let t4 = lap();
        let u = Up { d1, rt: wl.rt, nu, m };
        let ok = verify(&sh, &x, b"ctx", &u, &se, &o);
        let t5 = lap();
        if !ok {
            println!(
                "FAIL root {} {:?}",
                rootof(&sh, &pos, &o) == u.rt,
                checks(&sh, &f, &u.m, &se, &o.y.iter().map(|y| sh.decode(y, &sh.key)).collect::<Vec<_>>())
            )
        }
        let v = [
            t0,
            t1,
            tm[0] * 1e3,
            tm[1] * 1e3,
            tm[2] * 1e3,
            t2,
            t3,
            t0 + t1 + t2 + t3 + (tm[0] + tm[1] + tm[2]) * 1e3,
            t4,
            t5,
            tv * 1e3,
        ];
        for i in 0..11 {
            if v[i] < best[i] {
                best[i] = v[i]
            }
        }
    }
    println!(
        "ms wit {:.1} rows {:.1} conv {:.1} ntt {:.1} hash {:.1} resp {:.1} open {:.1} | wallet(no grind) {:.1} | ses {:.1} verify {:.1} | rec us {:.1} | grind ns/try {:.0}",
        best[0],
        best[1],
        best[2],
        best[3],
        best[4],
        best[5],
        best[6],
        best[7],
        best[8],
        best[9],
        best[10],
        gs.0 * 1e6 / gs.1 as f64
    )
}

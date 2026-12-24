//! The kernels against direct definitions, the circuit against BLAKE3, and the lemmas of Section F.1 on a real session.
mod common;
use common::*;
use deal::{class::*, hash::*, large::*, lead::*, small::*, wallet::*};
use prover::field::{kmul, rank_f2};

fn chi(p: usize, x: usize) -> u16 {
    (0..16).filter(|i| p >> i & 1 == 1).fold(1, |s, i| mul16(s, tables().om[x >> i]))
}
fn at(v: &Kv, i: usize) -> u16 {
    bytes(v)[i] as u16 | (bytes(v)[64 + i] as u16) << 8
}

#[test]
fn small_field_embeds() {
    let t = tables();
    for (a, b) in (0..500u32).map(|i| ((i * 40503 + 7) as u16, (i * 9973 + 1) as u16)) {
        assert_eq!(embed(mul16(a, b)), kmul(embed(a), embed(b)));
        assert_eq!(embed(t.om[a as usize]), omega(a as u64));
    }
    for u in 0..16 {
        for v in 0..16 {
            assert_eq!(trace16(mul16(t.theta[u], 1 << v)), (u == v) as u16);
        }
    }
}

#[test]
fn lane_is_blake3() {
    let (_, w) = demo_instance(64, 5);
    for (l, a) in w.iter().enumerate() {
        assert!(gates_hold(a));
        let mut c = [&a[8..16], &a[16..24]].to_vec();
        c.insert(l % 3, &a[..8]);
        let mut r = blake3::Hasher::new_keyed(bytes(c[0]).try_into().unwrap())
            .update(bytes(c[1]))
            .update(bytes(c[2]))
            .finalize_xof();
        let mut o = [0u8; 32];
        let mut low = *a;
        set_port(&mut low, COUNTER, l as u64);
        fill(&mut low);
        r.set_position(64 * l as u64);
        r.fill(&mut o);
        assert_eq!(bytes(&low[2 * OUT..2 * OUT + 8]), o);
        let d = |i: usize| -> Dg { std::array::from_fn(|j| word(bytes(c[i]), j)) };
        assert_eq!(bytes(&a[2 * OUT..2 * OUT + 8]), bytes(&prover::hash::h3(port(a, COUNTER), &d(0), &d(1), &d(2))));
        let (x, y) = (port(a, X), port(a, Y));
        assert_eq!((port(a, SUM), port(a, OVERFLOW) == 1), x.overflowing_add(y));
        assert_eq!(port(a, AND), x & y);
    }
}

/// Lemma 1: each derived wire is fixed by the gates, on bits and in the forms that the verifier uses.
#[test]
fn every_derived_bit_is_checked() {
    let a = demo_instance(64, 1).1[7];
    for j in (2 * OUT..2 * X).chain(2 * SUM..2 * OVERFLOW + 1).chain(2 * PORTS..400) {
        for i in 0..32 {
            let mut b = a;
            b[j] ^= 1 << i;
            assert!(!gates_hold(&b));
            if i == j % 32 {
                let f = forms_at(
                    &(0..WIRES)
                        .map(|v| F::k(b.get(v / 32).map_or(0, |w| w >> (v % 32) & 1) as u64))
                        .collect::<Vec<_>>(),
                );
                assert!((0..768 * 16).any(|g| f[0][g] * f[1][g] != f[2][g]));
            }
        }
    }
}

#[test]
fn encoding_is_reed_solomon() {
    let mut msg = vec![[Z; 2]; 1 << 15];
    blake3::Hasher::new().finalize_xof().fill(bytes_mut(&mut msg[..N0 / 16]));
    let fill = |_: usize, p: usize, m: &mut [Kv; 16]| m.copy_from_slice(&msg[p..p + 16]);
    let xs = [0, 1, 300, 301, 32768 + 77, N_0 - 1];
    for (x, col) in
        xs.iter().zip(Rows { class: 1, tree: 0, groups: 1, half: false, used: 108, fill: &fill }.columns(&xs))
    {
        for row in [0, 63] {
            assert_eq!(
                col[row] as u16 | (col[64 + row] as u16) << 8,
                (0..N0 / 16).fold(0, |s, p| s ^ mul16(at(&msg[p], row), chi(p, *x)))
            );
        }
    }
}

#[test]
fn helper_is_the_quotient() {
    for m in [64, 128, 256, 512, 1024] {
        let b = Batch::new(Class::demo(1, m, 32, 1, false));
        let (t, n) = (b.dealt(3).table, m + 32);
        let mut h = vec![0; 1560 * n];
        add_helper(&b.c, &t, &mut h);
        let (tau, r) = (rand_fs(1, 10), rand_f(2));
        let (mut e, mut e2) = (vec![0; 24 * n], vec![0; 24 * n]);
        compress(&compressor(&tau), n, [&h, &h], [&mut e, &mut e2]);
        assert_eq!(e, e2);
        let lam = plane_weights(m, r);
        let z: Vec<F> =
            (0..WIRES).map(|v| (0..m + 192).filter(|&p| bit(&t, p, v)).fold(F::ZERO, |s, p| s + lam[p])).collect();
        let er = columns(&e, n).iter().zip(helper_weights(m, r)).fold(F::ZERO, |s, (a, b)| s + *a * b);
        let s = s_all(r, 11);
        let zr = s[b.c.lg()];
        let f = forms_at(&z);
        let direct = psi(&tau).iter().enumerate().fold(F::ZERO, |s, (g, p)| s + *p * (f[0][g] * f[1][g] + f[2][g]));
        assert_eq!(phi(&tau, &blocks(&z)), direct);
        assert_eq!(zr * er, direct + dot(&blocks(&z[REAL..]), &blocks(&pad_weights(zr, zr * s[4]))));
    }
}

#[test]
fn backward_pass_matches_forms() {
    let (z, w) = (rand_fs(1, WIRES), [2, 3, 4].map(|s| rand_fs(s, 1 << 14)));
    let (f, (m0, m)) = (forms_at(&z), combine_forms([&w[0], &w[1], &w[2]]));
    assert_eq!(
        m0 + dot(&blocks(&m), &blocks(&z)),
        (0..3).fold(F::ZERO, |s, i| s + dot(&blocks(&w[i]), &blocks(&f[i])))
    );
}

/// Lemma 11a, and why H4 refuses points in a subfield.
#[test]
fn masks_span_f_only_at_full_degree() {
    let r = rand_f(1);
    let rank = |r: F| rank_f2(&plane_weights(128, r)[128..]);
    let (r96, r64) = (r + r.frob(96), r + r.frob(64) + r.frob(128));
    assert!(full_degree(r) && !full_degree(r96) && !full_degree(r64));
    assert_eq!([rank(r), rank(r96), rank(r64)], [192, 96, 64]);
}

/// Equations (R1) and (R2) hold at all twelve conjugates, and E has degree below m + 28.
#[test]
fn answers_satisfy_the_simulators_equations() {
    let mut b = Batch::new(Class::demo(1, 64, 32, 2, false));
    let (c, deals) = (b.c.clone(), b.deals());
    let (m, n) = (64, 96);
    let (ch, g, r) = (rand_fs(1, 11), rand_fs(2, 32), rand_f(3));
    let h1 = [b.h1(0, &deals), b.h1(1, &deals)];
    let s = &mut b.sessions;
    let sigma = read_f(&ask(s, |i| h1[i].clone(), &deals).unwrap()[0][32..]);
    let e = ask(s, |_| msg(2, &ch), &[]).unwrap();
    let t = read_fs(&ask(s, |_| msg(3, &g), &[]).unwrap()[0]);
    let z = ask(s, |_| msg(4, &[r]), &[]).unwrap();
    let (theta, y0, yw) = c.compress_glue(ch[10]);
    assert_eq!(t[m - 1], (1..32).fold(sigma, |a, s| a + g[s] * right_side(y0, &yw, &deals[s - 1].x)));
    for i in 0..12 {
        let rt = r.frob(16 * i);
        let pt = Point::new(&c, &theta, &plane_weights(m, rt), rt);
        let zt = |s: usize| blocks(&fold_of(&c, &z, s).iter().map(|x| x.frob(16 * i)).collect::<Vec<_>>());
        for s in [1, 31] {
            let er = columns(&e[s - 1], n).iter().zip(helper_weights(m, rt)).fold(F::ZERO, |s, (a, b)| s + *a * b);
            assert_eq!(pt.z * er, phi(&ch[..10], &zt(s)) + dot(&zt(s)[REAL / 8..], &blocks(&pt.pads[0])));
        }
        assert_eq!(
            eval(&t, rt),
            (1..32)
                .fold(dot(&zt(0)[REAL / 8..], &blocks(&pt.pads[1])), |a, s| a + g[s] * dot(&zt(s), &blocks(&pt.ports)))
        );
    }
    let ev = columns(&e[0], n);
    let mut all: Vec<F> = (0..256)
        .map(|x| {
            if (m..m + n).contains(&x) {
                ev[x - m]
            } else {
                ev.iter().zip(helper_weights(m, F::k(omega(x as u64)))).fold(F::ZERO, |s, (a, b)| s + *a * b)
            }
        })
        .collect();
    ifft_f(&mut all, 0);
    assert!(!all[m + 27].is_zero() && all[m + 28..].iter().all(|x| x.is_zero()));
}

use ml_circuit::{expand, hash, *};
use mldsa::native::{self, Key, Sg, P, Q, S87};
use mldsa::stock;
use prover::circuit::{Cx, Mode};
use prover::hash::{prg, Dg};
use prover::prove::{prove, prove_dbg, Dbg};
use prover::region::Region;
use prover::verify::verify;
use std::sync::OnceLock;

fn ml(form: Form) -> &'static Ml {
    static M: [OnceLock<Ml>; 2] = [OnceLock::new(), OnceLock::new()];
    M[form as usize].get_or_init(|| Ml::new(form, &shape(form)))
}

/// Both crates' verdict.
fn valid(pk: &[u8], y: &Dg, sig: &[u8]) -> bool {
    use ml_dsa::{MlDsa87, Signature, VerifyingKey};
    let m = hash::bytes(y);
    let second = Signature::<MlDsa87>::decode(sig.try_into().unwrap())
        .is_some_and(|s| VerifyingKey::<MlDsa87>::decode(pk.try_into().unwrap()).verify_with_context(&m, CTX, &s));
    assert_eq!(stock::verify(&S87, pk, CTX, &m, sig), second);
    second
}

fn signed(i: u8) -> (Vec<u8>, Dg, Vec<u8>) {
    let (pk, sk) = stock::keygen(&S87, &[i; 32]);
    let y = [i as u64, 5, 6, 7];
    let sig = stock::sign(&S87, &sk, &[i; 32], CTX, &hash::bytes(&y));
    (pk, y, sig)
}

/// A signature with no hint, made without a secret. It passes whenever the column t' reads as zero.
fn unkeyed(key: &Key, y: &Dg, z: Vec<P>) -> Sg {
    let w = native::wapprox(key, &z, &vec![0; 256]).concat();
    let w1: P = w.iter().map(|r| native::use_hint(false, *r)).collect();
    let mu = native::mu(&key.tr, CTX, &hash::bytes(y));
    Sg { ct: native::h(&[mu, native::pack(&w1, 4)].concat(), 64), z, h: vec![vec![false; 256]; 8] }
}

fn short(seed: u64) -> Vec<P> {
    prg(&[seed; 4], 2, 7 * 256).chunks(256).map(|c| c.iter().map(|x| (x % 1001) as i64 - 500).collect()).collect()
}

#[test]
fn hash_is_blake3() {
    for n in [4, 8, 120, 128, 248, 249, 5896] {
        let (mut c, data) = (Cx::native(), prg(&[n as u64; 4], 0, n));
        let wires: Vec<_> = data.iter().map(|x| c.ck(*x)).collect();
        assert_eq!(hash::h_in(&mut c, 7, &wires).map(|x| x.v()), hash::h(7, &data));
    }
}

/// Exp as Appendix E.1 of notes/systems/standard-parts-design.md states it.
#[test]
fn exp_is_as_stated() {
    let n = [0x700000, 0x000fff, 0x7fff00, 0x700000, 0x000fff, 0x7fff00, 0x700000, 0x700fff];
    let (m, pk) = (ml(Form::Y), signed(1).0);
    assert_eq!(masks(&m.q), n);
    let key = native::key(&S87, &pk);
    let mut words = hash::words(&key.tr);
    for (i, j, u, b) in (0..8 * 8 * 4 * 23).map(|t| (t / 736, t / 92 % 8, t / 23 % 4, t % 23)) {
        words.push((0..64).map(|l| ((((key.a[i][j][4 * l + u] + n[j]) % Q ^ n[j]) >> b & 1) as u64) << l).sum());
    }
    assert_eq!(m.q.key_words(&key), words);
}

/// KC and KXC give a witness, and KF and KX give the signature back. Invalid signatures have no witness by this route.
#[test]
fn agrees_with_two_libraries() {
    for form in [Form::Y, Form::X] {
        let m = ml(form);
        for i in 0..40 {
            let (pk, y, sig) = signed(i);
            let mut w = m.honest(&pk, &y, &sig).unwrap();
            assert!(valid(&pk, &y, &sig) && m.holds(&mut w));
            assert_eq!(m.signature(&w).unwrap(), sig);
            let mut bad = vec![(pk.clone(), [9; 4], sig.clone())];
            for at in [i as usize, 64 + 100 * i as usize, 4544 + i as usize] {
                let mut s = sig.clone();
                s[at] ^= 1;
                bad.push((pk.clone(), y, s));
            }
            for at in [i as usize % 32, 32 + 60 * i as usize] {
                let mut p = pk.clone();
                p[at] ^= 1;
                bad.push((p, y, sig.clone()));
            }
            for (pk, y, sig) in bad {
                assert!(!valid(&pk, &y, &sig));
                assert!(!m.honest(&pk, &y, &sig).is_some_and(|mut w| m.holds(&mut w)));
            }
        }
    }
}

/// Under t1 = 0 anyone can sign, so each bound can be met exactly or missed by one.
#[test]
fn bounds() {
    let mut pk = vec![0; 2592];
    pk[0] = 1;
    let (key, y) = (native::key(&S87, &pk), [3; 4]);
    for form in [Form::Y, Form::X] {
        let m = ml(form);
        let both = |sg: &Sg, want: bool| {
            assert_eq!(native::sig_encode(&S87, sg).is_some_and(|s| valid(&pk, &y, &s)), want);
            assert_eq!(m.inputs(&pk, &key.tr, &m.exp(&pk), &y, sg).is_some_and(|mut w| m.holds(&mut w)), want);
        };
        for (e, want) in [(S87.zmax(), true), (-S87.zmax(), true), (S87.zmax() + 1, false), (-S87.zmax() - 1, false)] {
            let mut z = short(1);
            z[3][17] = e;
            both(&unkeyed(&key, &y, z), want);
        }
        for (n, want) in [(75, true), (76, false)] {
            let mut sg = unkeyed(&key, &y, short(2));
            sg.h = (0..8).map(|i| (0..256).map(|j| (256 * i + j) * 37 % 2048 < n).collect()).collect();
            let w = native::wapprox(&key, &sg.z, &vec![0; 256]).concat();
            let w1: P = w.iter().zip(sg.h.concat()).map(|(r, h)| native::use_hint(h, *r)).collect();
            sg.ct = native::h(&[native::mu(&key.tr, CTX, &hash::bytes(&y)), native::pack(&w1, 4)].concat(), 64);
            both(&sg, want);
        }
    }
}

/// One flipped bit in a committed word breaks a constraint. Both forms are sampled, form X more sparsely.
#[test]
fn no_free_words() {
    for (form, step) in [(Form::Y, 23), (Form::X, 211)] {
        let (m, (pk, y, sig)) = (ml(form), signed(7));
        let mut w = m.honest(&pk, &y, &sig).unwrap();
        assert!(m.holds(&mut w));
        let mut frozen = (*m.region).clone();
        frozen.steps.clear();
        for i in (1..w.len()).step_by(step) {
            let mut u = w.clone();
            u[i] ^= 1 << (i * 11 % 64);
            assert!(!frozen.check(&mut u), "word {i}");
        }
    }
}

/// Lemma J on streams with 0 to 40 rejections, placed at random, first or last.
#[test]
fn rejection_sampling() {
    let mut r = Region::new();
    let stream: Vec<u32> = (0..105).map(|_| r.word(false)).collect();
    let a = expand::rej_ntt_poly(&mut r, &stream);
    for seed in 0..4100u64 {
        let (n, g) = (seed as usize % 41, prg(&[seed; 4], 0, 560));
        let mut order: Vec<usize> = (0..280).collect();
        match seed / 41 % 4 {
            0 => (),
            1 => order.reverse(),
            _ => order.sort_by_key(|i| g[280 + i]),
        }
        let mut c: P = (0..280)
            .map(|i| if g[i] % 16 == 0 { Q - 1 - (g[i] >> 8 & 1) as i64 } else { (g[i] >> 8) as i64 % Q })
            .collect();
        for i in &order[..n] {
            c[*i] = if g[*i] & 1 == 0 { Q } else { Q + (g[*i] >> 8) as i64 % 8191 };
        }
        let top: P = (0..280).map(|i| c[i] | (g[i] >> 60 & 1) as i64 * (1 << 23)).collect();
        let mut w = [vec![!0], hash::words(&native::pack(&top, 24))].concat();
        w.resize(r.io.len(), 0);
        assert_eq!(r.run(&mut w).1, n <= 24);
        for (p, v) in c.iter().filter(|v| **v < Q).take(256 * (n <= 24) as usize).enumerate() {
            assert_eq!((0..23).map(|b| ((w[a[b][p % 4] as usize] >> (p / 4) & 1) as i64) << b).sum::<i64>(), *v);
        }
    }
}

/// Lemma D: an entry passes, for some k, only if it reads as a, and the entry of Exp passes.
#[test]
fn comparison() {
    for mask in masks(&ml(Form::Y).q) {
        let mut r = Region::new();
        let words: Vec<u32> = (0..47).map(|_| r.word(false)).collect();
        expand::compare(&mut r, &words[..23], words[23], mask, words[46]);
        let passes = |a: i64, s: i64, k: bool| {
            let all = |v: i64| (0..23).map(move |b| 0u64.wrapping_sub((v >> b & 1) as u64));
            let mut w: Vec<u64> =
                [!0].into_iter().chain(all(a)).chain(all(s ^ mask)).chain([0u64.wrapping_sub(k as u64)]).collect();
            r.run(&mut w).1
        };
        let edge = Q - mask % Q;
        let random = prg(&[mask as u64; 4], 0, 200).into_iter().map(|x| (x % Q as u64) as i64);
        for a in [0, 1, edge - 1, edge, edge + 1, edge + 8190, edge + 8191, Q - 1]
            .into_iter()
            .filter(|a| *a < Q)
            .chain(random)
        {
            let s = (a + mask) % Q;
            assert!(passes(a, s, a + mask % Q >= Q));
            for t in [s, s + Q, s + 1, s - 1, s + 8191, s ^ 1 << 22, s + Q - (1 << 23)] {
                if (0..1 << 23).contains(&t) && (passes(a, t, false) || passes(a, t, true)) {
                    assert_eq!((t - mask - a).rem_euclid(Q), 0);
                }
            }
        }
    }
}

/// Form Y accepts E = 0, under which anyone signs. Form X refuses it.
#[test]
fn open_seat() {
    let (pk, y, e) = (signed(2).0, [4; 4], vec![vec![0; 256]; 64]);
    let tr = native::h(&pk, 64);
    for form in [Form::Y, Form::X] {
        let m = ml(form);
        let sg = unkeyed(&m.reading(&tr, &e), &y, vec![vec![0; 256]; 7]);
        assert_eq!(m.holds(&mut m.inputs(&pk, &tr, &e, &y, &sg).unwrap()), form == Form::Y);
    }
}

/// If a device hashes a last column that reads as zero, whoever knows the public key signs for its digest.
#[test]
fn damaged_column() {
    let (m, (pk, _, _)) = (ml(Form::Y), signed(3));
    let (tr, mut e) = (native::h(&pk, 64), m.exp(&pk));
    for i in 0..8 {
        e[8 * i + 7] = vec![0; 256];
    }
    let y = [8; 4];
    let sg = unkeyed(&m.reading(&tr, &e), &y, short(5));
    assert!(!valid(&pk, &y, &native::sig_encode(&S87, &sg).unwrap()));
    assert!(m.holds(&mut m.inputs(&pk, &tr, &e, &y, &sg).unwrap()));
}

/// A second encoding of the same matrix passes, and in form Y has another key digest.
#[test]
fn alias() {
    let (pk, y, sig) = signed(4);
    for form in [Form::Y, Form::X] {
        let m = ml(form);
        let (n, mut e, mut count) = (masks(&m.q), m.exp(&pk), 0);
        let plain = m.kd(&m.honest(&pk, &y, &sig).unwrap());
        for (t, poly) in e.iter_mut().enumerate() {
            let n = n[t % 8];
            // In form X the first seven columns take a second encoding only when the sum a + N' passes q.
            let fits = |s: i64| s < 8191 && (form == Form::Y || t % 8 == 7 || s < n % Q);
            for x in poly.iter_mut().filter(|x| fits(**x ^ n)) {
                *x = ((*x ^ n) + Q) ^ n;
                count += 1;
            }
        }
        let mut w = m.inputs(&pk, &native::h(&pk, 64), &e, &y, &native::sig_decode(&S87, &sig).unwrap()).unwrap();
        assert!(count > 0 && m.holds(&mut w));
        assert_eq!(m.kd(&w) == plain, form == Form::X);
    }
}

/// A proof verifies, its output is H_1033(lw, y), and proofs forced from false witnesses are refused.
#[test]
fn proofs() {
    for form in [Form::Y, Form::X] {
        let (m, sh, (pk, y, sig)) = (ml(form), shape(form), signed(5));
        let w = m.honest(&pk, &y, &sig).unwrap();
        let run = |mode, w: &[u64]| {
            let mut c = Cx::new(mode, &sh);
            let u = m.build(&mut c, w, &[6; 4], &[1; 4]);
            (u, c.finish())
        };
        let ci = run(Mode::Setup, &w).1.1.unwrap();
        let (u, (wit, _)) = run(Mode::Witness, &w);
        let lw = hash::h(hash::KZ, &[[6; 4], m.kd(&w)].concat());
        assert_eq!(u, hash::h(hash::OUT, &[lw, y].concat()));
        let x = wit.x;
        assert!(verify(&ci, &x, &prove(&ci, &ci.vk, wit, &[1; 4], false).unwrap()).0);
        let q = &m.q;
        for at in [q.msg, q.tr, q.usew(), q.rej, q.z[2][1].w, q.v[5][3].w + 2, q.key[9][0].w, q.key[63][3].w + 22]
            .into_iter()
            .chain(m.key_inputs())
        {
            let mut bad = w.clone();
            bad[at as usize] ^= 1 << 9;
            let wit = run(Mode::Witness, &bad).1.0;
            let x = wit.x;
            let p = prove_dbg(&ci, &ci.vk, wit, &[2; 4], false, &mut Dbg { force: true, ..Default::default() });
            assert!(!p.is_some_and(|p| verify(&ci, &x, &p).0), "word {at}");
        }
    }
}

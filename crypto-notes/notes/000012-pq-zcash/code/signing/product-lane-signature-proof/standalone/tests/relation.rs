//! Section F: the relation against FIPS 204.
mod common;
use common::*;
use fips204::traits::{SerDes, Verifier};
use mldsa::native;
use standalone::{oracle::*, setup::Setup, wallet::Device};

fn accepts(st: &Setup, pk: &[u8], m: &[u8], sig: &[u8]) -> bool {
    macro_rules! verify { ($set:ident) => { fips204::$set::PublicKey::try_from_bytes(pk.try_into().unwrap()).unwrap().verify(m, &sig.try_into().unwrap(), &st.instance.ctx) } }
    if st.shape.set.k == 6 { verify!(ml_dsa_65) } else { verify!(ml_dsa_87) }
}
/// The key, message and signature of the proof of Theorem 6.
fn decode(st: &Setup, mu: &[u64; 8], b: &[u64]) -> (Vec<u8>, Vec<u8>, Vec<u8>) {
    let (i, q) = (&st.instance, native::Q);
    let (at, ring, centre) = (&i.layout, &i.relation.ring, |v: Vec<u32>| v.iter().map(|&x| (x as i64 + q / 2) % q - q / 2).collect::<Vec<_>>());
    let pk = [&i.rho[..], &bytes(&b[at.t1..at.w1])].concat();
    let z: Vec<_> = ring.z.iter().map(|p| centre(p.values(b))).collect();
    let r = native::wapprox(&native::key(&i.set, &pk), &z, &centre(ring.c.values(b)));
    let h = r.iter().zip(&ring.own).map(|(r, own)| r.iter().zip(own[0].values(b)).map(|(&r, w)| native::use_hint(false, r) != w as i64 / (2 * native::G)).collect()).collect();
    let input = &i.relation.segments[i.relation.segments.len() - 6].input;
    let ct = bytes(&(0..i.set.ct / 8).map(|k| input[k].value(b, mu)).collect::<Vec<_>>());
    (pk, bytes(&b[at.message..at.states]), native::sig_encode(&i.set, &native::Sg { ct, z, h }).unwrap())
}

#[test]
fn witnesses_and_signatures_correspond() {
    for n in 0..2 {
        let st = setup(n);
        let (i, device) = (&st.instance, Device::new(&st, &[1; 32]));
        for k in 0..20u8 {
            let sig = device.sign(&i.ctx, &[k; 32], &[k; 32]);
            assert!(accepts(&st, &device.pk, &[k; 32], &sig));
            let (mu, mut b) = i.witness(&device.pk, &[k; 32], &sig).unwrap();
            assert_eq!(i.relation.clauses(&b, &mu), [true; 3]);
            assert_eq!(decode(&st, &mu, &b), (device.pk.clone(), vec![k; 32], sig.clone()));
            // A coefficient of z has a second encoding if it lies in both ranges of Lemma 10.
            let (z, top) = (&i.relation.ring.z[0], i.relation.ring.z[0].weights[19] as i64);
            if let Some(v) = z.values(&b).iter().position(|&x| (top..1 << 19).contains(&((x as i64 + i.set.zmax()) % native::Q))) {
                let x = (z.values(&b)[v] as i64 + i.set.zmax()) % native::Q;
                z.set(&mut b, v, (x - top) as u64 | 1 << 19);
                assert_eq!(i.relation.clauses(&b, &mu), [true; 3]);
                assert_eq!(decode(&st, &mu, &b).2, sig);
            }
            // Signatures that FIPS 204 rejects have no witness.
            for at in [0, i.set.ct, i.set.ct + 1000, sig.len() - i.set.om - i.set.k, sig.len() - 1] {
                let mut bad = sig.clone(); bad[at] ^= 1;
                assert!(!accepts(&st, &device.pk, &[k; 32], &bad) && i.witness(&device.pk, &[k; 32], &bad).is_none());
            }
            assert!(i.witness(&device.pk, &[k + 1; 32], &sig).is_none());
        }
    }
}
/// Lemma 12, on streams with few and with many large bytes.
#[test]
fn sampler() {
    for n in 0..2 {
        let st = setup(n);
        let (i, mut c, mut seen) = (&st.instance, coins(n as u64), [0; 2]);
        let rows = |b: &[u64]| { let [x, y, z] = [0, 1, 2].map(|k| i.relation.rows[k].values(b)); (0..x.len()).all(|k| x[k] * y[k] == z[k]) };
        for k in 0..300 {
            let mut b = vec![0; i.relation.words];
            let mut stream = bytes(&c.words(17));
            for (x, r) in stream[8..].iter_mut().zip(bytes(&c.words(16))) { if (r as usize) < k % 3 * 64 { *x = 255; } }
            b[i.layout.stream..i.layout.stream + 17].copy_from_slice(&words(&stream));
            let solved = i.sample(&mut b);
            let ball = native::ball(i.set.tau, &stream[..8 + i.set.tau + 63]);
            assert_eq!((solved, rows(&b)), (ball.is_some(), ball.is_some()));
            if let Some((c, _)) = ball { assert_eq!(i.relation.ring.c.values(&b), c.iter().map(|x| x.rem_euclid(native::Q) as u32).collect::<Vec<_>>()); }
            seen[solved as usize] += 1;
        }
        println!("{} steps: {} streams with a solution, {} with 64 or more skips", i.set.tau, seen[1], seen[0]);
        assert!(seen[0] > 20 && seen[1] > 20);
        // A last step that writes no cell or another cell, and steps that take no byte after 64 skips.
        let step = |b: &mut [u64], e: usize, j: usize, marked: u64| { let (at, c) = (&i.layout, 256 - i.set.tau + e);
            let mut cells: Vec<u64> = b[at.n(e)..at.n(e) + 8].to_vec();
            let (n, s) = (cells[j / 64] >> (j % 64) & marked, cells[4 + j / 64] >> (j % 64) & marked);
            cells[j / 64] ^= (n ^ marked) << (j % 64); cells[c / 64] ^= n << (c % 64);
            cells[4 + j / 64] ^= (s ^ b[at.stream] >> e & marked) << (j % 64); cells[4 + c / 64] ^= s << (c % 64);
            b[at.o(e)..at.o(e) + 4].fill(0); b[at.o(e) + j / 64] = marked << (j % 64);
            b[at.j(e)] = j as u64 | n << 8 | s << 9; b[at.n(e + 1)..at.n(e + 1) + 8].copy_from_slice(&cells); };
        let ((_, b), last) = (signed(&st, 1, 2, 3), i.set.tau - 1);
        let j = b[i.layout.j(last)] as usize & 255;
        for (j, marked, holds) in [(j, 1, true), (j, 0, false), (j ^ 1, 1, false)] { let mut b = b.clone(); step(&mut b, last, j, marked); assert_eq!(rows(&b), holds); }
        // A last step that writes another cell than its byte names, and one that skips a byte it should take.
        let mut other = b.clone(); step(&mut other, last, j ^ 1, 1); other[i.layout.j(last)] ^= 1;
        assert!(!rows(&other));
        let (mut other, u) = (b.clone(), b[i.layout.zz(last)].trailing_zeros() as usize);
        step(&mut other, last, bytes(&b[i.layout.stream + 1..i.layout.stream + 17])[last + u + 1] as usize, 1);
        other[i.layout.p(last)] |= 2 << u; other[i.layout.zz(last)] = 2 << u;
        assert!(!rows(&other));
        let mut b = vec![0; i.relation.words];
        b[i.layout.stream + 2..i.layout.stream + 17].fill(!0);
        assert!(!i.sample(&mut b));
        for e in 8..i.set.tau { step(&mut b, e, 0, 1); }
        assert!(!rows(&b));
        // The solution is unique: no bit that the constraints read can change alone.
        let (_, mut b) = signed(&st, 1, 2, 3);
        let unread = |x: usize| if x / 64 >= i.layout.carries { (x - 64 * i.layout.carries) % 128 >= i.set.tau + 63 } else { (x / 64 - i.layout.steps) % 15 == 0 && x % 64 >= 10 };
        for x in (64 * i.layout.steps..64 * i.relation.words).step_by(7) { b[x / 64] ^= 1 << (x % 64); assert_eq!(rows(&b), unread(x)); b[x / 64] ^= 1 << (x % 64); }
    }
}
/// One bit changed in any word of the witness breaks a clause.
#[test]
fn every_word_is_constrained() {
    let st = setup(0);
    let (rel, (mu, mut b)) = (&st.instance.relation, signed(&st, 1, 2, 3));
    for w in (0..rel.words).filter(|w| !(rel.pads.at / 64..rel.linear_words).contains(w)).step_by(3) {
        let bit = 1 << (w % 6);
        b[w] ^= bit; assert_ne!(rel.clauses(&b, &mu), [true; 3], "word {w}"); b[w] ^= bit;
    }
}

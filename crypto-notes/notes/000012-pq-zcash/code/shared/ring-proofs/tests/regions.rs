//! The two regions against the relations: honest witnesses, the ends of all ranges, and planted faults.
use prover::{hash::*, region::Region};
use ring_proofs::{bits::*, exponent::*, regions::*};
use shifted_keys::ring::{self, Poly, G2, ZP};
use shifted_keys::{signer::*, wire::*, words::Chain};
use std::array::from_fn;

fn params(s: Scheme) -> Params {
    Params::new(s, Chain { net: 1, id: [0x11; 32] })
}
fn small<const N: usize>(seed: u64, bound: i32) -> [Poly; N] {
    let r = prg(&[seed; 4], 0, 256 * N);
    from_fn(|k| from_fn(|i| (r[256 * k + i] % (2 * bound as u64)) as i32 - bound))
}
/// A link with the given r and h = 4.
fn link_for(p: &Params, r: V7) -> Link {
    let h = [[4; 256]; 8];
    let v = p.f(&r, &ring::map(&h, |h| h << 11));
    Link { salt: [0; 64], h, t1: ring::map(&v, |v| ring::p2r(v).0), r, e: ring::map(&v, |v| ring::p2r(v).1) }
}
#[test]
fn weights_reach_their_ranges_exactly() {
    for b in [2 * 507783, 2 * 523657, 2 * U as i64 - 1] {
        let wt = range_weights(b);
        assert!(wt.iter().sum::<i64>() == b && wt[wt.len() - 1] <= 1 << (wt.len() - 1));
        assert!((0..=b).all(|v| (0..wt.len()).map(|i| wt[i] * (range_bits(&wt, v) >> i & 1) as i64).sum::<i64>() == v));
    }
}
#[test]
fn link() {
    let p = params(Scheme::Twice);
    let g = LinkRegion::new(&p);
    let holds = |k: &Link| g.g.r.holds(&g.witness(k));
    // r at its ends, and one step outside: the ring equation holds, so only the range refuses it
    for (x, inside) in [(4095, true), (-4096, true), (4096, false), (-4097, false)] {
        let mut r = small(1, 4096);
        r[6][255] = x;
        let k = link_for(&p, r);
        assert!(k.equation(&p) && holds(&k) == inside, "r = {x}");
    }
    // e likewise: a step of h moves it by 2^11
    for (x, inside) in [(5119, true), (-5120, true), (5120, false), (-5121, false)] {
        let find = |seed| {
            let mut k = link_for(&p, small(seed, 4096));
            let i = (0..2048).find(|i| (k.e[i / 256][i % 256] - x) % 2048 == 0)?;
            k.h[i / 256][i % 256] += (x - k.e[i / 256][i % 256]) / 2048;
            k.e[i / 256][i % 256] = x;
            Some(k)
        };
        let k = (2..).find_map(find).unwrap();
        assert!(k.equation(&p) && holds(&k) == inside, "e = {x}");
    }
    // h and t1 at their ends
    let k = Link { salt: [0; 64], h: [[4095; 256]; 8], t1: [[1023; 256]; 8], r: [ZP; 7], e: [[2048 * 3; 256]; 8] };
    assert!(k.equation(&p) && !holds(&k));
    let k = Link { h: [[4094; 256]; 8], e: [[4096; 256]; 8], ..k };
    assert!(k.equation(&p) && holds(&k));
    assert!(holds(&Link { h: [ZP; 8], e: [[1; 256]; 8], ..k.clone() }), "the equation is modulo q");
    // each term of the equation, in each polynomial
    let k = link_for(&p, small(9, 4096));
    for i in 0..8 {
        let spoil = |f: &dyn Fn(&mut Link)| {
            let mut x = k.clone();
            f(&mut x);
            assert!(x.ranges() && !holds(&x));
        };
        spoil(&|x| x.t1[i][31 * i] ^= 1 << i);
        spoil(&|x| x.h[i][31 * i] ^= 16 << i);
        spoil(&|x| x.e[i][31 * i] ^= 1);
        spoil(&|x| x.r[i % 7][31 * i] ^= 1);
    }
    every_word_is_bound(&g.g.r, &g.witness(&k), 97);
    // the words that are hashed
    let w = g.witness(&k);
    assert_eq!(g.t1.iter().map(|i| w[*i as usize]).collect::<Vec<_>>(), words_from(&k.key()));
    assert_eq!(g.h.iter().map(|i| w[*i as usize]).collect::<Vec<_>>(), words_from(&ring::planes(&k.h, 12)));
}
/// Changing one bit of a word breaks a constraint; making the derived words again restores the witness or still breaks one.
fn every_word_is_bound(r: &Region, w: &[u64], step: usize) {
    assert!(r.holds(w));
    for i in (1..w.len()).step_by(step) {
        let mut x = w.to_vec();
        x[i] ^= 1 << (i % 61);
        assert!(!r.holds(&x), "word {i}");
        r.run(&mut x);
        assert!(x == w || !r.holds(&x), "word {i}, with the derived words made again");
    }
}
/// A row under the key t1 = 0, for which any z has a witness.
fn row_for(p: &Params, z: V7, mu: &[u8; 64], mut change: impl FnMut(&mut V8, &mut V8) -> bool) -> Option<RowWitness> {
    let v = p.f(&ring::map(&z, ring::md), &[ZP; 8]);
    let (mut w1, mut u) = (ring::map(&v, |v| ring::dec(v).0), ring::map(&v, |v| ring::dec(v).1));
    change(&mut w1, &mut u).then_some(())?;
    let ct: [u8; 64] = shake256(&[&mu[..], &ring::pack(&w1, 4, |x| x)].concat(), 64).try_into().unwrap();
    Some(RowWitness { t1: [ZP; 8], z, u, w1, c: ring::ball(&ct)?, ct })
}
#[test]
fn row() {
    for scheme in [Scheme::Debt, Scheme::Twice] {
        let p = params(scheme);
        let g = RowRegion::new(&p);
        let (kd, phi, bw) = ([7; 32], [8; 32], (scheme == Scheme::Twice).then_some(&[9; 32]));
        let mu = p.mu(&kd, &phi, 1, bw);
        let holds = |s: &RowWitness| g.g.r.holds(&g.witness(s, &kd, &phi, bw, 1));
        for (x, inside) in [(p.z, true), (-p.z, true), (p.z + 1, false), (-p.z - 1, false)] {
            let mut z = small(1, p.z);
            z[3][7] = x;
            assert_eq!(holds(&row_for(&p, z, &mu, |_, _| true).unwrap()), inside, "z = {x}");
        }
        // a step of w1 moves u by 2 gamma_2
        for (x, inside) in [(U, true), (1 - U, true), (U + 1, false), (-U, false)] {
            let step = |w1: &mut V8, u: &mut V8| {
                let at = (0..2048)
                    .map(|i| (i / 256, i % 256))
                    .find(|&(k, i)| (x - u[k][i]).abs() == 2 * G2 && (1..15).contains(&w1[k][i]));
                at.map(|(k, i)| (w1[k][i], u[k][i]) = (w1[k][i] - x.signum(), x)).is_some()
            };
            assert_eq!(holds(&(2..).find_map(|seed| row_for(&p, small(seed, p.z), &mu, step)).unwrap()), inside, "u = {x}");
        }
        // a real signature, and each input of its digest
        let signer = Signer::new([3; 32], [4; 32]);
        let (s, kd, phi, bw, n) = if scheme == Scheme::Twice {
            let draw = Draw { theta: [1; 64], zeta: [2; 64], seats: [2, 0, 255, 255] };
            let rows = twice_rows(&p, &draw, &[Some(signer), None], &[5; 32], &phi).ok().unwrap().0;
            let (kd, s) = verify_rows(&p, &rows, 2, &phi).unwrap().remove(1);
            (s, kd, phi, Some(<[u8; 32]>::try_from(&rows[..32]).unwrap()), 1)
        } else {
            let q = Request::Debt { build: [4; 32], theta: [1; 64], a: 0, kd: [0; 32], m: [5; 32], iota: [6; 32] };
            let (f, kd, s) = verify_debt_row(&p, &Sample::new(&p, signer, q).ok().unwrap().row(), &[6; 32]).unwrap();
            (s, kd, f, None, 0)
        };
        let holds = |s: &RowWitness, kd, phi, bw: Option<[u8; 32]>, n| g.g.r.holds(&g.witness(s, kd, phi, bw.as_ref(), n));
        assert!(holds(&s, &kd, &phi, bw, n));
        for (kd, phi, bw, n) in [(&[0; 32], &phi, bw, n), (&kd, &[0; 32], bw, n), (&kd, &phi, bw, 2)]
            .into_iter()
            .chain(bw.map(|_| (&kd, &phi, Some([0; 32]), n)))
        {
            assert!(!holds(&s, kd, phi, bw, n));
            // with the challenge that these inputs give
            let ct: [u8; 64] =
                shake256(&[&p.mu(kd, phi, n, bw.as_ref())[..], &ring::pack(&s.w1, 4, |x| x)].concat(), 64).try_into().unwrap();
            assert!(!holds(&RowWitness { c: ring::ball(&ct).unwrap(), ct, ..s.clone() }, kd, phi, bw, n));
        }
        for i in 0..8 {
            let spoil = |f: &dyn Fn(&mut RowWitness)| {
                let mut x = s.clone();
                f(&mut x);
                assert!(!holds(&x, &kd, &phi, bw, n));
            };
            spoil(&|x| x.t1[i][31 * i] ^= 1 << i);
            spoil(&|x| x.z[i % 7][31 * i] ^= 1);
            spoil(&|x| x.u[i][31 * i] ^= 1);
            spoil(&|x| x.w1[i][31 * i] ^= 1);
            spoil(&|x| x.c[31 * i] = 1 - x.c[31 * i].abs());
        }
        let w = g.witness(&s, &kd, &phi, bw.as_ref(), n);
        assert_eq!(g.t1.iter().map(|i| w[*i as usize]).collect::<Vec<_>>(), words_from(&ring::planes(&s.t1, 10)));
        every_word_is_bound(&g.g.r, &w, 211);
    }
}
/// The sampler alone, on streams with many rejected bytes: it has a solution just when 60 bytes are taken within the block.
#[test]
fn sampler() {
    let mut r = Region::new();
    let s: Vec<u32> = (0..19).map(|_| r.word(false)).collect();
    let c = ball_in(&mut r, 60, &s[..17], [s[17], s[18]]);
    let (mut ends, mut fails) = (0, 0);
    for seed in 0..400 {
        let mut b = bytes_of(&prg(&[seed; 4], 0, 17)).to_vec();
        let high = prg(&[seed; 4], 1, 128);
        (0..128).filter(|i| high[*i] % 400 < seed).for_each(|i| b[8 + i] |= 0xf8);
        let (mut v, mut it) = ([0i32; 256], b[8..].iter());
        let done = (196..256).all(|i| {
            let j = it.find(|j| **j as usize <= i).map(|j| *j as usize);
            j.map(|j| (v[i], v[j]) = (v[j], 1 - 2 * (b[(i - 196) / 8] as i32 >> ((i - 196) % 8) & 1))).is_some()
        });
        let mut w = vec![0; r.io.len()];
        w[0] = !0;
        w[1..18].copy_from_slice(&words_from(&b));
        w[18..20].copy_from_slice(&rejected(60, &b));
        r.run(&mut w);
        assert_eq!(r.factors(&w).1, done);
        if done {
            assert!((0..256)
                .all(|i| v[i] + 1 == (0..2).map(|k| (w[c[i / 64] as usize + k] >> (i % 64) & 1) << k).sum::<u64>() as i32));
            w[18 + seed as usize % 2] ^= 1 << (seed % 64);
            r.run(&mut w);
            assert!(!r.factors(&w).1, "the marks of rejected bytes are forced");
        }
        (ends, fails) = (ends + done as usize, fails + !done as usize);
    }
    assert!(ends > 50 && fails > 50);
}

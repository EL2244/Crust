//! What the hypotheses of Theorem 3 exclude (Section F.4), and the malleability of statements (Section F.5).
mod common;
use common::*;
use deal::{class::*, large::*, lead::*, server::Session, small::*, verify::*, wallet::*};

const M: usize = 128;
fn batch() -> (Batch, Vec<Deal>, [Vec<u8>; 2]) {
    let b = Batch::new(Class::demo(1, M, 32, 2, false));
    let d = b.deals();
    let h = [b.h1(0, &d), b.h1(1, &d)];
    (b, d, h)
}
fn copy(s: &[Session]) -> Vec<Session> {
    s.iter().map(|s| s.snapshot()).collect()
}
/// Solves for all planes of every real wire from folds at two points, and compares the lane bits with the witnesses.
fn two_folds_open_all(c: &Class, r: [F; 2], z: [Vec<Vec<u8>>; 2]) {
    let l = r.map(|r| plane_weights(M, r));
    let s = Solver::new(&(0..M + 192).map(|p| vec![l[0][p], l[1][p]]).collect::<Vec<_>>()).unwrap();
    for slot in 1..32 {
        let (w, f) = (demo_instance(M, slot as u64).1, [0, 1].map(|i| fold_of(c, &z[i], slot)));
        for v in 0..REAL {
            let a = s.solve(&[f[0][v], f[1][v]]).unwrap();
            assert!((0..M).all(|l| a[l] == (w[l][v / 32] >> (v % 32) & 1 == 1)));
        }
    }
}

#[test]
fn a_second_fold_reveals_every_witness_bit() {
    let (mut b, d, h) = batch();
    let s = &mut b.sessions;
    ask(s, |i| h[i].clone(), &d).unwrap();
    ask(s, |_| msg(2, &rand_fs(1, 11)), &[]).unwrap();
    ask(s, |_| msg(3, &rand_fs(2, 32)), &[]).unwrap();
    let r = [rand_f(3), rand_f(4)];
    let z = r.map(|r| ask(&mut copy(s), |_| msg(4, &[r]), &[]).unwrap());
    two_folds_open_all(&b.c, r, z);
}

#[test]
fn a_snapshot_of_a_fresh_session_opens_later_deals() {
    let mut b = Batch::new(Class::demo(1, M, 32, 2, false));
    let old = copy(&b.sessions);
    let first = vec![Deal::empty(&b.c); 31];
    b.prove(&first, &Cheat::default()).unwrap();
    let d = b.deals();
    let r = [rand_f(3), rand_f(4)]; // the wallets deal after the session has closed, to its replayed keys
    let z = r.map(|r| {
        let s = &mut copy(&old);
        ask(s, |i| b.h1(i, &d), &d).unwrap();
        ask(s, |_| msg(2, &rand_fs(1, 11)), &[]).unwrap();
        ask(s, |_| msg(3, &rand_fs(2, 32)), &[]).unwrap();
        ask(s, |_| msg(4, &[r]), &[]).unwrap()
    });
    two_folds_open_all(&b.c, r, z);
}

#[test]
fn a_second_compression_reveals_a_quotient() {
    let (mut b, d, h) = batch();
    let (n, p) = (M + 32, 77);
    ask(&mut b.sessions, |i| h[i].clone(), &d).unwrap();
    let e = [p, 768].map(|p| {
        columns(
            &ask(&mut copy(&b.sessions), |_| msg(2, &(0..11).map(|i| F::k(p >> i & 1)).collect::<Vec<_>>()), &[])
                .unwrap()[4],
            n,
        )
    });
    let mut q = vec![0; 1560 * n];
    add_helper(&b.c, &b.dealt(5).table, &mut q);
    let p = p as usize;
    for d in 0..n {
        assert_eq!(e[0][d] + e[1][d], F::k(embed(q[2 * p * n + d] as u16 | (q[(2 * p + 1) * n + d] as u16) << 8)));
    }
}

#[test]
fn two_conventions_for_the_helper_reveal_quotients() {
    let (b, _, _) = batch();
    let (n, cl, d) = (M + 32, b.c.core_len(), b.dealt(1));
    let mut q = vec![0; 1560 * n];
    add_helper(&b.c, &d.table, &mut q);
    let z = |d: usize| tables().om[(M + d) / M];
    let get = |a: &[u8], p: usize, d: usize| a[2 * p * n + d] as u16 | (a[(2 * p + 1) * n + d] as u16) << 8;
    let mut other = d.deal.delta[cl..].to_vec(); // the same deal from a wallet that writes Z(d) Q[d]
    for p in 0..768 {
        for i in 0..n {
            let e = get(&q, p, i) ^ mul16(z(i), get(&q, p, i));
            other[2 * p * n + i] ^= e as u8;
            other[(2 * p + 1) * n + i] ^= (e >> 8) as u8;
        }
    }
    xor_into(&mut other, &d.deal.delta[cl..]);
    for p in 0..768 {
        for i in M..n {
            assert_eq!(mul16(get(&other, p, i), inv16(1 ^ z(i))), get(&q, p, i));
        }
    }
}

#[test]
fn leaked_shared_keys_and_one_fold_reveal_the_witness() {
    let (mut b, d, h) = batch();
    let (r, s) = (rand_f(3), &mut b.sessions);
    ask(s, |i| h[i].clone(), &d).unwrap();
    ask(s, |_| msg(2, &rand_fs(1, 11)), &[]).unwrap();
    ask(s, |_| msg(3, &rand_fs(2, 32)), &[]).unwrap();
    let z = fold_of(&b.c, &ask(s, |_| msg(4, &[r]), &[]).unwrap(), 6);
    let (leak, w, l) = (b.dealt(6), demo_instance(M, 6).1, plane_weights(M, r));
    let (mut sum, mut t) = (vec![0; b.c.table_len()], vec![0; b.c.table_len()]);
    for (i, ss) in leak.shared.iter().enumerate() {
        share(ss, &leak.sid, &d[5].x, i).fill(&mut t);
        xor_into(&mut sum, &t);
    }
    let s = Solver::new(&l[..M].iter().map(|e| vec![*e]).collect::<Vec<_>>()).unwrap();
    for v in 0..REAL {
        let a = s.solve(&[(M..M + 192).filter(|&p| bit(&sum, p, v)).fold(z[v], |e, p| e + l[p])]).unwrap();
        assert!((0..M).all(|i| a[i] == (w[i][v / 32] >> (v % 32) & 1 == 1)));
    }
}

#[test]
fn an_invalid_witness_reveals_its_error() {
    let (mut b, mut d, _) = batch();
    let (mut x, w) = demo_instance(M, 1);
    x[8] ^= 0x55;
    d[0] = wallet(1).deal_unchecked(&b.c, &b.keys, &x, &w).unwrap().deal;
    let (h, ch) = ([b.h1(0, &d), b.h1(1, &d)], rand_fs(1, 11));
    ask(&mut b.sessions, |i| h[i].clone(), &d).unwrap();
    let y = read_f(&ask(&mut b.sessions, |_| msg(2, &ch), &[]).unwrap()[0][b.c.e_len()..]);
    let (_, y0, yw) = b.c.compress_glue(ch[10]);
    assert_eq!(y + right_side(y0, &yw, &x), yw[1].mulk(0x55));
}

/// The statement has 32 more bytes. Their first word equals a port whose upper half no gate reads, and no constraint
/// reads the rest.
#[test]
fn a_corrupt_lead_changes_a_statement() {
    let mut g = Class::demo_glue(64);
    g.push(Glue(vec![(0, OVERFLOW, F::ONE)], Side::Word(8)));
    for (byte, offset, holds) in [(80, false, true), (68, true, true), (68, false, false), (3, false, false)] {
        let mut b = Batch::new(Class::new(1, 64, 32, 2, false, 96, g.clone()));
        let mut d: Vec<Deal> = (1..32)
            .map(|s| {
                let (mut x, w) = demo_instance(64, s);
                x.extend(port(&w[0], OVERFLOW).to_le_bytes());
                x.resize(96, 0);
                wallet(s as usize).deal(&b.c, &b.keys, &x, &w).unwrap()
            })
            .collect();
        let mut xs: Vec<Vec<u8>> = d.iter().map(|d| d.x.clone()).collect();
        xs[2][byte] ^= 1;
        if offset {
            d[2].delta[64 * OVERFLOW + 32] ^= 1;
        }
        let (shown, p) = b.prove(&d, &Cheat { statements: Some(xs), ..Default::default() }).unwrap();
        assert!(shown[2] != d[2].x);
        assert_eq!(verify(&b.c, &shown, &p).unwrap()[3], holds);
    }
}

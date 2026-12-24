//! A holder's key that is false under the true kid, against one corrupt holder and the coordinator at 2 of 3. They
//! claim values that pass the test, and read one equation on the holder's error from their own lock in each attempt.
//! A whole false file holds no true secret, and its pair keys fail. A share that alone was overwritten by known
//! values gives the key, which is why load tests the stored key as a whole.
mod common;
#[path = "support/solve.rs"]
mod solve;
use common::*;
use gyre_helped::extension::{Ext, F11};
use gyre_helped::field::{Q, add, inverse, mul};
use gyre_helped::finish::Session;
use gyre_helped::hand_off::collect;
use gyre_helped::hash::short;
use gyre_helped::key::{HolderKey, N1, N2, V_E, inner, vector};
use gyre_helped::public_test::w1_of;
use gyre_helped::sign::{Signer, challenge, digits_of, draw, formatted, weight_of};
use gyre_helped::wire::Abort;
use solve::solve;

/// a over k in F.
fn divide(a: F11, k: F11) -> F11 {
    let mut m = vec![vec![0u32; 12]; 11];
    for c in 0..11 {
        let mut e = [0u32; 11];
        e[c] = 1;
        let col = k.times(Ext(e));
        for r in 0..11 {
            m[r][c] = col.0[r];
        }
    }
    for r in 0..11 {
        m[r][11] = a.0[r];
    }
    let s = solve(m, 11).unwrap();
    let mut o = [0u32; 11];
    for r in 0..11 {
        o[r] = s[r][0];
    }
    Ext(o)
}

/// Kind 0 is the true key, in kind 1 the share alone is replaced by zeros, and kind 2 is a whole false file, true only
/// toward corrupt parties. It gives the count of values of s1 that are found, and the refusal of the true hand-off.
fn play(kind: u8) -> (usize, Option<Abort>) {
    let shape = Shape { t: 2, n: 3, m: 3, h: 1, k: 1, same: false };
    let dealt = deal(shape, "true");
    let public = &dealt.public;
    let (t0, t1) = (dealt.holder(0), dealt.holder(1));
    let other = deal(shape, "false").holder(0);
    let claimed = vec![0u32; N1];
    let mut fh = other.holders().to_vec();
    fh[1] = t0.holders()[1];
    let mut fp = other.helpers().to_vec();
    fp[0] = t0.helpers()[0];
    let victim = match kind {
        0 => dealt.holder(0),
        1 => HolderKey::from_parts(
            public,
            0,
            claimed.clone(),
            t0.sigma().to_vec(),
            t0.k().to_vec(),
            t0.holders().to_vec(),
            t0.helpers().to_vec(),
        )
        .unwrap(),
        _ => HolderKey::from_parts(
            public,
            0,
            claimed.clone(),
            other.sigma().to_vec(),
            other.k().to_vec(),
            fh,
            fp.clone(),
        )
        .unwrap(),
    };
    let mut signers = vec![Signer::new(victim), Signer::new(dealt.holder(1)), Signer::new(dealt.holder(2))];
    let m = formatted(b"", b"one approved message").unwrap();
    let (ids, count) = ([0u32, 1], 262usize);
    let mut batch = prepare(&dealt, "batch", count);
    let mut send = senders(&dealt, &mut batch);
    let (mut rows, mut first) = (Vec::new(), None);
    for g in 0..count as u32 {
        let req = request(&dealt, &mut signers, &[g], &ids, &[0, 1, 2], "r", g as u64);
        let bytes = req.encode();
        let replies: Vec<_> = (0..3).map(|a| send[a].hand_off(public, &bytes).unwrap()).collect();
        let handed = collect(public, &batch.rid, &shown_of(&batch, &[g]), &bytes, &replies).unwrap();
        let mut take = handed.takes[0].clone();
        if kind == 2 {
            if g == 0 {
                first = signers[0].take(public, &take).err();
                continue;
            }
            // The coordinator forges the MAC under the false keys, which the false dealer knows.
            let at = take.len() - 32;
            let mut x = [0u8; 32];
            for a in 0..3u32 {
                let mac = short(
                    b"gyre-helped/mac",
                    &[&fp[a as usize], &a.to_le_bytes(), &0u32.to_le_bytes(), &handed.label],
                );
                for b in 0..32 {
                    x[b] ^= mac[b];
                }
            }
            take[at..].copy_from_slice(&x);
        }
        signers[0].take(public, &take).unwrap();
        signers[1].take(public, &handed.takes[1]).unwrap();
        let (mut s, one) = Session::open(public, &handed, 0, 0, &m).unwrap();
        let r1 = round(&mut signers, &ids, |p| p.round1_among(public, &ids, &m, &one)).unwrap();
        let e = s.sum_one(&r1).unwrap();
        let two = s.claim_one(&e).unwrap();
        let r2 = round(&mut signers, &ids, |p| p.round2(public, &two)).unwrap();
        let (psi, psi2) = s.sum_two(public, &r2).unwrap();
        let (a, b) = (vec![Q / 2; N1], vec![16 * 261888; N2]);
        let (three, passes) = s.claim_two(public, &a, &b).unwrap();
        assert!(passes);
        let r3 = round(&mut signers, &ids, |p| p.round3(public, &three)).unwrap();
        let lock = s.locks(&r3).unwrap().1[1];
        let own = draw(&t1.holders()[1], &s.chain(), 1);
        let (star, seen) = (vector(&e, &a, &b), vector(&e, &psi, &psi2));
        let diff: Vec<F11> = (0..star.len()).map(|p| star[p].minus(seen[p])).collect();
        let y = lock.minus(own).plus(inner(t1.k(), &diff));
        let mu = public.mu(b"", b"one approved message").unwrap();
        let (_, c_hat) = challenge(&mu, &w1_of(&handed.d_low[0][0], &digits_of(&e)));
        rows.push([c_hat.to_vec(), y.0.to_vec()].concat());
    }
    let sigma = solve(rows, 256).unwrap();
    let mut hat = [[0u32; 256]; 5];
    for p in 0..256 {
        let mut v = [0u32; 11];
        v.copy_from_slice(&sigma[p]);
        let slot = divide(Ext(v), t1.k()[V_E + p]);
        for i in 0..5 {
            hat[i][p] = mul(slot.0[i], inverse(8));
        }
    }
    let (l0, l1) = (weight_of(&ids, 0), weight_of(&ids, 1));
    let mut got = 0;
    for i in 0..5 {
        mldsa::ring::intt(&mut hat[i]);
        for j in 0..256 {
            let c = 256 * i + j;
            let s = add(add(hat[i][j], mul(l0, claimed[c])), mul(l1, t1.s1()[c]));
            got += (s == dealt.s1[c]) as usize;
        }
    }
    (got, first)
}

#[test]
fn a_whole_false_file_is_refused_at_the_hand_off() {
    assert_eq!(play(2).1, Some(Abort::Echo));
}

#[test]
fn a_share_overwritten_alone_gives_the_key_beside_a_control() {
    assert_eq!(play(1), (N1, None));
    assert!(play(0).0 < 4, "the control");
}

//! Honest batches verify, bad deals are dropped, false proofs are rejected, and sessions keep the one-answer rule.
mod common;
use common::*;
use deal::{class::*, lead::*, link::*, verify::*, wallet::*, F};

fn small() -> Batch {
    Batch::new(Class::demo(1, 64, 32, 2, false))
}
#[test]
fn honest_batches_verify() {
    for (m, n, k, one) in [
        (64, 32, 1, false),
        (64, 64, 2, false),
        (128, 32, 3, false),
        (256, 32, 2, false),
        (512, 32, 2, false),
        (1024, 32, 2, false),
        (64, 1024, 2, false),
        (128, 64, 2, true),
        (64, 32, 3, true),
    ] {
        let mut b = Batch::new(Class::demo(2, m, n, k, one));
        let d = b.deals();
        assert_eq!(b.dropped(&d, &Cheat::default()), Some(vec![]));
    }
}
#[test]
fn servers_in_threads_over_tcp() {
    let mut b = small();
    let d = b.deals();
    let mut far = remote(b.sessions.pop().unwrap());
    let mut l: Vec<Box<dyn Link>> = vec![Box::new(&mut b.sessions[0]), Box::new(&mut far)];
    let (xs, p) =
        prove(&b.c, &[&b.keys[0].pk, &b.keys[1].pk], &d, &mut l, &mut |_, _| None, &Cheat::default()).unwrap();
    assert!(verify(&b.c, &xs, &p).is_some());
}

/// Slots 1 to 7: a false carry, a false statement, altered core, helper, mask of the helper and ciphertext, and an
/// empty slot. Slot 9 repeats slot 8.
fn bad_deals(b: &Batch) -> Vec<Deal> {
    let (c, mut d) = (&b.c, b.deals());
    let (x, mut w) = demo_instance(c.m, 1);
    w[5][200] ^= 4;
    d[0] = wallet(1).deal_unchecked(c, &b.keys, &x, &w).unwrap().deal;
    let (mut x, w) = demo_instance(c.m, 2);
    x[9] ^= 1;
    d[1] = wallet(2).deal_unchecked(c, &b.keys, &x, &w).unwrap().deal;
    d[2].delta[5000] ^= 1;
    d[3].delta[c.core_len() + 77] ^= 1;
    *d[4].delta.last_mut().unwrap() ^= 1;
    d[5].cts[1][3] ^= 1;
    d[6] = Deal::empty(c);
    d[8] = d[7].clone();
    d
}
#[test]
fn bad_deals_are_dropped_and_a_copy_is_accepted_twice() {
    let mut b = small();
    let d = bad_deals(&b);
    assert_eq!(b.dropped(&d, &Cheat::default()), Some((1..8).collect()));
}
#[test]
fn a_lead_cannot_keep_a_bad_deal() {
    for s in 1..8 {
        let mut b = small();
        let d = bad_deals(&b);
        assert_eq!(b.dropped(&d, &Cheat { accept: vec![s], ..Default::default() }), None);
    }
}
/// The lead keeps a deal with a false gate (slot 1) or a false statement (slot 2), and moves the error from check to
/// check. Each case leaves one check to catch it.
#[test]
fn a_lead_cannot_hide_a_bad_deal() {
    use Lie::*;
    let mut cases =
        vec![vec![Ell(0)], vec![Ell(0), A], vec![Ell(0), B], vec![Ell(1)], vec![Ell(2)], vec![Ell(3)], vec![Eps]];
    cases.extend((1..5).map(|j| vec![Ell(1), Message(j)]));
    for lies in cases {
        for s in [1, 2] {
            let mut b = small();
            let d = bad_deals(&b);
            assert_eq!(b.dropped(&d, &Cheat { accept: vec![s], lies: lies.clone(), ..Default::default() }), None);
        }
    }
}
#[test]
fn a_false_statement_cannot_skip_the_glue() {
    let mut b = small();
    let d = bad_deals(&b);
    assert_eq!(b.dropped(&d, &Cheat { late: vec![2], ..Default::default() }), None);
}
#[test]
fn slot_zero_is_refused() {
    for early in [vec![], vec![0]] {
        let mut b = small();
        let d = b.deals();
        let (s0, s1) = b.sessions.split_at_mut(1);
        s1[0].collude(&s0[0]);
        let left = early.is_empty().then(Vec::new);
        assert_eq!(b.dropped(&d, &Cheat { early, ..Default::default() }), left);
    }
}
#[test]
fn false_values_at_zeta_and_false_nonces_are_refused() {
    for lie in (1..4).map(Lie::Zeta).chain((0..4).map(Lie::Nonce)) {
        let mut b = small();
        let d = b.deals();
        assert_eq!(b.dropped(&d, &Cheat { lies: vec![lie], ..Default::default() }), None);
    }
}
#[test]
fn deals_of_the_wrong_shape_count_as_empty() {
    let mut b = small();
    let mut d = b.deals();
    d[0].x.truncate(32);
    d[0].cts[0].extend([0; 32]);
    d[0].cts[1].extend([0; 32]);
    d[1].cts.pop();
    d[2].delta.pop();
    d[3].x.push(0);
    assert_eq!(b.dropped(&d, &Cheat::default()), Some(vec![1, 2, 3, 4]));
}
#[test]
fn a_lead_can_drop_a_good_deal() {
    let mut b = small();
    let d = b.deals();
    assert_eq!(b.dropped(&d, &Cheat { drop: vec![4], ..Default::default() }), Some(vec![4]));
}
/// No equation reads a statement outside S_1, so only the transcript and the fixed length bind it.
#[test]
fn the_transcript_binds_every_statement() {
    let mut b = small();
    let d = bad_deals(&b);
    let (xs, p) = b.prove(&d, &Cheat::default()).unwrap();
    let mut y = xs.clone();
    y[1][9] ^= 1;
    assert!(verify(&b.c, &y, &p).is_none());
    let mut y = xs.clone();
    let moved: Vec<u8> = y[1].drain(..32).collect();
    y[0].extend(moved);
    assert!(verify(&b.c, &y, &p).is_none());
}
#[test]
fn a_missing_answer_drops_only_its_slot() {
    let mut b = Batch::new(Class::demo(1, 64, 32, 2, true));
    let mut d = b.deals();
    d[2] = d[3].clone();
    assert_eq!(b.dropped(&d, &Cheat::default()), Some(vec![3]));
}

#[test]
fn altered_proofs_are_rejected() {
    let mut b = small();
    let d = b.deals();
    let (xs, p) = b.prove(&d, &Cheat::default()).unwrap();
    assert!(verify(&b.c, &xs, &p).is_some());
    let head = 5144; // every eighth byte before the first openings, then a spread over the rest, and the last rounds
    for i in (0..head).step_by(8).chain((head..p.len()).step_by(1499)).chain((p.len() - 400..p.len()).step_by(8)) {
        let mut q = p.clone();
        q[i] ^= 1 << (i / 8 % 8);
        assert!(verify(&b.c, &xs, &q).is_none(), "byte {i}");
    }
    for s in 0..31 {
        let mut y = xs.clone();
        y[s][s] ^= 1;
        assert!(verify(&b.c, &y, &p).is_none());
    }
    let mut y = xs.clone();
    y.swap(0, 1);
    assert!(
        verify(&b.c, &y, &p).is_none()
            && verify(&b.c, &xs, &p[..p.len() - 1]).is_none()
            && verify(&Class::demo(2, 64, 32, 2, false), &xs, &p).is_none()
    );
}

/// Changes that only the roots can show: one bit in both servers' columns, a salt, and a path in each tree.
#[test]
fn openings_must_match_the_roots() {
    let mut b = small();
    let d = b.deals();
    let (xs, p) = b.prove(&d, &Cheat::default()).unwrap();
    let (head, server, quotients) = (5144, 218 * (512 + 32 + 384), 218 * (192 + 384));
    let mut at =
        vec![vec![head, head + server], vec![head + 512], vec![head + server + 544], vec![head + 2 * server + 192]];
    let mut o = head + 2 * server + quotients;
    for (j, (t, d, _)) in LEVELS.iter().enumerate().skip(1) {
        o += 4 * 48 + if j < 3 { 64 } else { 108 * 24 + 8 };
        at.push(vec![o + 384]);
        o += t * (384 + 64 * deal::hash::height(*d));
    }
    assert_eq!(o + 7 * 48, p.len());
    for places in at {
        let mut q = p.clone();
        for i in places {
            q[i] ^= 1;
        }
        assert!(verify(&b.c, &xs, &q).is_none());
    }
    assert!(verify(&b.c, &xs, &[&p[..], &[0]].concat()).is_none() && verify(&b.c, &xs[1..], &p).is_none());
    let mut y = xs.clone();
    y[3].extend([0; 32]);
    assert!(verify(&b.c, &y, &p).is_none());
}

/// A server that adds an error to one piece of its answer to a given step.
struct Faulty<'a>(&'a mut deal::server::Session, u8, usize);
impl Link for Faulty<'_> {
    fn call(&mut self, m: &[u8], d: &[&[u8]], out: &mut dyn FnMut(&[u8])) -> bool {
        let mut n = 0;
        let hit = m[0] == self.1;
        let at = self.2;
        self.0.send(m, d, &mut |p| {
            let mut p = p.to_vec();
            if hit && n == at {
                p[40] ^= 1;
            }
            n += 1;
            out(&p)
        })
    }
}
#[test]
fn a_false_server_drops_a_slot_or_stops_the_batch() {
    for (step, piece, left) in
        [(1, 0, None), (2, 4, Some(vec![5])), (3, 0, None), (4, 0, None), (4, 9, None), (5, 7, None)]
    {
        let mut b = small();
        let d = b.deals();
        let (s0, s1) = b.sessions.split_at_mut(1);
        let mut l: Vec<Box<dyn Link>> = vec![Box::new(&mut s0[0]), Box::new(Faulty(&mut s1[0], step, piece))];
        let (xs, p) =
            prove(&b.c, &[&b.keys[0].pk, &b.keys[1].pk], &d, &mut l, &mut |_, _| None, &Cheat::default()).unwrap();
        assert_eq!(verify(&b.c, &xs, &p).map(|s| (1..32).filter(|&i| !s[i]).collect::<Vec<_>>()), left);
    }
}
/// A server that leaves out the last piece of its answer to a given step, shortens it, or adds one.
struct Misshapen<'a>(&'a mut deal::server::Session, u8, usize);
impl Link for Misshapen<'_> {
    fn call(&mut self, m: &[u8], d: &[&[u8]], out: &mut dyn FnMut(&[u8])) -> bool {
        let mut a = vec![];
        let ok = self.0.send(m, d, &mut |p| a.push(p.to_vec()));
        if m[0] == self.1 {
            match self.2 {
                0 => {
                    a.pop();
                }
                1 => {
                    a.last_mut().unwrap().pop();
                }
                _ => a.push(a[0].clone()),
            }
        }
        for p in a {
            out(&p)
        }
        ok
    }
}
#[test]
fn the_lead_stops_at_a_misshapen_answer() {
    for step in 1..6 {
        for how in 0..3 {
            let mut b = small();
            let d = vec![Deal::empty(&b.c); 31];
            let (s0, s1) = b.sessions.split_at_mut(1);
            let mut l: Vec<Box<dyn Link>> = vec![Box::new(&mut s0[0]), Box::new(Misshapen(&mut s1[0], step, how))];
            assert!(
                prove(&b.c, &[&b.keys[0].pk, &b.keys[1].pk], &d, &mut l, &mut |_, _| None, &Cheat::default()).is_none()
            );
        }
    }
}

#[test]
fn one_answer_rule() {
    let mut b = small();
    let d = b.deals();
    let h1 = b.h1(1, &d);
    let s = &mut b.sessions[1];
    let mut send = |m: &[u8]| s.send(m, &[], &mut |_| ());
    let (r, pos) =
        (rand_f(1), |n: u16| -> Vec<u8> { std::iter::once(5).chain((0..n).flat_map(|x| x.to_le_bytes())).collect() });
    let mut other = h1.clone();
    other[1 + 1184] ^= 1;
    assert!(!send(&msg(2, &rand_fs(1, 11))) && !send(&other) && !send(&h1[..h1.len() - 1]) && send(&h1) && !send(&h1));
    assert!(
        !send(&msg(4, &[r]))
            && !send(&msg(2, &rand_fs(1, 10)))
            && send(&msg(2, &rand_fs(1, 11)))
            && !send(&msg(2, &rand_fs(2, 11)))
    );
    assert!(send(&msg(3, &rand_fs(1, 32))) && !send(&msg(3, &rand_fs(2, 32))));
    assert!(
        !send(&msg(4, &[r + r.frob(96)]))
            && !send(&msg(4, &[F::k(5)]))
            && send(&msg(4, &[r]))
            && !send(&msg(4, &[rand_f(2)]))
    );
    assert!(!send(&pos(257)) && !send(&[5, 0, 218]) && send(&pos(256)) && !send(&pos(1)));
}

#[test]
fn wallet_checks() {
    let b = small();
    let (c, (x, w)) = (&b.c, demo_instance(64, 1));
    let deal = |k: &[SignedKey], x: &[u8], c: &Class| wallet(1).deal(c, k, x, &w);
    assert!(
        deal(&b.keys, &x, c).unwrap() == deal(&b.keys, &x, c).unwrap()
            && deal(&b.keys, &x, c) != wallet(2).deal(c, &b.keys, &x, &w)
    );
    let mut k = b.keys.clone();
    k.swap(0, 1);
    assert!(deal(&k, &x, c).is_none());
    let mut k = b.keys.clone();
    k[1].pk[0] ^= 1;
    assert!(deal(&k, &x, c).is_none());
    let s = deal::server::Server::new();
    assert!(deal(&[s.open(c, 0).1, s.open(c, 1).1], &x, c).is_none());
    let o = Batch::new(Class::demo(1, 64, 32, 2, true));
    let answer = |k: &[SignedKey], x: &[u8]| wallet(1).answer(&o.c, k, x, &w, &rand_fs(1, 10));
    assert!(
        answer(&o.keys, &x).is_some()
            && answer(&o.keys, &demo_instance(64, 2).0).is_none()
            && answer(&b.keys, &x).is_none()
    );
    assert!(
        deal(&b.keys, &demo_instance(64, 2).0, c).is_none()
            && deal(&b.keys, &x, &Class::demo(2, 64, 32, 2, false)).is_none()
    );
}

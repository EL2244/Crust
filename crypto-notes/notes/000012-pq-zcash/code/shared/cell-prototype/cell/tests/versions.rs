//! Who can make a new version of a transaction, and what the retry lemma (Lemma Y of C.8) needs.
//! Each case runs on the ideal proof system and on real wallet proofs with real signatures.
use cell::{build::*, kit::*, ledger::*, objects::*, proofs::*, relation::*, tx::*};

const K: u64 = 1_000_000;

/// A build with its approvals: what a delegate holds, and what a host holds in its session.
struct Session {
    d: Draft,
    scopes: Vec<Scope>,
    approvals: Vec<Approval>,
}

/// Signs whole cells, one range for each (first cell, last cell, account), with the default deadline h + 112.
fn approve(w: &mut World, d: Draft, ranges: &[(u16, u16, &Acct)]) -> Session {
    let (h, phi) = (w.c.anchor().unwrap().h as u32, w.phi(&d));
    let (mut scopes, mut approvals) = (vec![], vec![]);
    for (a, b, acct) in ranges {
        let sc = Scope { lo: 2 * a, hi: 2 * b + 1, d: h + 112, cap: if *a == 0 { 2 * phi } else { 0 } };
        approvals.extend(w.approve(&d, sc, acct, &[0]));
        scopes.push(sc);
    }
    Session { d, scopes, approvals }
}

/// A version at the newest anchor of the chain: transaction, witnesses and proofs.
fn prove(w: &mut World, s: &Session) -> (Tx, Vec<Wit>, Result<Vec<St>, Vec<E>>) {
    let (c, mut d) = (w.c.anchor().unwrap(), s.d.clone());
    let acts = w.acts(&d, &c, &s.scopes, &s.approvals).unwrap();
    let x = w.wits(&mut d, &c, &acts);
    let p = w.prove(&x);
    (d.tx, x, p)
}

fn prove_and_mine(w: &mut World, s: &Session) -> bool {
    let (t, _, p) = prove(w, s);
    p.is_ok_and(|p| w.mine(vec![], &[t], &p).is_ok())
}

fn executed(w: &World, s: &Session) -> bool {
    !w.c.find(&s.d.tx.cells[0].cm[0]).is_empty()
}

fn both(case: fn(&dyn Ps, &str)) {
    let p = Params { max_stamps: 1 << 18, ..Params::new(1, false) };
    case(&Ideal::new(&p), "ideal");
    case(&Leaves::new(&p, "ap", SHAPE_SMALL), "real");
}

fn accounts(ps: &dyn Ps) -> [Acct; 3] {
    [1, 2, 3].map(|s| Acct::new(ps.sigs(), s, 1, 1))
}

/// A prover of cells 1 and 2 holds no signature, since the only one is checked in cell 0.
/// It can change the salt of the link between its cells, and nothing that cell 0 states.
#[test]
fn link_salt() {
    both(|ps, mode| {
        let [u, payee, _] = accounts(ps);
        let mut w = World::new(ps, NfSet::default(), 1);
        let n = w.mint(&[(&u, K)]);
        let mut a = vec![(&u, Some(n[0]), &u, K / 2), (&u, None, &payee, K / 2)];
        a.extend([(&u, None, &u, 0); 4]);
        let d = w.draft(X::default(), &a);
        let s = approve(&mut w, d, &[(0, 2, &u)]);
        let (tx, x, p) = prove(&mut w, &s);
        let p = p.unwrap();
        assert!(x[1..].iter().all(|x| x.a.iter().all(|q| q.row.act == 0)));

        // new proofs for cells 1 and 2 after an edit; cell 0 keeps the host's proof
        let mut again = |edit: &dyn Fn(&mut Tx, &mut [Wit])| {
            let (mut t, mut y) = (tx.clone(), x[1..].to_vec());
            edit(&mut t, &mut y);
            let q = w.prove(&y).unwrap();
            let tip = w.c.tip();
            let r = w.mine(vec![], &[t.clone()], &[&p[..1], &q[..]].concat());
            w.c.rewind(tip);
            (t, r)
        };
        let relink = |i: usize| {
            move |t: &mut Tx, y: &mut [Wit]| {
                // link i is opened by cell i + 1, whose witness is y[i]
                y[i].lin.salt = [7; 4];
                t.links[i] = y[i].lin.hash();
                y[i].x.lk[0] = t.links[i];
                if i > 0 {
                    (y[i - 1].salt_out, y[i - 1].x.lk[1]) = ([7; 4], t.links[i]);
                }
            }
        };
        let (t, inner) = again(&relink(1));
        let (_, border) = again(&relink(0));
        let (_, salt) = again(&|t, y| {
            t.s = [5, 6];
            y.iter_mut().for_each(|x| x.x.s = t.s);
        });
        let br = w.c.branch();
        assert!(t.txid(br) == tx.txid(br) && t.h8 == tx.h8 && t.s == tx.s && t.auth_digest() != tx.auth_digest());
        println!("{mode}: link between the prover's cells changed, same txid, anchor and salt: {inner:?}");
        println!("{mode}: link next to the signed cell changed: {border:?}; version salt changed: {salt:?}");
        assert!(inner.is_ok() && border.is_err() && salt.is_err());
    })
}

/// The first heir by position: a held note of nonzero value made by an own action of t.
fn first_heir(w: &World, own: &Acct, t: &Draft) -> Held {
    let mine = |h: &&Held| h.note.pk == own.pk(w.c.p.alg, &h.bl);
    let worth = |h: &&Held| w.c.find(&h.note.cm()).first().is_some_and(|f| h.note.v > f.2.amt);
    *t.outs.iter().filter(mine).find(worth).unwrap()
}

/// A peer relays two joint sessions of one account into one version T. Its cell 1 spends the input of entry A,
/// so the change of cell 0 is an heir, and the retry B spends it. If cell 0 is built again with the same bytes
/// beside a cell of the peer's, a fork has that note with A's input unspent, and executes both A and B.
#[test]
fn relayed_sessions() {
    both(|ps, mode| {
        for replay in [true, false] {
            let [u, payee, peer] = accounts(ps);
            let mut w = World::new(ps, NfSet::default(), 2);
            let n = w.mint(&[(&u, K), (&u, K), (&peer, K)]);
            let fork = w.c.tip();
            let pay = |w: &mut World, h: Held, v: u64| w.draft(X::default(), &[(&u, Some(h), &u, v - K / 4), (&u, None, &payee, K / 4)]);
            let d = pay(&mut w, n[0], K);
            let a = approve(&mut w, d, &[(0, 0, &u)]);

            let cell0 = [(&u, Some(n[1]), &u, K / 2), (&u, None, &peer, K / 2)];
            let d = w.draft(X::default(), &[&cell0[..], &[(&u, Some(n[0]), &u, 0), (&u, None, &peer, K)]].concat());
            let t = approve(&mut w, d, &[(0, 0, &u), (1, 1, &u)]);
            let mut d = w.draft(X::default(), &[&cell0[..], &[(&peer, Some(n[2]), &peer, K), (&peer, None, &peer, 0)]].concat());
            if replay {
                d.tx.cells[0] = t.d.tx.cells[0].clone();
                d.plans[..2].clone_from_slice(&t.d.plans[..2]);
                d.outs[..2].copy_from_slice(&t.d.outs[..2]);
                w.recore(&mut d);
            }
            let t2 = approve(&mut w, d, &[(0, 0, &u), (1, 1, &peer)]);

            assert!(prove_and_mine(&mut w, &t));
            w.ripen();
            assert!(!executed(&w, &a), "rule Y1");
            let g = first_heir(&w, &u, &t.d);
            let v = g.note.v - w.c.find(&g.note.cm())[0].2.amt;
            let d = pay(&mut w, g, v);
            let b = approve(&mut w, d, &[(0, 0, &u)]); // tied, so rule Y3 lets a delegate have it

            w.c.rewind(fork);
            assert!(prove_and_mine(&mut w, &t2) && prove_and_mine(&mut w, &a));
            w.ripen();
            let twice = prove_and_mine(&mut w, &b);
            println!("{mode}: replayed randomness {replay}: first attempt and tied retry both executed: {twice}");
            assert_eq!(twice, replay);
        }
    })
}

/// The retry B waits until A's deadline, skips the tie and spends another note. On a fork that executed A,
/// the version that B's host made names another root and is refused. A version at the fork's root is accepted:
/// statement V2 says that making one takes B's signatures.
#[test]
fn untied_retry_needs_v2() {
    both(|ps, mode| {
        let [u, payee, _] = accounts(ps);
        let mut w = World::new(ps, NfSet::default(), 3);
        let n = w.mint(&[(&u, K), (&u, K)]);
        let fork = w.c.tip();
        let pay = |w: &mut World, h: Held| w.draft(X::default(), &[(&u, Some(h), &u, K / 2), (&u, None, &payee, K / 2)]);
        let d = pay(&mut w, n[0]);
        let a = approve(&mut w, d, &[(0, 0, &u)]);
        let (ta, _, pa) = prove(&mut w, &a);
        while w.c.anchor().unwrap().h < a.scopes[0].d as u64 {
            w.skip(1);
        }
        let d = pay(&mut w, n[1]);
        let b = approve(&mut w, d, &[(0, 0, &u)]);
        let (tb, _, pb) = prove(&mut w, &b);
        let (tip, pb) = (w.c.tip(), pb.unwrap());
        assert!(w.mine(vec![], &[tb.clone()], &pb).is_ok());

        w.c.rewind(fork);
        w.mine(vec![], &[ta], &pa.unwrap()).unwrap();
        w.skip(tip - w.c.tip());
        let kept = w.mine(vec![], &[tb], &pb);
        let moved = prove_and_mine(&mut w, &b);
        println!("{mode}: on the fork that executed the first attempt, the host's version: {kept:?}; a version at the fork's root accepted: {moved}");
        assert!(kept.is_err() && moved);
    })
}

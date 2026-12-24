//! Valid segments pass, and each named check is the only one that stops some invalid segment.
use base::*;
use prover::{circuit::*, prove::*, verify::verify};
use segment::{dom::*, ledger::*, relation::*, run::*};

const N: Signer = Signer::None;
fn ok(w: &Wit) -> bool {
    let r = native(w).0;
    failed();
    r
}
/// The witness is refused, and passes once the check is deleted.
fn only(name: &'static str, w: &Wit) {
    assert!(!ok(w), "{name}: accepted");
    assert!(without(&[name], || ok(w)), "{name}: another check fails");
    println!("{name}: needed");
}
fn with(w: &Wit, f: impl FnOnce(&mut Wit)) -> Wit {
    let mut w = w.clone();
    f(&mut w);
    w
}
fn register(l: &mut Ledger, a: &Account, k: usize) {
    for (j, p) in a.needs(l, k) {
        if let Some(p) = p {
            l.register(j, p, vec![], 0);
        }
    }
}
/// An account at the tip's epoch whose draw gives this class.
fn young(class: usize, genesis: bool, fl: u64) -> (Ledger, Account, Vec<Note>) {
    (0..)
        .find_map(|i| {
            let mut l = Ledger::new(800 * EPOCH + 9);
            let mut a = Account::new([i, 9, 9, 9], Z, 800 * EPOCH, fl);
            if !genesis {
                a.place(&mut l, 800 * EPOCH + 3, 0, 1000);
            }
            let n = vec![a.receive(&mut l, 800 * EPOCH + 5, 4, 500)];
            (a.class(&l, &n).1 == class).then_some((l, a, n))
        })
        .unwrap()
}

#[test]
fn honest_chain() {
    // a genesis claims, its successor is recovered from x alone, waits, and spends in each higher class
    let (mut l, a, notes) = young(0, true, 0);
    let (good, x, _, _) = native(&a.spend(&l, &N, 0, 3, &notes, &[10], 5));
    assert!(good);
    let mut b = a.recover(&x, 1, 3).unwrap();
    assert_eq!(b.st.bal, 485);
    let bal = b.st.bal;
    b.place(&mut l, 800 * EPOCH + 10, 0, bal);
    let more = b.receive(&mut l, 800 * EPOCH + 5, 5, 9000);
    for e in [800, 801, 802, 815, 816, 832, 1023, 1024, 1280, 3000] {
        l.h = e * EPOCH + 20;
        let k = b.class(&l, &[]).1;
        register(&mut l, &b, k);
        for j in 0..4 {
            register(&mut l, &b, j);
            assert_eq!(ok(&b.spend(&l, &N, j, 3, &[more.clone()], &[10], 5)), j == k);
        }
        let x = native(&b.spend(&l, &N, k, 3, &[more.clone()], &[10], 5)).1;
        assert!(b.recover(&x, 1, 3).is_some());
        only("R5.clear", &b.spend(&l, &N, k, 3, &[more.clone(), notes[0].clone()], &[10], 5));
    }
}
#[test]
fn every_bit_of_a_leaf() {
    let (mut l, a, _) = young(0, false, 0);
    let mut seen = std::collections::HashSet::new();
    for i in 0..243 {
        let n = a.receive(&mut l, 799 * EPOCH, i, 1);
        assert!(seen.insert(map_bit(n.at)));
        let (good, x, _, _) = native(&a.spend(&l, &N, 0, 1, &[n], &[1], 0));
        assert!(good && a.recover(&x, 1, 1).is_some());
    }
}
#[test]
fn state_and_value() {
    let (l, a, n) = young(0, false, 0);
    let w = a.spend(&l, &N, 0, 3, &n, &[10], 5);
    assert!(ok(&w));
    only(
        "R1.leaf",
        &with(&w, |w| {
            w.st.bal += 1;
            w.bal2 += 1
        }),
    );
    only("R2.keys", &with(&w, |w| w.mk[0] ^= 2));
    only(
        "R5.note",
        &with(&w, |w| {
            w.claims[0].v += 1;
            w.bal2 += 1
        }),
    );
    only(
        "R5.idle value",
        &with(&w, |w| {
            w.claims[1].v = 1;
            w.bal2 += 1
        }),
    );
    only("R5.idle position", &with(&w, |w| w.claims[1].path[0].0 = 1));
    only("R5.order", &with(&w, |w| w.claims.swap(0, 1)));
    only("R5.map", &with(&w, |w| w.claims[0].salt[0] ^= 1));
    set_hints(vec![("R5.siblings", vec![1; 8])]);
    only("R5.siblings", &w);
    set_hints(vec![]);
    only(
        "R6.range",
        &with(&w, |w| {
            w.outs[0].1 = !0;
            w.bal2 += 11
        }),
    );
    only("R7.sum", &with(&w, |w| w.bal2 += 1));
    only(
        "R7.new",
        &with(&w, |w| {
            w.outs[0].1 += w.bal2 + 1;
            w.bal2 = !0
        }),
    );
    only(
        "R7.public",
        &with(&w, |w| {
            w.vb = (VMAX + 1).wrapping_neg();
            w.outs[0].1 = VMAX;
            w.bal2 += 11
        }),
    );
    assert!(ok(&with(&w, |w| {
        w.vb = 7u64.wrapping_neg();
        w.bal2 += 7
    })));
    only(
        "R7.fee",
        &with(&w, |w| {
            w.fee += 1;
            w.bal2 -= 1
        }),
    );
    only(
        "R7.fee limit",
        &with(&w, |w| {
            w.fee = !0;
            w.fee_max = !0;
            w.bal2 += 6
        }),
    );
    only("R7.expiry", &with(&w, |w| w.exp = w.h - 1));
    only("R8.floor", &with(&w, |w| w.fl2 = 4));
    let (mut l2, mut b) = (l.clone(), a.clone());
    b.st.ctr = (1 << 32) - 1;
    b.st.nxt = h3(app(NXT, 0), &Z, &Z, &Z);
    b.place(&mut l2, 800 * EPOCH + 3, 0, 1000);
    let tries = (0..)
        .map(|i| {
            b.st.bl = [i; 4];
            b.place(&mut l2, 800 * EPOCH + 3, 0, 1000);
            with(&b.spend(&l2, &N, 0, 3, &[], &[10], 5), |w| w.mk = Z)
        })
        .find(|w| without(&["R8.counter"], || ok(w)))
        .unwrap();
    only("R8.counter", &tries);
    let two = [a.receive(&mut l2, 799 * EPOCH, 1, 5), a.receive(&mut l2, 799 * EPOCH, 2, 5)];
    let mut a2 = a.clone();
    a2.place(&mut l2, 800 * EPOCH + 4, 0, 1000);
    let k = a2.class(&l2, &[]).1;
    only("R5.order", &a2.spend(&l2, &N, k, 3, &two, &[10], 5));
    // values that an honest chain never holds
    let mut rich = a2.clone();
    rich.place(&mut l2, 800 * EPOCH + 4, 1, !0);
    let kr = rich.class(&l2, &[]).1;
    only("R7.old", &with(&rich.spend(&l2, &N, kr, 3, &two[..1], &[0], 0), |w| w.bal2 = 4));
    let k = a2.class(&l2, &[]).1;
    let big = a2.receive(&mut l2, 799 * EPOCH, 3, !0);
    only(
        "R5.range",
        &with(&a2.spend(&l2, &N, k, 3, &[], &[10], 5), |w| {
            let c = a2.spend(&l2, &N, k, 3, &[Note { v: 0, ..big.clone() }], &[10], 5);
            w.claims = c.claims;
            w.claims[0].v = !0;
            w.bal2 -= 1
        }),
    );
}
/// Three equal notes side by side, claimed at a fourth position that the tree does not have.
#[test]
fn fourth_position() {
    let (mut l, a, _) = young(0, false, 0);
    let n = a.receive(&mut l, 799 * EPOCH, 0, 7);
    let cm = l.ct.at(0, n.at);
    for i in 1..3 {
        l.ct.set(n.at + i, cm);
    }
    only("digit", &with(&a.spend(&l, &N, 0, 3, &[n], &[10], 5), |w| w.claims[0].path[0].0 = 3));
}
#[test]
fn genesis() {
    let (l, a, n) = young(0, true, 0);
    let w = a.spend(&l, &N, 0, 3, &n, &[10], 5);
    assert!(ok(&w));
    only("R1.id", &with(&w, |w| w.beta += 1));
    only(
        "R1.balance",
        &with(&w, |w| {
            w.st.bal = 1;
            w.bal2 += 1
        }),
    );
    only("R1.position", &with(&w, |w| w.path[0].0 = 1));
    let e = a.spend(&l, &N, 0, 3, &[], &[0], 0);
    assert!(ok(&e));
    only("R1.map", &with(&e, |w| w.st.cr[0] ^= 1));
    only("R1.counter", &with(&e, |w| w.st.ctr = 1));
    only("R1.born", &Account::new([1; 4], Z, 801 * EPOCH, 0).spend(&l, &N, 0, 3, &[], &[0], 0));
    let mut l2 = l.clone();
    let w = (0..)
        .find_map(|i| {
            let old = a.receive(&mut l2, 799 * EPOCH + i, 0, 50);
            (a.class(&l2, &[old.clone()]).1 == 0).then(|| a.spend(&l2, &N, 0, 3, &[old], &[10], 5))
        })
        .unwrap();
    only("R3.claim height", &w);
}
#[test]
fn classes() {
    let (l, a, n) = young(1, false, 0);
    assert!(ok(&a.spend(&l, &N, 1, 3, &n, &[10], 5)));
    only("R3.draw", &a.spend(&l, &N, 0, 3, &n, &[10], 5));
    let (l, a, n) = young(1, true, 0);
    assert!(ok(&a.spend(&l, &N, 1, 3, &n, &[10], 5)));
    only("R3.draw", &a.spend(&l, &N, 0, 3, &n, &[10], 5));
    only("R3.class", &a.spend(&l, &N, 1, 3, &[], &[0], 0));
    let (l, a, n) = young(0, false, 0);
    only("R3.class", &a.spend(&l, &N, 1, 3, &n, &[10], 5));
    let (l, a, n) = young(2, false, 2);
    let w = a.spend(&l, &N, 2, 3, &n, &[10], 5);
    assert!(ok(&w) && w.bal2 == 1485 - BURN[2]);
    only("R3.floor", &with(&a.spend(&l, &N, 0, 3, &n, &[10], 5), |w| w.bal2 = 1485));
    only("R7.burn", &with(&w, |w| w.burn_max -= 1));
    only("R3.top", &with(&w, |w| w.top = 1));
    only(
        "R7.burn range",
        &with(&w, |w| {
            w.rows[2].sur = !0;
            w.burn_max = !0;
            w.bal2 = 1486
        }),
    );
    let (l, a, n) = example(1, Z, 1);
    only("R3.age", &with(&a.spend(&l, &N, 0, 3, &n, &[10], 5), |w| w.bal2 += BURN[1]));
}
#[test]
fn tables() {
    for k in 1..4 {
        for s in 0..2 * k {
            let (mut l, a, n) = example(k, Z, 2);
            let [nf, lk] = a.nf_lk();
            let (j, p) = a.needs(&l, k)[s];
            let p = p.unwrap();
            let u = key(label(&lk, j, p), &nf);
            let clean = a.spend(&l, &N, k, 3, &n, &[10], 5);
            assert!(ok(&clean));
            only("R4.depth", &with(&clean, |w| w.slots[s].active = false));
            let mut r = Rng::new(5);
            let mut keys: Vec<Dg> = (0..50).map(|_| r.dg()).collect();
            keys.push(u);
            l.register(j, p, keys, 0); // an earlier spend is in this table
            l.register(j, p + 2, vec![], 0);
            l.register(j + 1, p, vec![], 0);
            if p > 0 {
                l.register(j, p - 1, vec![], 0);
            }
            let w = a.spend(&l, &N, k, 3, &n, &[10], 5);
            only("R4.below", &w);
            let mut v = u;
            v[0] += 1;
            only("R4.above", &with(&w, |w| w.slots[s] = l.slot(j, p, &v)));
            only("R4.record", &with(&w, |w| w.slots[s] = clean.slots[s].clone()));
            only(
                "R4.table",
                &with(&w, |w| {
                    w.slots[s].keys = [Z, [!0; 4], [!0; 4]];
                    w.slots[s].upper = false
                }),
            );
            only(
                "R4.record",
                &with(&w, |w| {
                    let o = l.slot(j + 1, p, &u);
                    w.slots[s] = Slot { st: w.slots[s].st, en: w.slots[s].en, ..o }
                }),
            );
            if s % 2 == 1 {
                only("R4.start", &with(&w, |w| w.slots[s] = l.slot(j, p + 2, &key(label(&lk, j, p + 2), &nf))));
                only("R4.end", &with(&w, |w| w.slots[s] = w.slots[s - 1].clone()));
            }
        }
    }
}
/// Real proofs: the prover is forced to run on bad witnesses, so only the verifier can refuse.
#[test]
fn proofs() {
    for name in ["few", "hypertree"] {
        let s = Signer::named(name);
        let (l, a, n) = example(1, s.pk(), 3);
        let w = a.spend(&l, &s, 1, 3, &n, &[10], 5);
        let ci = setup(&Shape::parse(&fit(&w)), &w);
        let run = |w: &Wit| {
            (0..9)
                .find_map(|i| {
                    let t = witness(&ci, w);
                    failed();
                    let x = t.x;
                    prove_dbg(&ci, &ci.vk, t, &[i; 4], false, &mut Default::default()).map(|p| verify(&ci, &x, &p).0)
                })
                .unwrap()
        };
        assert!(run(&w));
        let bad = with(&w, |w| w.sh[0] ^= 1);
        only("R2.signature", &bad);
        for b in [
            bad,
            with(&w, |w| w.bal2 += 1),
            with(&w, |w| w.slots[1].upper ^= true),
            with(&w, |w| w.claims[2].bits[0] ^= 1 << 60),
            with(&w, |w| w.sim = Some(([1; 4], Z))),
        ] {
            assert!(!run(&b));
        }
    }
}
#[test]
fn trapdoor() {
    let (l, a, n) = young(0, false, 0);
    let w = a.spend(&l, &N, 0, 3, &n, &[10], 5);
    only("trapdoor", &with(&w, |w| w.sim = Some(([1; 4], [2; 4]))));
    assert!(ok(&with(&w, |w| {
        w.sim = Some(([1; 4], [2; 4]));
        w.target = gamma(&[2; 4])
    })));
    set_hints(vec![("statement", vec![1; 4])]);
    only("statement", &w);
    set_hints(vec![]);
}

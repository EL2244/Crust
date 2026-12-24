//! Tests: ill-formed programs, well-formed programs that are wrong or malicious, and attacks on the pool.
//! Each attack must fail, and many must succeed once the named defense is switched off.
use crate::*;
use std::sync::atomic::Ordering::Relaxed;

/// The two edges of a slot, in and out. Each is an optional pair: the hidden value passed between
/// slots, and the key that both ends share.
type E = [Option<(i64, Dg)>; 2];
/// A slot without edges.
const N: E = [None; 2];
/// A hook that does nothing, so the aggregator is honest.
const H0: Hook = &|_, _, _, _| ();
/// Counts of failed tests, passed tests, and tests run both with and without a defense.
static mut CT_: [u32; 3] = [0; 3];
/// Reports test n as passed if ok, with the detail x.
fn say(n: &str, ok: bool, x: String) {
    unsafe { CT_[ok as usize] += 1 }
    println!("{} {:<58} {}", if ok { "ok  " } else { "FAIL" }, n, x)
}

/// A posting of session s in the compressed form. With force, the live slots are those whose wallet
/// opened its columns. Otherwise they are the slots that pass the aggregator's direct check, and a
/// bundle is live only if all its slots are.
fn blk(s: &Session, force: bool) -> Vec<u8> {
    let mut l: Vec<bool> =
        if force { s.cols.iter().map(|c| c.is_some()).collect() } else { s.check(&[3; 4]) };
    if !force {
        for b in bundles(&s.cl) {
            let a = l[b.clone()].iter().all(|x| *x);
            l[b].fill(a)
        }
    }
    s.block(&l, &s.prove(&l).0)
}

/// Runs a session of the wallets h, with the adversary's hook k, fills the batch with dropouts, and posts
/// the slots that opened. Fails if a listed wallet did not open its columns, or the validator rejects.
fn go(n: &mut Network, mut h: Vec<Host>, k: Hook) -> R<()> {
    let (c, s) = (h.len(), n.sess(&mut h, k));
    if s.cols[..c].iter().any(|c| c.is_none()) {
        return Err("honest client left");
    }
    n.apply(&blk(&s, true)).map(|_| ())
}

/// Reports a test that passes if r is Ok.
fn pos(nm: &str, r: R<()>) {
    say(nm, r.is_ok(), format!("{:?}", r))
}

/// Reports a test that passes if a, run with the defense on, fails, and b, run with it off, succeeds.
fn two(nm: &str, a: R<()>, b: R<()>) {
    unsafe { CT_[2] += 1 }
    say(nm, a.is_err() && b.is_ok(), format!("check on: {:?}; check off: {:?}", a, b))
}

/// Runs the attack f on a copy of the network, and it must fail. Unless m is Defense::None, f runs again
/// with defense m disabled, and must then succeed.
fn att(n: &Network, nm: &str, m: Defense, f: &dyn Fn(&mut Network) -> R<()>) {
    let a = f(&mut n.clone());
    if let Defense::None = m {
        return say(nm, a.is_err(), format!("{:?}", a));
    }
    DISABLED.store(m as u32, Relaxed);
    let b = f(&mut n.clone());
    DISABLED.store(0, Relaxed);
    two(&format!("{} [{:?}]", nm, m), a, b)
}

/// A network for program pi (force skips the syntax check), with f applied to the setup: 4 slots,
/// a table of up to 2^16 records starting with 59 * 2^10 synthetic ones, a domain of 2^14 points,
/// 16 grinding bits, and both levels of Sigma forced.
fn net(pi: Program, force: bool, f: impl Fn(&mut Setup)) -> R<Network> {
    let mut s = Setup::new(pi, 1, 0, force)?;
    f(&mut s);
    Ok(Network::new(Params::new(&Arc::new(s), false, 2, 16, 14, 16, true), 59 << 10))
}

/// The wallet of seed s, and its address number 0.
fn wl_(n: &Network, s: u64) -> (Wallet, Address) {
    let w = Wallet::new(&n.p.sy, s, n.p.dev);
    let a = w.addr(&n.p.sy, 0);
    (w, a)
}

/// Posts a deposit of two outputs with values v to address a of wallet w, and returns the two notes.
fn fund(n: &mut Network, a: &Address, w: &Wallet, v: [u64; 2]) -> Vec<Note> {
    let (h, i) = (n.deposit([(a, v[0]), (a, v[1])]), n.tb.len());
    go(n, vec![h], H0).unwrap();
    (0..2)
        .map(|o| Note { s: w.s(0), k: nkey(&a.ck, &n.hd[i + o - n.tb.base]), v: v[o], i: i + o, dl: false })
        .collect()
}

/// A dishonest wallet w that spends inputs i and sends v and 0 to its own address 0, with fee 1, public
/// amount ex (an exit, or a deposit if negative), edges e and witness cheat tp. Being dishonest, it
/// answers even when its constraints fail.
fn ch(n: &Network, w: &Wallet, i: [&Note; 2], v: u64, ex: i64, e: E, tp: u8) -> Host {
    let a = w.addr(&n.p.sy, 0);
    let mut h = n.host(w, i, [(&a, v), (&a, 0)], 1, ex, e, tp);
    (h.honest, h.key) = (false, w.key.clone());
    h
}

/// The sorted nonzero values of the unspent notes of the first two addresses of w.
fn vals(n: &Network, w: &Wallet) -> Vec<u64> {
    let mut v: Vec<_> = n.scan(w).iter().map(|x| x.v).filter(|x| *x > 0).collect();
    v.sort();
    v
}

/// Ok if the values a equal b; otherwise prints a.
fn eqv_(a: Vec<u64>, b: &[u64]) -> R<()> {
    if a == b {
        Ok(())
    } else {
        println!("{:?}", a);
        Err("scan")
    }
}

/// Ledger tests: dropouts, prefix heights, retries, replay, and a posting for a smaller live set. With own,
/// also restore from the seed, bundles with edges, a ring, the pool balance and expiry of prefixes.
fn ledger(mut n: Network, own: bool) {
    let n = &mut n;
    // Three wallets, and a deposit to the first.
    let ((a, aa), (_, ba), (c, ca)) = (wl_(n, 1), wl_(n, 2), wl_(n, 3));
    let x = fund(n, &aa, &a, [1000, 1 << 50]);
    let h = vec![
        n.host(&a, [&x[0], &n.dm()], [(&ba, 600), (&aa, 390)], 10, 0, N, 0),
        n.host(&a, [&n.dm(), &x[1]], [(&ba, 600), (&aa, (1 << 50) - 605)], 5, 0, N, 0),
    ];
    // Both wallets drop out before opening, so the posting has no live slot and appends nothing.
    let mut g = h.clone();
    g[0].drop = 5;
    g[1].drop = 7;
    let s = n.sess(&mut g, H0);
    let nf = s.cl[0].w(2, 4);
    pos("all dead block has no effect", n.apply(&blk(&s, false)).map(|e| assert!(e.rows.is_empty())));
    // The same slots, made under the older prefix height, are rejected in a session at the new tip.
    att(n, "slot under another anchor height", Defense::None, &|n| go(n, h.clone(), H0));
    // A retry with a higher fee shows the same nullifier, and is posted after the tip has moved.
    let mut h = vec![
        n.host(&a, [&x[0], &n.dm()], [(&ba, 600), (&aa, 380)], 20, 0, N, 0),
        n.host(&a, [&n.dm(), &x[1]], [(&ba, 600), (&aa, (1 << 50) - 605)], 5, 0, N, 0),
    ];
    let s = n.sess(&mut h, H0);
    let bl = blk(&s, false);
    fund(n, &ca, &c, [5, 6]);
    pos(
        "retry with fee bump, same nf, older anchor, static address twice",
        n.apply(&bl).map(|_| assert!(s.cl[0].w(2, 4) == nf)),
    );
    att(n, "replay of the block", Defense::Nf, &|n| n.apply(&bl).map(|_| ()));
    // The same session, proved again with one live slot, verifies.
    let l = [true, false, false, false];
    pos(
        "re-proved for a smaller live set",
        verify(&n.p, &s.block(&l, &s.prove(&l).0), &n.v.an[2].1, &|_, _, _| true).map(|_| ()),
    );
    if !own {
        return;
    }
    // Restore from the seed, then a bundle joined by an edge, with a third slot that exits 500.
    let b = wl_(n, 2).0;
    pos("restore from the seed", eqv_(vals(n, &b), &[600, 600]));
    let (y, z, e) = (n.scan(&b), n.scan(&c), Some((250, [4; 4])));
    let mut h = vec![
        n.host(&b, [&y[0], &n.dm()], [(&ba, 349), (&ba, 0)], 1, 0, [None, e], 0),
        n.host(&c, [&z[0], &z[1]], [(&c.addr(&n.p.sy, 1), 260), (&ca, 0)], 1, 0, [e, None], 0),
        n.host(&b, [&y[1], &n.dm()], [(&ba, 99), (&ba, 0)], 1, 500, N, 0),
    ];
    bundle(&mut h[..2], n.tip().0);
    pos(
        "bundle of two holders, re-spend with a public output",
        go(n, h, H0).and(eqv_(
            [vals(n, &b), vals(n, &c), vec![n.v.acct[&b.vs] as u64]].concat(),
            &[99, 349, 260, 500],
        )),
    );
    // A ring of two slots, each edge carrying value to the other.
    let (y, z, e, f) = (n.scan(&b), n.scan(&c), Some((777, [5; 4])), Some((770, [6; 4])));
    let (y, z) = (y.iter().find(|x| x.v == 99).unwrap(), z.iter().find(|x| x.v == 260).unwrap());
    let mut h = vec![
        n.host(&b, [y, &n.dm()], [(&ba, 105), (&ba, 0)], 1, 0, [e, f], 0),
        n.host(&c, [z, &n.dm()], [(&ca, 252), (&ca, 0)], 1, 0, [f, e], 0),
    ];
    bundle(&mut h, n.tip().0);
    pos("ring of two", go(n, h, H0));
    // The pool equals the sum of the unspent values.
    let t: u64 = [&a, &b, &c].iter().flat_map(|w| vals(n, w)).sum();
    say("pool = unspent value", t as i64 == n.v.pool, format!("{}", t));
    // The old posting, with its nullifiers forgotten, fails because its prefix has left the window.
    att(n, "block outside the anchor window", Defense::None, &|n| {
        n.v.nf.clear();
        n.apply(&bl).map(|_| ())
    })
}

fn supply(mut n: Network, aes_: bool) {
    // Fund the wallet with notes of 1000 and 2000.
    let (w, a) = wl_(&n, 1);
    let x = fund(&mut n, &a, &w, [1000, 2000]);
    let (n, d) = (&n, n.dm());
    let v = |f: &dyn Fn(&mut Note)| {
        let mut y = x[0].clone();
        f(&mut y);
        y
    };
    // False inputs, with P sent as computed, or adjusted so that the zero-sum check passes.
    for p in [false, true] {
        let t = |nm: &str, y: Note, ex, tp| {
            att(n, &format!("{}{}", nm, if p { ", P adjusted" } else { "" }), Defense::None, &|n| {
                let mut h = ch(n, &w, [&y, &d], 0, ex, N, tp);
                h.adjust = p;
                go(n, vec![h], H0)
            })
        };
        t("oversum", v(&|_| ()), 1000, 0);
        t("wrong value", v(&|y| y.v += 1), 1000, 0);
        t("wrong index", v(&|y| y.i += 1), 999, 0);
        t("base row", v(&|y| y.i = 77), 999, 0);
        t("padding row", v(&|y| y.i = 65000), 999, 0);
        t("row 0", v(&|y| y.i = 0), 999, 0);
        if aes_ {
            t("other s", v(&|y| y.s[3] ^= 1), 999, 0);
            t("other k", v(&|y| y.k[3] ^= 1), 999, 0);
            t("wrong S-box cell", v(&|_| ()), 999, 3)
        }
    }
    // Double spends, across postings and within one slot.
    let tw = |n: &mut Network, tp| {
        let h = ch(n, &w, [&x[0], &x[1]], 0, 2999, N, 0);
        go(n, vec![h], H0).unwrap();
        fund(n, &a, &w, [3000, 0]);
        let h = ch(n, &w, [&x[0], &x[1]], 0, 2999, N, tp);
        go(n, vec![h], H0)
    };
    att(n, "double spend across blocks", Defense::Nf, &|n| tw(n, 0));
    att(n, "same row twice in a slot", Defense::Nf, &|n| {
        let h = ch(n, &w, [&x[0], &x[0]], 0, 1999, N, 0);
        go(n, vec![h], H0)
    });
    // Second nullifiers for one record: a V-gate with y=1 at input 0, and a high index bit.
    if aes_ {
        att(n, "second nf by y=1 at x=0", Defense::Vz, &|n| {
            let sy = n.p.sy.clone();
            let nk = sy.addr(&x[0].s, &w.ak, false, &mut rows0()).1;
            let g = |i, tp| {
                let mut r = rows0();
                sy.pi.cone(2, [&nk, &nk, &ib(i), &nk, &nk], &mut r, tp);
                sy.pi.get(3, &r)
            }; // a note whose N has an S-box input 0
            let y = loop {
                if let Some(y) = fund(n, &a, &w, [1000; 2]).into_iter().find(|y| g(y.i, 0) != g(y.i, 1)) {
                    break y;
                }
            };
            let h = ch(n, &w, [&y, &d], 0, 999, N, 0);
            go(n, vec![h], H0).unwrap();
            let h = ch(n, &w, [&y, &n.dm()], 0, 999, N, 1);
            go(n, vec![h], H0)
        });
        att(n, "second nf by a high index bit", Defense::Hi, &|n| tw(n, 4))
    }
    // The aggregator alters a published nullifier or note commitment.
    att(n, "altered nf", Defense::None, &|n| {
        let h = ch(n, &w, [&x[0], &d], 0, 999, N, 0);
        go(n, vec![h], &|r, h, _, _| {
            if r == 11 {
                h[0].cl.pb[2] += ONE
            }
        })
    });
    att(n, "altered y", Defense::None, &|n| {
        let h = ch(n, &w, [&x[0], &d], 0, 999, N, 0);
        go(n, vec![h], &|r, h, _, _| {
            if r == 11 {
                h[0].cl.pb[CY] += ONE
            }
        })
    });
    // Dummy inputs that carry value or hide a real input.
    let dv = Note { v: 500, ..n.dm() };
    att(n, "dummy with value", Defense::Dv, &|n| {
        let h = ch(n, &w, [&dv, &d], 0, 499, N, 0);
        go(n, vec![h], H0)
    });
    att(n, "slack on a real input", Defense::Dz, &|n| {
        let mut h = ch(n, &w, [&dv, &d], 0, 499, N, 0);
        *h.w(ML, ID) = 0;
        go(n, vec![h], H0)
    });
    // The range of outputs: a cell that is not a bit, and an amount above 2^52.
    let (b, e) = (2..65535u16)
        .into_par_iter()
        .map(|b| (b, (999 - exponent(1 ^ km(emb(b), 3)).unwrap() as i128).rem_euclid(u64::MAX as i128)))
        .find_any(|x| x.1 >> 52 == 0)
        .unwrap();
    att(n, "negative output by a non-bit", Defense::Range, &|n| {
        let mut h = ch(n, &w, [&x[0], &d], e as u64, 0, N, 0);
        *h.w(ML, O0 + OW + OB) = b;
        h.put(O0 + OW + OB + 52, &[1 ^ km(emb(b), 3); 4]);
        go(n, vec![h], H0)
    });
    att(n, "negative output, bits kept", Defense::None, &|n| {
        let mut h = ch(n, &w, [&x[0], &d], 1004, 0, N, 0);
        h.val(1, !0 - 5);
        go(n, vec![h], H0)
    });
    // A mask offset, and u altered after alpha, to absorb an imbalance.
    att(n, "mask offset absorbs the imbalance", Defense::Const, &|n| {
        let mut h = ch(n, &w, [&x[0], &d], 0, 2999, N, 0);
        for (j, c) in toc(gp(1000) ^ gp(3000)).iter().enumerate() {
            *h.w(0, n.p.om + j) ^= c
        }
        go(n, vec![h], H0)
    });
    att(n, "u adjusted after alpha", Defense::Col, &|n| {
        let mut h = ch(n, &w, [&x[0], &d], 0, 2999, N, 0);
        h.adjust = true;
        go(n, vec![h], &|r, h, c, m| {
            if r == 55 {
                m[h[0].p.t + 1 + h[0].p.om] += h[0].err * lagf(NP, c.al)[0]
            }
        })
    });
    // A false slot carried through every sumcheck of Sigma.
    att(n, "oversum carried through every sumcheck", Defense::Pcs, &|n| {
        LIE.store(6, Relaxed);
        let h = ch(n, &w, [&x[0], &d], 0, 2999, N, 0);
        let r = go(n, vec![h], H0);
        LIE.store(0, Relaxed);
        r
    });
    // Slots without notes, and the minimum fee.
    att(n, "noteless slot, fee 0", Defense::Amount, &|n| {
        let h = n.host(&w, [&n.dm(), &d], [(&a, 0); 2], 0, 0, N, 0);
        go(n, vec![h], H0)
    });
    att(n, "noteless slot, fee 1", Defense::None, &|n| {
        let h = ch(n, &w, [&n.dm(), &d], 0, 0, N, 0);
        go(n, vec![h], H0)
    });
    // Edges: a zero carry, ends that disagree, half a bundle, and an edge without a partner.
    att(n, "ring with S=0", Defense::Sinv, &|n| {
        let mut h = ch(n, &w, [&n.dm(), &d], 0, 2999, [Some((0, [1; 4])); 2], 0);
        h.put(SI, &[0, 0]);
        go(n, vec![h], H0)
    });
    let ed = |n: &Network, c| {
        let mut h = vec![
            ch(n, &w, [&x[0], &d], 999, 0, [None, Some((c, [1; 4]))], 0),
            ch(n, &w, [&n.dm(), &n.dm()], 0, 999, [Some((1000, [1; 4])), None], 0),
        ];
        bundle(&mut h, n.tip().0);
        h
    };
    att(n, "edge ends with different carries", Defense::Edge, &|n| {
        let h = ed(n, 0);
        go(n, h, &|r, h, _, _| {
            if r == 11 {
                h[1].cl.pb[CT] = h[0].cl.pb[CT + 1]
            }
        })
    });
    att(n, "half of a bundle live", if n.p.dev { Defense::None } else { Defense::Live }, &|n| {
        let mut h = ed(n, 1000);
        h[0].drop = 7;
        let s = n.sess(&mut h, H0);
        n.apply(&blk(&s, true)).map(|_| ())
    });
    att(n, "in-edge without a partner", Defense::None, &|n| {
        let h = ch(n, &w, [&n.dm(), &d], 0, 999, [Some((1000, [1; 4])), None], 0);
        go(n, vec![h], H0)
    });
    // A mask chosen for a guessed record challenge chi.
    att(n, "mask M'' chosen for a guessed chi", Defense::Chi, &|n| {
        let mut h = n.deposit([(&a, 0); 2]);
        let (m, c) = (h.get(O0 + OM, NY), (7..7 + NE as u64).collect::<Vec<_>>());
        h.put(O0 + OM, &rowy(&m, gp(2999) ^ 1, &[0; NA], &c));
        let y = Note { v: 2999, i: n.tb.len(), k: nkey(&a.ck, &h.cl.pre.hd[..HL]), ..x[0].clone() };
        go(n, vec![h], H0).unwrap();
        let h = ch(n, &w, [&y, &d], 0, 2998, N, 0);
        go(n, vec![h], H0)
    });
    // A note commitment of another batch copied as an output.
    att(n, "row of another batch copied as output", Defense::None, &|n| {
        let (h, y) = (ch(n, &w, [&x[0], &d], 999, 0, N, 0), n.tb.real[1]);
        go(n, vec![h], &|r, h, _, _| {
            if r == 11 {
                for j in 0..NY {
                    h[0].cl.pb[CY + j] = k(y[Y0 + j])
                }
            }
        })
    });
    // A record invented in the aggregator's table, which the sketch must catch.
    att(n, "invented row in the aggregator's table", Defense::Sketch, &|n| {
        let mut f = n.clone();
        let t = rowy(&[0; NY], gp(1000) ^ gp(2999), &[0; NA], &f.tb.real[0][1..]);
        for j in 0..NY {
            f.tb.real[0][Y0 + j] ^= t[j]
        }
        let mut h = vec![ch(&f, &w, [&v(&|y| y.v = 2999), &d], 0, 2998, N, 0)];
        n.apply(&blk(&f.sess(&mut h, H0), true)).map(|_| ())
    });
    // A record of class 1 spent under class 2.
    att(n, "row of class 1 in class 2", Defense::Class, &|n| {
        n.p.sy = Arc::new(Setup::new(n.p.sy.pi.clone(), 2, 0, false).unwrap());
        let h = ch(n, &w, [&x[0], &d], 0, 999, N, 0);
        go(n, vec![h], H0)
    });
    // A dummy aimed at the victim's nullifier, by a holder of its viewing seed.
    let (t, ta) = wl_(n, 9);
    att(n, "dummy shows the victim's nf (holder of vs)", Defense::Eta, &|n| {
        let (o, nf) = (
            fund(n, &ta, &t, [5, 5]),
            n.p.sy.nf(
                &n.p.sy.addr(&x[0].s, &w.ak, false, &mut rows0()).1,
                &x[0].k,
                x[0].i,
                &n.tb.real[0][1..],
            ),
        );
        let h = ch(
            n,
            &t,
            [
                &v(&|y| {
                    y.v = 0;
                    y.dl = true
                }),
                &o[0],
            ],
            4,
            0,
            N,
            0,
        );
        go(n, vec![h], &|r, h, _, _| {
            if r == 11 {
                for j in 0..4 {
                    h[0].cl.pb[2 + j] = k(nf[j])
                }
            }
        })
    });
    if !aes_ {
        return;
    }
    // Spend authority: the viewing seed without the spending key.
    let hn = |n: &Network| n.host(&w, [&x[0], &x[1]], [(&a, 2999), (&a, 0)], 1, 0, N, 0);
    att(n, "holder of vs with its own ask", Defense::Ak, &|n| {
        let h = ch(n, &Wallet { ask: t.ask.clone(), ..w.clone() }, [&x[0], &d], 0, 999, N, 0);
        go(n, vec![h], H0)
    });
    att(n, "holder of vs with its own ak", Defense::None, &|n| {
        let h = ch(n, &t, [&x[0], &d], 0, 999, N, 0);
        go(n, vec![h], H0)
    });
    // Messages altered before they are committed, or proved different from what was committed.
    for o in 0..6 {
        att(
            n,
            &format!("message {} altered before commitment", o),
            if o == 0 { Defense::Pin } else { Defense::None },
            &|n| {
                let h = hn(n);
                go(n, vec![h], &|r, _, _, m| {
                    if r == 50 + o {
                        m[3] += ONE
                    }
                })
            },
        );
        att(n, &format!("message {} proved differs from committed", o), Defense::None, &|n| {
            let mut s = n.sess(&mut vec![hn(n)], H0);
            s.or[o].m[3][1] += ONE;
            n.apply(&blk(&s, true)).map(|_| ())
        })
    }
    // False claims in the opening of Sigma.
    for l in [1, 2, 3, 4, 5, 8, 12, 16, 20, 24, 28, 32, 36, 48, 52, 56, 60, 64, 68] {
        att(n, &format!("PCS lie {}", l), Defense::None, &|n| {
            LIE.store(l, Relaxed);
            let h = hn(n);
            let r = go(n, vec![h], H0);
            LIE.store(0, Relaxed);
            r
        })
    }
    // A wrong F_J, far from or near the note: the wallet drops out before sending P.
    for q in [3, x[0].i >> 10] {
        att(n, "wrong F_J (far, near): client leaves before P", Defense::None, &|n| {
            let h = hn(n);
            go(n, vec![h], &|r, h, _, m| {
                if r == 40 {
                    m[q] += ONE
                }
                if r == 54 {
                    assert!(h[0].round == 5)
                }
            })
        })
    }
    // The aggregator alters a slot's statement after the session.
    att(n, "aggregator alters a header (payee loses the note)", Defense::Hdr, &|n| {
        let mut b = blk(&n.sess(&mut vec![hn(n)], H0), true);
        b[72] ^= 1;
        n.apply(&b).map(|_| ())
    });
    // One statement digest d twice, a thief under the victim's d, and leaves mixed from two commitments.
    att(n, "same d twice", Defense::None, &|n| {
        let h = hn(n);
        go(n, vec![h.clone(), h], H0)
    });
    att(n, "victim's d, own leaves, victim's nf", Defense::None, &|n| {
        let mut g = vec![hn(n)];
        let c = n.sess(&mut g, H0).cl[0].clone();
        let mut h = ch(n, &t, [&n.dm(), &d], 0, 0, N, 0);
        h.cl = c.clone();
        go(n, vec![h], &|r, h, _, _| {
            if r == 11 {
                h[0].cl.pb[2..10].copy_from_slice(&c.pb[2..10])
            }
        })
    });
    for q in [1, 15] {
        att(n, "leaves mixed from two commitments under one d", Defense::None, &|n| {
            let (h, mut g) = (hn(n), hn(n));
            g.cl = h.cl.clone();
            *MIX.lock().unwrap() = Some(g.commit()[..q << 10].to_vec());
            let mut s = n.sess(&mut vec![h], H0);
            g.round = 7;
            let c = g.cols(&s.co).unwrap();
            let m = LN * s.co.pos.iter().filter(|&&y| y < q << 10).count();
            s.cols[0].as_mut().unwrap()[..m].copy_from_slice(&c[..m]);
            n.apply(&blk(&s, true)).map(|_| ())
        })
    }
    // A deposit redirected under the victim's statement digest.
    att(n, "public input redirected under the victim's d", Defense::Sig, &|n| {
        let c = n.sess(&mut vec![n.deposit([(&a, 7); 2])], H0).cl[0].clone();
        let mut h = n.deposit([(&ta, 7); 2]);
        (h.cl, h.honest) = (c, false);
        go(n, vec![h], H0)
    });
    // Edges: forked sessions must not reveal the carry, nor let the aggregator replace a neighbor.
    let pj = |n: &Network| {
        let e = Some((999, rng().d()));
        let mut h = vec![
            n.host(&w, [&x[0], &d], [(&a, 0); 2], 1, 0, [None, e], 0),
            n.host(&w, [&x[1], &n.dm()], [(&a, 2998), (&a, 0)], 1, 0, [e, None], 0),
        ];
        bundle(&mut h, n.tip().0);
        h
    };
    let fork = |h: &mut Host, o: &Host, s| {
        let mut c = Challenges::default();
        c.next(&h.p, 0, &[s; 4]);
        h.round = 1;
        let mut o = o.clone();
        o.round = 1;
        let mut c2 = Challenges::default();
        c2.next(&h.p, 0, &[3 - s; 4]);
        h.tags(&c, [o.mac(&c2, 1, 1), o.mac(&c2, 0, 0)]).map(|_| c.ex[0]).ok_or("T withheld")
    };
    att(n, "forked registers read the carry", Defense::Mac, &|n| {
        let h = pj(n);
        let (mut p, mut q) = (h[0].clone(), h[1].clone());
        let e = fork(&mut p, &h[1], 1)? + fork(&mut q, &h[0], 2)?;
        assert!((p.cl.pb[CT + 1] + q.cl.pb[CT]) * e.inv() == k(gp(999)));
        Ok(())
    });
    att(n, "aggregator replaces the neighbor", Defense::Mac, &|n| {
        let mut h = pj(n);
        let mut q = h[1].clone();
        let nu = fork(&mut q, &h[0], 2).map_or(Z, |e| q.cl.pb[CT] + e * gp(999));
        h[1] = ch(n, &t, [&n.dm(), &n.dm()], 998, 0, [Some((999, [0; 4])), None], 0);
        h[1].put(SI + 12, &[nu.0, nu.1]);
        h[1].cl = q.cl;
        go(n, h, H0)
    });
    // The wallet refuses repeated rounds, t+1 query points, and alpha at an interpolation point.
    let mut g = vec![hn(n)];
    let s = n.sess(&mut g, H0);
    let mut c = s.co.clone();
    let mut h = g[0].clone();
    let r1 = h.line(&c).is_none() && h.cols(&c).is_none() && h.tags(&c, [[0; 4]; 2]).is_none();
    h.round = 7;
    c.pos.push(5);
    let r2 = h.cols(&c).is_none();
    h.round = 6;
    c.al = k(emb(3));
    say("client refuses repeats, t+1 columns, alpha in K", r1 && r2 && h.line(&c).is_none(), "".into());
    // One-bit flips, truncation and extension of a posting.
    let b = blk(&s, true);
    let bad = (0..3000u64)
        .into_par_iter()
        .filter(|&i| {
            let mut b = b.clone();
            let q = if i < 800 {
                i as usize * 8 + i as usize % 8
            } else {
                Xof::new("f", &[i; 4]).u() as usize % (8 * b.len())
            };
            b[q / 8] ^= 1 << q % 8;
            n.v.clone().block(&n.p, &b).is_ok()
        })
        .count();
    say(
        "3000 one-bit flips, truncation, extension",
        bad == 0
            && n.v.clone().block(&n.p, &b[..b.len() - 1]).is_err()
            && n.v.clone().block(&n.p, &[&b[..], &[0]].concat()).is_err()
            && n.v.clone().block(&n.p, &b).is_ok(),
        format!("{} B", b.len()),
    );
    // The nullifier does not depend on the shape of the folds.
    let mut m = n.clone();
    m.p = Params::new(&n.p.sy, false, 2, 17, 14, 16, true);
    let mut h = hn(&m);
    h.round = 1;
    h.tags(&s.co, [[0; 4]; 2]);
    say("nf independent of the fold layout", h.cl.w(2, 8) == s.cl[0].w(2, 8), "".into());
    // The known leak after a reorganization: two records at one position are linked.
    let (nk, mut m) = (n.p.sy.addr(&x[0].s, &w.ak, false, &mut rows0()).1, [n.clone(), n.clone()]);
    let f: Vec<_> = m
        .iter_mut()
        .map(|m| {
            let y = fund(m, &a, &w, [1, 1]);
            let e = m.tb.real[2];
            (m.p.sy.nf(&nk, &y[0].k, y[0].i, &e[1..])[0], km(y[0].i as u64, e[1]))
        })
        .collect();
    say(
        "known leak: reorg below finality links two rows at one i",
        f[0].0 ^ f[1].0 == f[0].1 ^ f[1].1,
        "".into(),
    );
    // Two equal payments, and an output with junk address and mask that its payee does not credit.
    let mut m = n.clone();
    let mut h = m.deposit([(&a, 9); 2]);
    let q = h.get(O0 + OM, NY);
    h.put(O0 + OW + OM, &q);
    h.cl.pre.hd.copy_within(..HL, HL);
    bundle(std::slice::from_mut(&mut h), m.tip().0);
    let mut j = m.deposit([(&a, 3); 2]);
    j.put(O0, &[5]);
    j.put(O0 + OW + OM + 4, &[5]);
    go(&mut m, vec![h, j], H0).unwrap();
    let y = m.scan(&w);
    let h = m.host(&w, [&y[2], &y[3]], [(&a, 0); 2], 1, 17, N, 0);
    pos(
        "two equal payments both spendable; junk a'', M'' not credited",
        eqv_(vals(&m, &w), &[9, 9, 1000, 2000]).and(go(&mut m, vec![h], H0)),
    );
    rank(&g[0], &s)
}

/// Checks Lemma 9 by ranks. With the challenges, fold messages, z and u fixed, the view (P and opened
/// columns) is affine over F in the blinding coefficients and masks, has full rank for t and t+1
/// columns, and falls short for t+2 columns, or when one blinding coefficient or mask is removed.
fn rank(h: &Host, s: &Session) {
    // Two extra query points, and the first mask column o.
    let (p, mut co, t) = (&h.p, s.co.clone(), tb());
    let la = lagf(M + 1, co.al);
    co.pos.extend([11, 12]);
    let o = p.t + 1 + p.om;
    // The view after adding c to cell (l, j), and to row 0 for the first eight mask columns, with g
    // corrected so that u is unchanged: P as cells, then the columns at t+2 points.
    let view = |d: &[(usize, usize, u16)]| {
        let mut h = h.clone();
        (h.round, h.extra) = (5, 2);
        h.m.truncate(58);
        for &(l, j, c) in d {
            for l in [l, 0].into_iter().take(1 + (j >= o && j < o + 8) as usize) {
                *h.c(l, j) ^= c;
                let e = la[l] * la[M].inv() * emb(c);
                for (i, y) in [toc(e.0), toc(e.1)].concat().iter().enumerate() {
                    *h.c(M + i, j) ^= y
                }
            }
        }
        let mut v: Vec<u16> =
            h.quick(&co, &s.fj).unwrap().iter().flat_map(|x| [toc(x.0), toc(x.1)].concat()).collect();
        assert!(h.line(&co).unwrap() == s.or[5].m[0]);
        v.extend(h.cols(&co).unwrap());
        v
    };
    // The variables: every row of the blinding and mask columns, and the view at zero change.
    let (vs, b): (Vec<_>, _) = (
        (0..=p.t)
            .chain(o..p.k)
            .flat_map(|j| ((j >= o && j < o + 8) as usize..M).map(move |l| (l, j, 1)))
            .collect(),
        view(&[]),
    );
    let w = (b.len() + 31) / 32;
    // The change of the view for each variable.
    let a: Vec<Vec<V>> = vs
        .par_iter()
        .map(|v| {
            let mut r = vz(w);
            for (i, (x, y)) in view(&[*v]).iter().zip(&b).enumerate() {
                hs(&mut r)[i] = x ^ y
            }
            r
        })
        .collect();
    // Affinity: a random combination of changes gives the combined change.
    let mut x = rng();
    let cs: Vec<_> = vs.iter().map(|v| (v.0, v.1, x.u() as u16)).collect();
    let mut z = vz(w);
    for (r, c) in a.iter().zip(&cs) {
        for i in 0..w {
            z[i] = vm(z[i], r[i], t.c(c.2))
        }
    }
    let af = view(&cs).iter().zip(&b).zip(hs(&mut z)).all(|((x, y), z)| x ^ y == *z);
    // Rank of the changes on P and nc columns, with variable sk removed.
    let rk = |nc: usize, sk: usize| {
        let mut a = a.clone();
        if sk < a.len() {
            a.remove(sk);
        }
        let mut r = 0;
        for c in 0..8 * NP + nc * LN {
            if let Some(q) = (r..a.len()).find(|&q| hs(&mut a[q])[c] != 0) {
                a.swap(r, q);
                let (u, v) = a.split_at_mut(r + 1);
                let i = t.i(hs(&mut u[r])[c]);
                let u = &u[r];
                v.par_iter_mut().for_each(|y| {
                    let f = t.c(t.m(i, hs(y)[c]));
                    for j in c / 32..w {
                        y[j] = vm(y[j], u[j], f)
                    }
                });
                r += 1
            }
        }
        r
    };
    // Expected full ranks, and the five ranks that are tested.
    let e = |nc| 8 * NP - 16 + M * nc;
    let r = [rk(p.t, !0), rk(p.t + 1, !0), rk(p.t + 2, !0), rk(p.t + 1, 3), rk(p.t, a.len() - 1)];
    say(
        "ZK rank: affine; t, t+1 full; t+2, -zone, -mask short",
        af && r[0] == e(p.t) && r[1] == e(p.t + 1) && r[2] < e(p.t + 2) && r[3] < e(p.t + 1) && r[4] < e(p.t),
        format!("{:?} of {:?}", r, [e(p.t), e(p.t + 1), e(p.t + 2)]),
    )
}

/// Tests of the device's proof of Section H, under parameters that carry it: the device signs only what
/// it is shown and confirms, retries on its token, and its proof binds the spend to its key.
fn dev(mut n: Network) {
    // Parameters with the device, two wallets, and a deposit of 1000 and 2000 to the first.
    n.p = Params::new(&n.p.sy, true, 2, 16, 14, 16, true);
    let ((w, a), (t, ta)) = (wl_(&n, 21), wl_(&n, 22));
    let x = fund(&mut n, &a, &w, [1000, 2000]);
    let (n, d) = (&n, n.dm());
    let hn = |n: &Network, v: u64| n.host(&w, [&x[0], &d], [(&ta, v), (&a, 899 - v)], 1, 100, N, 0);
    // Runs a session in which the first own slots hold no key, and the device signs at hook 12. It
    // confirms only a payment of 300 to ta with fees of 1. With mine, the session is posted.
    let run = |n: &mut Network,
               mut h: Vec<Host>,
               own: usize,
               tok: Option<(Dg, u32)>,
               f: &dyn Fn(&mut Vec<Intent>),
               mine| {
        let (c, r) = (h.len(), std::sync::Mutex::new(Err("")));
        let mut it = h[..own].iter().map(|h| h.it.clone()).collect();
        f(&mut it);
        for h in &mut h[..own] {
            h.key = authority::keyless(&mut rng());
            h.honest = false
        }
        let s = n.sess(&mut h, &|q, h, co, _| {
            if q == 12 {
                let mut b: Vec<_> = h[..c].iter().map(|h| h.cl.clone()).collect();
                *r.lock().unwrap() = device(&w, &n.p, n.tip().0, &co.st, &mut b, &it, tok, &|s, q| {
                    s == [(ta.a.clone(), 300)] && q[0].msg == w.vs && q.iter().all(|q| q.fee == 1)
                });
                for i in 0..c {
                    h[i].cl = b[i].clone()
                }
            }
        });
        let r = *r.lock().unwrap();
        if mine {
            n.apply(&blk(&s, true)).map_err(|e| r.err().unwrap_or(e))?;
        }
        Ok(r.unwrap_or_default())
    };
    // A confirmed spend, and a retry on its token.
    let tk = run(&mut n.clone(), vec![hn(n, 300)], 1, None, &|_| (), false).ok();
    pos("device: confirmed spend", run(&mut n.clone(), vec![hn(n, 300)], 1, None, &|_| (), true).map(|_| ()));
    pos(
        "device: retry on the token",
        run(&mut n.clone(), vec![hn(n, 300)], 1, tk, &|_| (), true).map(|_| ()),
    );
    // An attack: hosts from f, intents altered by g, optionally with a token from an earlier run.
    let u = |nm: &str, m, tk, own, f: &dyn Fn(&mut Network) -> Vec<Host>, g: &dyn Fn(&mut Vec<Intent>)| {
        att(n, nm, m, &|n| {
            let tk =
                if tk { run(&mut n.clone(), vec![hn(n, 300)], 1, None, &|_| (), false).ok() } else { None };
            let h = f(n);
            run(n, h, own, tk, g, true).map(|_| ())
        })
    };
    // Spends that differ from what the device was shown or confirmed.
    u("device: other amount", Defense::None, false, 1, &|n| vec![hn(n, 400)], &|_| ());
    u("device: shown intent differs from c_I", Defense::None, false, 1, &|n| vec![hn(n, 400)], &|i| {
        i[0].out[0].1 = 300
    });
    u(
        "device: change redirected in the witness",
        Defense::None,
        false,
        1,
        &|n| {
            let mut h = hn(n, 300);
            h.put(O0 + OW, &ta.a);
            vec![h]
        },
        &|_| (),
    );
    u(
        "device: change hidden at index 1",
        Defense::None,
        false,
        1,
        &|n| vec![n.host(&w, [&x[0], &d], [(&ta, 300), (&w.addr(&n.p.sy, 1), 599)], 1, 100, N, 0)],
        &|_| (),
    );
    u("device: token, other amount", Defense::None, true, 1, &|n| vec![hn(n, 400)], &|_| ());
    u(
        "device: token, other input",
        Defense::None,
        true,
        1,
        &|n| vec![n.host(&w, [&x[1], &d], [(&ta, 300), (&a, 599)], 1, 100, N, 0)],
        &|_| (),
    );
    u(
        "device: token, other msg",
        Defense::Tok,
        true,
        1,
        &|n| {
            let mut h = vec![hn(n, 300)];
            h[0].cl.pre.msg = t.vs;
            bundle(&mut h, n.tip().0);
            h
        },
        &|_| (),
    );
    u(
        "device: token, public output moved into the fee",
        Defense::Tok,
        true,
        1,
        &|n| vec![n.host(&w, [&x[0], &d], [(&ta, 300), (&a, 599)], 100, 1, N, 0)],
        &|_| (),
    );
    u(
        "device: token expired",
        Defense::None,
        true,
        1,
        &|n| {
            for _ in 0..9 {
                fund(n, &ta, &t, [1, 1]);
            }
            vec![hn(n, 300)]
        },
        &|_| (),
    );
    // A bundle of two slots joined by an edge, the second of wallet q paying address o.
    let sb = |n: &Network, q: &Wallet, o: &Address| {
        let e = Some((500, [8; 4]));
        let mut h = vec![
            n.host(&w, [&x[0], &d], [(&ta, 300), (&a, 99)], 1, 100, [None, e], 0),
            n.host(q, [&n.dm(), &n.dm()], [(o, 499), (o, 0)], 1, 0, [e, None], 0),
        ];
        bundle(&mut h, n.tip().0);
        h
    };
    pos("device: own bundle of two", run(&mut n.clone(), sb(n, &w, &a), 2, None, &|_| (), true).map(|_| ()));
    u("device: host replaces the sibling slot", Defense::Own, false, 1, &|n| sb(n, &t, &ta), &|_| ());
    // The host spends without the device, by a keyless proof or another key.
    for q in [authority::keyless(&mut rng()), t.key.clone()] {
        att(n, "host spends with a keyless core, or its own key", Defense::Y, &|n| {
            let mut h = hn(n, 300);
            (h.key, h.honest) = (q.clone(), false);
            go(n, vec![h], H0)
        })
    }
    att(n, "the same, after a dummy input", Defense::Y, &|n| {
        let mut h = n.host(&w, [&d, &x[0]], [(&ta, 300), (&a, 599)], 1, 100, N, 0);
        (h.key, h.honest) = (t.key.clone(), false);
        go(n, vec![h], H0)
    });
    // The device's own checks of a slot: its digest d, the range of an amount, and an edge tag.
    let ask = |nm: &str, h: &mut Vec<Host>, f: &dyn Fn(&mut Clear), e| {
        let (c, it): (_, Vec<_>) = (h.len(), h.iter().map(|h| h.it.clone()).collect());
        let s = n.sess(h, H0);
        let mut b = s.cl[..c].to_vec();
        f(&mut b[0]);
        let r = device(&w, &n.p, n.tip().0, &s.co.st, &mut b, &it, None, &|_, _| true).map(|_| ());
        say(nm, r == Err(e), format!("{:?}", r))
    };
    ask("device: d of another statement", &mut vec![hn(n, 300)], &|c| c.pre.fee += 1, "d");
    ask("device: edge tag altered", &mut sb(n, &w, &a), &|c| c.pb[CT + 1] += ONE, "tag");
    let mut h = vec![hn(n, 300)];
    h[0].it.r = [1; 4];
    ask("device: intent under other randomness", &mut h, &|_| (), "d");
    let big = n.host(&w, [&x[0], &d], [(&ta, 1 << 52), (&a, 0)], 1, 100, N, 0);
    ask("device: amount of 2^52", &mut vec![big], &|_| (), "row");
    // Replayed proofs, a different copy of ak, and a proof made after the imbalance is known.
    att(n, "core of another session replayed", Defense::Sig, &|n| {
        let h = hn(n, 300);
        let (c, mut g) = (n.sess(&mut vec![h.clone()], H0).cl[0].na.clone(), h.clone());
        g.put(O0 + OW, &ta.a);
        g.honest = false;
        go(n, vec![g], &|r, h, _, _| {
            if r == 12 {
                h[0].cl.na = c.clone()
            }
        })
    });
    att(n, "ak copy differs from the bound ak", Defense::Ak, &|n| {
        let mut h = hn(n, 300);
        for i in 0..AK {
            *h.w(ML, SI + 36 + i) = t.ak[i]
        }
        (h.key, h.honest) = (t.key.clone(), false);
        go(n, vec![h], H0)
    });
    att(n, "late core cancels an imbalance", Defense::Late, &|n| {
        let mut h = vec![ch(n, &w, [&x[0], &d], 0, 2999, N, 0)];
        let mut s = n.sess(&mut h, &|r, h, c, f| {
            if r == 40 {
                let mut g = h[0].clone();
                g.quick(c, f);
                let m = amsg(&c.st, &[g.cl], 0);
                h[0].cl.na = authority::sign(&w.key, &m, g.it.gam + g.err * c.cm[CT + 2].inv());
                h[0].cl.cf = authority::check(&h[0].cl.na, &m).unwrap()
            }
        });
        s.cl[0] = h[0].cl.clone();
        n.apply(&blk(&s, true)).map(|_| ())
    });
    // The device's proof alone: a known answer, the residue, a wrong key, and bit flips.
    let (m, g) = ([3; 4], L(5, 6));
    let c = authority::sign(&w.key, &m, g);
    let rs = |c: &[u8], a: &[u16]| {
        authority::check(c, &m).map(|f| (0..32).fold(f[32], |s, i| s + f[i] * emb(a[i])))
    };
    say(
        "device proof: FIPS-197 C.1, residue, wrong key, 2000 flips",
        authority::kat()
            && rs(&c, &w.ak) == Some(g)
            && rs(&c, &t.ak) != Some(g)
            && (0..2000).into_par_iter().all(|i| {
                let mut c = c.clone();
                c[i * 3001 % authority::CORE] ^= 1 << i % 8;
                rs(&c, &w.ak).is_none()
            }),
        format!("{} B", c.len()),
    );
    say(
        "device proof: one S-box wrong, at each place",
        (0..200).into_par_iter().all(|i| {
            let f = authority::faulty(&w.key, i);
            rs(&authority::sign(&f, &m, g), &f.ka.iter().map(|x| *x as u16).collect::<Vec<_>>()) != Some(g)
        }),
        "".into(),
    );
    let bent = (1..=55).all(|e| {
        authority::BEND.store(e, Relaxed);
        authority::check(&authority::sign(&w.key, &m, g), &m).is_none()
    });
    authority::BEND.store(0, Relaxed);
    say("device proof: a correction altered by the prover", bent, "".into());
    // With the hidden leaves of a proof under another key kept, the last check value is set to give
    // the residue g for w's key, and the second counter is ground again.
    att(n, "device proof: check value chosen after Delta", Defense::Delta, &|_| {
        let (mut c, o) = (authority::sign(&t.key, &m, g), 32 + 8 * (29 * 15 - 4) + 32);
        for (i, x) in bytes(&[rs(&c, &w.ak).unwrap() + g]).iter().enumerate() {
            c[o + i] ^= x
        }
        let ok = (0..4096u32).into_par_iter().any(|q| {
            let mut c = c.clone();
            c[o + 35..o + 39].copy_from_slice(&q.to_le_bytes());
            rs(&c, &w.ak) == Some(g)
        });
        ok.then_some(()).ok_or("core")
    })
}

/// Applies f to the cells of program row l of the witness, and runs the gates again with cheat tp.
fn redo(h: &mut Host, l: usize, tp: u8, f: &dyn Fn(&mut [u16])) {
    let mut c: Vec<u16> = (0..TW).map(|j| *h.w(l, j)).collect();
    f(&mut c);
    h.p.sy.clone().pi.run(&mut c, tp);
    for j in 0..TW {
        *h.w(l, j) = c[j]
    }
}

/// Sets the position cells of input s's list 3 from the cells of its index bits, whatever they hold.
fn place(h: &mut Host, s: usize) {
    let mut b = [0; 5];
    for j in 0..10 + h.p.de {
        b[j / 8] ^= tb().m(*h.w(ML, h.p.bit(s, j)), 1 << j % 8)
    }
    redo(h, s * RI + RI - 1, 0, &|c| {
        c[32..37].copy_from_slice(&b);
        c[48..53].copy_from_slice(&b)
    })
}

/// One attack for each remaining constraint of the emitter and the fixed code.
fn fixed(mut n: Network) {
    let ((w, a), (t, _)) = (wl_(&n, 1), wl_(&n, 9));
    let n0 = n.clone();
    let x = fund(&mut n, &a, &w, [1000, 2000]);
    let z = fund(&mut n, &a, &w, [0, 3000]);
    let (n, d) = (&n, n.dm());
    // A second nullifier for a spent note, from an altered run of list 3.
    let again = |nm: &str, m, f: &dyn Fn(&mut Host)| {
        att(n, nm, m, &|n| {
            let h = ch(n, &w, [&x[0], &d], 0, 999, N, 0);
            go(n, vec![h], H0).unwrap();
            let mut h = ch(n, &w, [&x[0], &n.dm()], 0, 999, N, 0);
            f(&mut h);
            go(n, vec![h], H0)
        })
    };
    again("second nf by y=0 at x not 0", Defense::Vp, &|h| redo(h, RI - 1, 5, &|_| ()));
    again("second nf by an altered P-gate cell", Defense::Pg, &|h| *h.w(RI - 1, 64) ^= 1);
    again("second nf by another counter", Defense::Wc, &|h| redo(h, RI - 1, 0, &|c| c[47] ^= 1));
    again("second nf by another position", Defense::Wi, &|h| redo(h, RI - 1, 0, &|c| c[32] ^= 1));
    again("second nf by another nk", Defense::Wn, &|h| redo(h, RI - 1, 0, &|c| c[0] ^= 1));
    // One slot with the witness altered by f.
    let one = |nm: &str, m, u: &Wallet, i: [&Note; 2], ex, f: &dyn Fn(&mut Host)| {
        att(n, nm, m, &|n| {
            let mut h = ch(n, u, i, 0, ex, N, 0);
            f(&mut h);
            go(n, vec![h], H0)
        })
    };
    for (nm, i) in [("s", 0), ("k", 64), ("s of input 2", 32), ("k of input 2", 64 + KL), ("sk", BA + AK)] {
        one(&format!("checked byte differs from the {} used", nm), Defense::Wk, &w, [&x[0], &d], 999, &|h| {
            let b = *h.w(bcell(i).0, bcell(i).1);
            h.by(i, &[b ^ 1])
        })
    }
    let y = Note { s: t.s(0), ..x[0].clone() };
    one("payer spends under the payee's address", Defense::Addr, &t, [&y, &d], 999, &|h| h.put(0, &a.a));
    one("the same on input 2", Defense::Addr, &t, [&d, &y], 999, &|h| h.put(IW, &a.a));
    for q in 0..4 {
        // Partial product q and the later ones are off by the factor gamma^-1000.
        one(
            &format!("negative output by partial product {}", q),
            Defense::Prod,
            &w,
            [&x[0], &d],
            1999,
            &|h| h.put(O0 + OW + OB + 52 + 4 * q, &vec![gp(-1000); 4 - q]),
        )
    }
    one("carry in without an edge", Defense::Edge, &w, [&x[0], &d], 1999, &|h| {
        h.put(SI, &[gp(1000), 1, gp(-1000)])
    });
    one("carry out without an edge", Defense::Edge, &w, [&x[0], &d], 1999, &|h| h.put(SI + 4, &[gp(-1000)]));
    one("wrong value on input 2", Defense::None, &w, [&d, &Note { v: 1001, ..x[0].clone() }], 1000, &|_| ());
    att(n, "two slots with the same imbalance", Defense::None, &|n| {
        let y = fund(n, &a, &w, [1000, 1000]);
        let h = y.iter().map(|y| ch(n, &w, [y, &n.dm()], 0, 1999, N, 0)).collect();
        go(n, h, H0)
    });
    let h = n.host(&w, [&x[0], &d], [(&a, 0); 2], 1, 1000, N, 0);
    let r = go(&mut n.clone(), vec![h], H0);
    say("honest wallet sends no P for a false witness", r == Err("honest client left"), "".into());
    // Every row, public word and word of a record is constrained: one cell or word altered at a time.
    let each = |nm: &str, r: std::ops::Range<usize>, f: &dyn Fn(&mut Host, usize), pb: bool| {
        let ok = r.clone().all(|i| {
            let mut h = ch(n, &w, [&x[0], &d], 0, 999, N, 0);
            f(&mut h, i);
            let k = |r: usize, h: &mut [Host], _: &Challenges, _: &mut Vec<L>| {
                if r == 11 && pb {
                    h[0].cl.pb[i] += ONE
                }
            };
            go(&mut n.clone(), vec![h], &k) == Err("sumcheck slots")
        });
        say(nm, ok, format!("{} places", r.len()))
    };
    each("a gate broken in each program row", 0..ML, &|h, l| *h.w(l, TW - 1) ^= 1, false);
    each("a byte check broken in each program row", 0..ML, &|h, l| *h.w(l, TW + 1) ^= 1, false);
    each("each word of nf and y altered", 2..CT, &|_, _| (), true);
    each("each word of a dummy's y altered", 0..NY, &|h, j| *h.w(ML, IW + IZ + 4 * j) ^= 1, false);
    let (r, m) = (n.tb.row(d.i, n.tb.len()), n.p.sy.mask(&d.k, &mut rows0()));
    each(
        "each word of a dummy's chi altered",
        0..NE,
        &|h, j| {
            let mut c = r[1..=NE].to_vec();
            c[j] ^= 1;
            let y = rowy(&m, 1, &h.get(IW, NA), &c);
            h.put(IW + IC, &c);
            h.put(IW + IZ, &y.iter().zip(&r[Y0..]).map(|(a, b)| a ^ b).collect::<Vec<_>>())
        },
        false,
    );
    att(n, "note of value 0 spent twice, with d = 2", Defense::Dbit, &|n| {
        let h = ch(n, &w, [&x[0], &z[0]], 0, 999, N, 0);
        go(n, vec![h], H0).unwrap();
        let mut h = ch(n, &w, [&x[1], &z[0]], 0, 1999, N, 0);
        *h.w(ML, IW + ID) = 2;
        go(n, vec![h], H0)
    });
    // A dummy whose lowest top bit is the cell 2 looks up a combination of two records.
    let y = Note { i: 2053, ..d.clone() };
    one("dummy at a top index cell that is not a bit", Defense::Bits, &w, [&x[0], &y], 999, &|h| {
        let (e, len) = (emb(2), n.tb.len());
        let row = |i| -> Row {
            let (p, q) = (n.tb.row(i, len), n.tb.row(i + 1024, len));
            std::array::from_fn(|j| p[j] ^ km(e, p[j] ^ q[j]))
        };
        h.nb[1] = (2048..3072).map(row).collect();
        let (r, m) = (row(2053), n.p.sy.mask(&d.k, &mut rows0()));
        let y = rowy(&m, 1, &h.get(IW, NA), &r[1..]);
        h.put(IW + IC, &r[1..=NE]);
        h.put(IW + IZ, &y.iter().zip(&r[Y0..]).map(|(a, b)| a ^ b).collect::<Vec<_>>());
        for l in 0..M {
            *h.w(l, h.p.bit(1, 10)) = 2
        }
        place(h, 1)
    });
    // Sixteen outputs of one batch share a mask, and the first has amount 1. At a point j that is not
    // a digit, the first fold's polynomial gives a combination of them that opens to a large amount.
    let at = |j| lag(0, 16, k(j));
    let (j, v) = (16..1u64 << 20)
        .into_par_iter()
        .map(|j| (j, exponent(1 ^ km(at(j)[0].0, 3)).unwrap_or(!0)))
        .find_first(|x| x.1 >> 52 == 0)
        .unwrap();
    att(&n0, "value from low index cells that are not bits", Defense::Bits, &|n| {
        n.p = Params::new(&n.p.sy, false, 3, 16, 14, 16, true);
        let (i, m) = (n.tb.len(), n.p.sy.mask(&d.k, &mut rows0()));
        let h = (0..8)
            .map(|q| {
                let mut h = n.deposit([(&a, (q == 0) as u64), (&a, 0)]);
                h.put(O0 + OM, &m);
                h.put(O0 + OW + OM, &m);
                h
            })
            .collect();
        go(n, h, H0).unwrap();
        let y = Note { s: w.s(0), k: d.k.clone(), v, i, dl: false };
        let mut h = ch(n, &w, [&y, &n.dm()], 0, v as i64 - 1, N, 0);
        for (b, c) in toc(j).iter().enumerate() {
            *h.w(ML, IB + b) = *c
        }
        place(&mut h, 0);
        go(n, vec![h], &|r, h, _, m| {
            if r == 51 {
                let t = h[0].tt[0][i & 1023..][..16].to_vec();
                for x in 16..31 {
                    let p = dot(&t, &at(x));
                    m[x as usize - 16] += (p + t[0]) * ki(x) + (p + dot(&t, &at(j))) * ki(x ^ j);
                    h[0].m[x as usize - 16] = m[x as usize - 16]
                }
            }
        })
    })
}

/// The validator's rules and the order of the transcript: amounts, flags, accounts, digests,
/// grinding, and the table sum.
fn rules(mut n: Network) {
    let ((w, a), (t, _)) = (wl_(&n, 1), wl_(&n, 9));
    let x = fund(&mut n, &a, &w, [1000, 2000]);
    let z = fund(&mut n, &a, &w, [(1 << 52) - 1000, 0]);
    let (n, d) = (&n, n.dm());
    let is = |nm: &str, r: R<()>, e| say(nm, r == Err(e), format!("{:?}", r));
    // Public amounts.
    let h = ch(n, &w, [&x[0], &z[0]], 0, (1 << 52) - 1, N, 0);
    pos("exit of 2^52 - 1", go(&mut n.clone(), vec![h], H0));
    att(n, "exit of 2^52", Defense::Amount, &|n| {
        let h = ch(n, &w, [&x[1], &z[0]], 999, 1 << 52, N, 0);
        go(n, vec![h], H0)
    });
    att(n, "two exits that sum to the order of gamma", Defense::Amount, &|n| {
        let e = Some((i64::MIN, [1; 4]));
        let mut h = vec![
            ch(n, &w, [&n.dm(), &n.dm()], 0, i64::MAX, [None, e], 0),
            ch(n, &t, [&n.dm(), &n.dm()], 0, i64::MAX - 1, [e, None], 0),
        ];
        bundle(&mut h, n.tip().0);
        go(n, h, H0)
    });
    let fl = |n: &mut Network, f| {
        let mut h = ch(n, &w, [&x[0], &d], 999, 0, N, 0);
        h.cl.pre.fl ^= f;
        h.cl.d = ds(&[h.cl.pre.d0(&n.p, n.tip().0)])[0];
        go(n, vec![h], H0)
    };
    att(n, "public amount flagged and zero", Defense::Amount, &|n| fl(n, 8));
    att(n, "deposit above the account's balance", Defense::Acct, &|n| {
        n.v.acct.insert(MINER, 14);
        let h = n.deposit([(&a, 7); 2]);
        go(n, vec![h], H0)
    });
    // One encoding per posting.
    att(n, "slot 0 does not start a bundle", Defense::Form, &|n| fl(n, 1));
    for b in [16, 32, 64, 128] {
        att(n, &format!("flag byte altered by {}", b), Defense::Form, &|n| {
            let mut p = blk(&n.sess(&mut vec![ch(n, &w, [&x[0], &d], 0, 999, N, 0)], H0), true);
            p[37] ^= b;
            n.apply(&p).map(|_| ())
        })
    }
    att(n, "header names another batch size", Defense::Form, &|n| {
        let (mut h, (ht, len)): (Vec<_>, _) = ((0..4).map(|_| n.deposit([(&a, 1); 2])).collect(), n.tip());
        let hdr = [&ht.to_le_bytes()[..], &[3], &[9; 32]].concat();
        let s = session(&n.p, hdr, &n.v.an[ht as usize].1, &n.tb, len, &mut h, &|_, _| true, H0);
        n.apply(&blk(&s, true)).map(|_| ())
    });
    att(n, "two slots with other notes under one d", Defense::Dup, &|n| {
        let (h, mut g) = (ch(n, &w, [&x[0], &d], 999, 0, N, 0), ch(n, &w, [&x[1], &n.dm()], 1999, 0, N, 0));
        g.cl = h.cl.clone();
        go(n, vec![h, g], H0)
    });
    // A bundle has at most 256 slots: postings of 512 dropped slots, cut at slot q.
    let p = Params::new(&n.p.sy, false, 9, 16, 14, 16, true);
    let cut = |q| {
        let mut b = [&[0; 4][..], &[9], &[0; 32]].concat();
        for i in 0..512 {
            b.push((i == 0 || i == q) as u8);
            b.resize(b.len() + 64 + 32 * p.t, 0)
        }
        verify(&p, &b, &[0; 4], &|_, _, _| true).map(|_| ())
    };
    is("bundle of 257 slots", cut(257), "bundle split");
    is("bundles of 256 slots pass that rule", cut(256), "dup d");
    // The prefix.
    let s = n.sess(&mut vec![ch(n, &w, [&x[0], &d], 0, 999, N, 0)], H0);
    let r = verify(&n.p, &blk(&s, true), &[1; 4], &|_, _, _| true).map(|_| ());
    is("posting under another root", r, "grind");
    for age in [WIN - 1, WIN] {
        let mut m = n.clone();
        for _ in 0..age {
            fund(&mut m, &a, &w, [1, 1]);
        }
        let r = m.apply(&blk(&s, true)).map(|_| ());
        let ok = r == [Ok(()), Err("anchor")][age / WIN];
        say(&format!("prefix {} blocks old", age), ok, format!("{:?}", r))
    }
    // Each input enters its hash, and each challenge depends on its state.
    let (c, h) = (&s.cl, &s.hdr);
    let alt = |f: &dyn Fn(&mut Clear)| {
        let mut c = c.clone();
        f(&mut c[1]);
        c
    };
    let (cd, cf, q) = (alt(&|c| c.d[0] ^= 1), alt(&|c| c.pre.fl ^= 1), Params { t2: 9, ..n.p.clone() });
    let st = |p, c| start(p, h, &[1; 4], c);
    say(
        "hash inputs",
        [st(&q, c), st(&n.p, &cd), st(&n.p, &cf)].iter().all(|x| *x != st(&n.p, c))
            && livest(&[1; 4], &[true, false], &[]) != livest(&[1; 4], &[false, true], &[])
            && pleaf(1, &[]) != pleaf(2, &[])
            && ds(&[[1; 4], [2; 4]])[0] != ds(&[[1; 4], [3; 4]])[0]
            && c[1].pd() != cd[1].pd()
            && amsg(&[1; 4], c, 0) != amsg(&[2; 4], c, 0),
        "".into(),
    );
    let co = [1, 2].map(|x| {
        let mut co = Challenges::default();
        co.pin(&n.p, &[x; 4]);
        (0..6).for_each(|o| co.next(&n.p, o, &[x, o as u64, 0, 0]));
        co
    });
    let ne = |f: &dyn Fn(&Challenges) -> Vec<L>| f(&co[0]).iter().zip(f(&co[1])).all(|(a, b)| *a != b);
    say(
        "challenges depend on the state",
        bytes(&co[0].c) != bytes(&co[1].c)
            && co[0].pos != co[1].pos
            && ne(&|c| c.chi.iter().chain(&c.eta).map(|x| k(*x)).collect())
            && ne(&|c| [&c.ex[..], &c.xr, &c.rho, &c.gt, &c.br[..ML], &c.cm[..CT + 2], &[c.al]].concat())
            && n.p.rows(&[1; 4]) != n.p.rows(&[2; 4]),
        "".into(),
    );
    let mut m = Network::new(n.p.clone(), (1 << 16) - 4);
    let y = fund(&mut m, &a, &w, [5, 6]);
    let b = blk(&m.sess(&mut vec![ch(&m, &w, [&y[0], &y[1]], 0, 10, N, 0)], H0), true);
    let h = (0..4).map(|_| m.deposit([(&a, 1); 2])).collect();
    go(&mut m, h, H0).unwrap();
    pos("older prefix, after the table has outgrown the shape", m.apply(&b).map(|_| ()));
    let h = ch(&m, &w, [&y[0], &y[1]], 0, 10, N, 0);
    is("prefix longer than the shape", go(&mut m, vec![h], H0), "table class too small");
    // Nullifiers chosen after beta, to cancel an imbalance.
    att(n, "nf adjusted after beta", Defense::Pub, &|n| {
        let mut h = vec![ch(n, &w, [&x[0], &d], 0, 2999, N, 0)];
        let mut s = n.sess(&mut h, H0);
        let (u, v, e) = (s.co.cm[2], s.co.cm[3], h[0].err);
        let q = ki(km(u.0, v.1) ^ km(u.1, v.0));
        s.cl[0].pb[2] += k(km(q, km(e.0, v.1) ^ km(e.1, v.0)));
        s.cl[0].pb[3] += k(km(q, km(u.0, e.1) ^ km(u.1, e.0)));
        n.apply(&blk(&s, true)).map(|_| ())
    });
    // An invented record, summed over a false table while the true contraction is posted.
    att(n, "table sum over a false table, true contraction", Defense::Sum, &|n| {
        let mut f = n.clone();
        let t = rowy(&[0; NY], gp(1000) ^ gp(2999), &[0; NA], &f.tb.real[0][1..]);
        for j in 0..NY {
            f.tb.real[0][Y0 + j] ^= t[j]
        }
        let mut s = f.sess(&mut vec![ch(&f, &w, [&Note { v: 2999, ..x[0].clone() }, &d], 0, 2998, N, 0)], H0);
        s.shown = Some(n.tb.top(&n.p, &s.co, n.tb.len()));
        n.apply(&blk(&s, true)).map(|_| ())
    });
    // Each ground challenge in turn is one bit short.
    let lazy = |n: &mut Network, j| {
        LAZY.store(j, Relaxed);
        let h = ch(n, &w, [&x[0], &d], 0, 999, N, 0);
        let r = go(n, vec![h], H0);
        LAZY.store(0, Relaxed);
        r
    };
    let c = (11 + n.p.de + n.p.lg + n.p.lp + n.p.l2 + 1) as i64;
    say(
        "each ground challenge one bit short",
        (1..=c).all(|j| lazy(&mut n.clone(), j) == Err("grind")) && lazy(&mut n.clone(), c + 1).is_ok(),
        format!("{} challenges", c),
    );
    att(n, "query points ground one bit short", Defense::Grind, &|n| lazy(n, 6));
    let dw = Wallet::new(&n.p.sy, 21, true);
    for j in 1..3 {
        att(n, &format!("device proof: challenge {} one bit short", j), Defense::Grind, &|_| {
            LAZY.store(j, Relaxed);
            authority::check(&authority::sign(&dw.key, &[3; 4], ONE), &[3; 4]).map(|_| ()).ok_or("core")
        })
    }
    att(n, "oversum carried to the last evaluation claims", Defense::Eval, &|n| lie(n, &w, &x[0], 7))
}

/// An oversum on note x, with the aggregator's lie l.
fn lie(n: &mut Network, w: &Wallet, x: &Note, l: u32) -> R<()> {
    LIE.store(l, Relaxed);
    let h = ch(n, w, [x, &n.dm()], 0, 2999, N, 0);
    let r = go(n, vec![h], H0);
    LIE.store(0, Relaxed);
    r
}

/// The other forms of a posting: Sigma with one level, all messages in the clear, and the lone form.
fn forms(n: Network) {
    let mut p = [n.p.clone(), n.p.clone(), Params::new(&n.p.sy, false, 0, 16, 14, 16, false)];
    (p[0].l2, p[0].r2, p[0].t2) = (0, 0, 0);
    (p[1].lp, p[1].lr, p[1].tq, p[1].l2, p[1].r2, p[1].t2, p[1].clr) = (0, 0, 0, 0, 0, 0, [true; 6]);
    assert!(p[2].tq == 0);
    for (nm, p) in ["one level", "clear messages", "lone form"].iter().zip(p) {
        println!("-- {}", nm);
        let mut n = Network { p, ..n.clone() };
        let (w, a) = wl_(&n, 1);
        let x = fund(&mut n, &a, &w, [1000, 2000]);
        let (n, d) = (&n, n.dm());
        let b = blk(&n.sess(&mut vec![n.host(&w, [&x[0], &d], [(&a, 9); 2], 1, 981, N, 0)], H0), false);
        pos("spend", n.clone().apply(&b).map(|e| assert!(e.rows.len() == 2)));
        let bad = (0..1000u64).into_par_iter().any(|i| {
            let (mut b, q) = (b.clone(), Xof::new("f", &[i; 4]).u() as usize % (8 * b.len()));
            b[q / 8] ^= 1 << q % 8;
            verify(&n.p, &b, &n.v.an.last().unwrap().1, &|_, _, _| true).is_ok()
        });
        say("1000 one-bit flips", !bad, format!("{} B", b.len()));
        for adjust in [false, true] {
            att(n, if adjust { "oversum, P adjusted" } else { "oversum" }, Defense::None, &|n| {
                let mut h = ch(n, &w, [&x[0], &d], 0, 1000, N, 0);
                h.adjust = adjust;
                go(n, vec![h], H0)
            })
        }
        att(n, "u adjusted after alpha", Defense::Col, &|n| {
            let mut h = ch(n, &w, [&x[0], &d], 0, 2999, N, 0);
            h.adjust = true;
            go(n, vec![h], &|r, h, c, m| {
                if r == 55 {
                    m[h[0].p.t + 1 + h[0].p.om] += h[0].err * lagf(NP, c.al)[0]
                }
            })
        });
        for o in 0..6 {
            att(n, &format!("message {} altered", o), [Defense::Pin, Defense::None][o.min(1)], &|n| {
                let h = ch(n, &w, [&x[0], &d], 0, 999, N, 0);
                go(n, vec![h], &|r, _, _, m| {
                    if r == 50 + o {
                        m[3] += ONE
                    }
                })
            })
        }
        if n.p.tq > 0 {
            att(n, "oversum carried to the evaluation claims", Defense::Eval, &|n| lie(n, &w, &x[0], 6));
            att(n, "oversum carried to the column claims", Defense::Pcs, &|n| lie(n, &w, &x[0], 7))
        }
    }
}

/// Runs all tests, and prints the numbers passed, failed, and run with a defense switched off.
pub fn run() {
    // The AES program against a known answer.
    let g = || aes(AC, 14);
    let id = |_: &mut Setup| ();
    println!("n=4, R=2^16, 128-bit parameters, both PCS levels forced");
    let mut p = g();
    p.wire[0] = (0..64).map(|j| Source::C(if j < 32 { j } else { j % 16 * 17 })).collect();
    let mut r = rows0();
    p.cone(0, [&[0; 32]; 5], &mut r, 0);
    say(
        "FIPS-197 C.3",
        r[0][64..68] == [0x8e, 0xa2, 0xb7, 0xca] && r[0][92..96] == [0x4b, 0x49, 0x60, 0x89],
        format!("{} ops", p.ops.len()),
    );
    // Programs that the syntax check must reject, each with the error named.
    println!("-- ill-formed programs");
    let bad = |nm: &str, error: &str, f: &dyn Fn(&mut Program)| {
        let mut p = g();
        f(&mut p);
        say(nm, p.check() == Err(error), format!("{:?}", p.check()))
    };
    let l = g().ops.len();
    bad("cell read early", "cell read before it is defined", &|p| p.ops[1].c = 500);
    bad("input redefined", "cell defined twice", &|p| p.ops[l - 1].c = 3);
    bad("cell defined twice", "cell defined twice", &|p| p.ops.push(p.ops[l - 1]));
    bad("unset register", "register", &|p| p.ops[l - 1].a = 1530);
    bad("register out of range", "register", &|p| p.ops[0].d = 9999);
    bad("unused operand out of range", "register", &|p| p.ops[0].b = 9999);
    bad("unknown gate", "unknown gate", &|p| p.ops[l - 1].t = 7);
    bad("degree 16 into V", "degree", &|p| {
        let i = p.ops.iter().position(|o| o.t == 5).unwrap();
        p.ops[i].t = 6
    });
    bad("degree 9 into V", "degree", &|p| {
        let (a, c) = (p.ops[l - 1].a, p.ops[l - 1].c);
        p.ops.truncate(l - 1);
        p.ops.extend([(0, 0, 0), (3, a, 0), (6, 0, c)].map(|(t, b, c)| Op { t, d: 0, a: 0, b, c }))
    });
    bad("degree above 17", "degree", &|p| {
        let a = p.ops[l - 1].a;
        for _ in 0..2 {
            p.ops.insert(l - 1, Op { t: 3, a, b: a, d: a, c: 0 })
        }
    });
    bad("N reads s", "cone", &|p| p.wire[RI - 1][0] = Source::I(0, 0));
    bad("N reads a row of M", "cone", &|p| p.wire[RI - 1][0] = Source::R(5, 70));
    bad("M reads the position", "cone", &|p| p.wire[5][40] = Source::I(2, 0));
    bad("nk reads ask", "cone", &|p| p.wire[4][0] = Source::I(3, 0));
    bad("later row", "cone", &|p| p.wire[0][0] = Source::R(1, 70));
    bad("row reads itself", "cone", &|p| p.wire[1][0] = Source::R(1, 70));
    bad("byte past the end of the position", "cone", &|p| p.wire[RI - 1][32] = Source::I(2, 5));
    bad("short wiring", "shape", &|p| {
        p.wire[0].pop();
    });
    bad("list 4 in another row", "shape", &|p| {
        (p.cone[3], p.wire[3]) = (3, p.wire[RI].clone());
        p.exp[0].iter_mut().for_each(|e| e.0 = e.0.min(2))
    });
    bad("N exported from M", "export", &|p| p.exp[3][0] = (5, 70));
    bad("short export", "export", &|p| {
        p.exp[0].pop();
    });
    bad("export outside the row", "export", &|p| p.exp[3][0].1 = TW);
    // Spends a note, then spends it again after f alters it, with cheat tp.
    let ds_ = |n: R<Network>, tp, f: &dyn Fn(&mut Vec<Note>)| {
        let n = &mut n?;
        let (w, a) = wl_(n, 1);
        let mut x = fund(n, &a, &w, [1000, 1000]);
        let h = ch(n, &w, [&x[0], &n.dm()], 0, 999, N, 0);
        go(n, vec![h], H0).unwrap();
        f(&mut x);
        let h = ch(n, &w, [&x[0], &n.dm()], 0, 999, N, tp);
        go(n, vec![h], H0)
    };
    // Programs that pass only with the check forced off.
    let mut p = g();
    p.ops.retain(|o| o.t != 5 || o.c != 64);
    two(
        "free cell in N: double spend [checker]",
        ds_(net(p.clone(), false, id), 2, &|_| ()),
        ds_(net(p, true, id), 2, &|_| ()),
    );
    let mut p = g();
    for j in 0..5 {
        p.wire[RI - 1][32 + j] = Source::I(1, j)
    }
    let lk = |n: R<Network>| {
        let s = &n?.p.sy;
        if s.nf(&[1; 32], &[2; 32], 5, &[7])[0] ^ s.nf(&[1; 32], &[2; 32], 9, &[8])[0] == km(5, 7) ^ km(9, 8)
        {
            Ok(())
        } else {
            Err("")
        }
    };
    two(
        "nf keyed by k: payer links two spends [checker]",
        lk(net(p.clone(), false, id)),
        lk(net(p, true, id)),
    );
    // The AES program: one seed under two setups, then the ledger, supply and device tests.
    println!("-- AES-256");
    att(
        &net(g(), false, id).unwrap(),
        "one seed under two crs: payer solves for nk, ak",
        Defense::Bind,
        &|n| {
            let (s, u, t) = (&n.p.sy, Setup::new(g(), 1, 1, false)?, tb());
            let (w, v) = (Wallet::new(s, 1, false), Wallet::new(&u, 1, false));
            let d: Vec<u16> = w
                .addr(s, 0)
                .a
                .iter()
                .zip(v.addr(&u, 0).a)
                .flat_map(|(a, b)| toc(a ^ b))
                .flat_map(|x| [x & 255, x >> 8])
                .collect();
            let c = 32 + AK;
            let mut m: Vec<Vec<u16>> = (0..8 * NA)
                .map(|i| (0..=c).map(|j| s.r[i][j] ^ u.r[i][j] ^ if j == c { d[i] } else { 0 }).collect())
                .collect();
            for i in 0..c {
                let q = (i..8 * NA).find(|&q| m[q][i] != 0).unwrap();
                m.swap(i, q);
                let (x, y) = (m[i].clone(), t.i(m[i][i]));
                for r in 0..8 * NA {
                    let f = t.m(y, m[r][i]) ^ if r == i { y } else { 0 };
                    for j in 0..=c {
                        m[r][j] ^= t.m(f, x[j])
                    }
                }
            }
            if (0..AK).all(|i| m[32 + i][c] == w.ak[i]) {
                Ok(())
            } else {
                Err("no key")
            }
        },
    );
    ledger(net(g(), false, id).unwrap(), true);
    supply(net(g(), false, id).unwrap(), true);
    dev(net(g(), false, id).unwrap());
    fixed(net(g(), false, id).unwrap());
    rules(net(g(), false, id).unwrap());
    forms(net(g(), false, id).unwrap());
    // Well-formed programs that compute the wrong function.
    let mut ac = AC;
    ac[3] ^= 4;
    let mut z = g();
    z.exp.iter_mut().flatten().for_each(|e| e.1 = 47);
    let mut e = g();
    e.exp.iter_mut().flatten().for_each(|e| e.1 %= 32);
    let mut fc = AC;
    fc[2] = 0x1234;
    for (nm, p, o) in [
        ("one constant wrong", aes(ac, 14), true),
        ("two rounds", aes(AC, 2), true),
        ("F-valued S-box", aes(fc, 14), true),
        ("G = key (solvable)", e.clone(), true),
        ("G constant", z.clone(), false),
    ] {
        println!("-- well-formed G: {}", nm);
        let mut n = net(p, false, id).unwrap();
        if nm.starts_with('F') {
            n.p = Params::new(&n.p.sy, true, 2, 16, 14, 16, true)
        }
        ledger(n.clone(), o);
        supply(n, false)
    }
    // Programs written by the attacker.
    println!("-- G written by the attacker");
    let mut p = g();
    for r in 0..4 {
        p.wire[r][..32].fill(Source::C(1))
    }
    two(
        "a0 ignores s: second nk for one row [R=0]",
        ds_(net(p.clone(), false, id), 0, &|x| x[0].s[0] ^= 1),
        ds_(net(p, false, |s| s.r.iter_mut().for_each(|r| r.fill(0))), 0, &|x| x[0].s[0] ^= 1),
    );
    att(&net(z, false, id).unwrap(), "N constant: twin notes in one batch", Defense::NoI, &|n| {
        if ds_(Ok(n.clone()), 0, &|x| x.swap(0, 1)).is_ok() {
            Err("both spent")
        } else {
            Ok(())
        }
    });
    let mut p = g();
    for (j, b) in bytes(&toc(gp(900))).iter().chain(&[0]).enumerate() {
        p.wire[5][32 + j] = Source::C(*b as u16)
    }
    p.exp[2] = (0..8 * NY).map(|i| (5, 32 + i.min(8))).collect();
    for i in [0, 65000] {
        att(
            &net(p.clone(), false, id).unwrap(),
            "M opens the zero entry (row 0, padding)",
            Defense::Class,
            &|n| {
                let h = ch(
                    n,
                    &wl_(n, 1).0,
                    [&Note { v: 900, i, k: vec![0; KL], dl: false, ..n.dm() }, &n.dm()],
                    0,
                    899,
                    N,
                    0,
                );
                go(n, vec![h], H0)
            },
        )
    }
    // A note of a device account spent as a keyless one, under a program whose G is its key.
    let md = |f: bool, dv| {
        let n = &mut net(e.clone(), false, |s| {
            if f {
                s.r.iter_mut().for_each(|r| r[32 + AK] = 0)
            }
        })?;
        let w = Wallet::new(&n.p.sy, 31, dv);
        let x = fund(n, &w.addr(&n.p.sy, 0), &w, [1000, 0]);
        let h = ch(n, &Wallet { ask: w.ak.clone(), ..w }, [&x[0], &n.dm()], 0, 999, N, 0);
        go(n, vec![h], H0)
    };
    two("device note spent in the hot class [mode column]", md(false, true), md(true, true));
    pos("expected loss: solvable G, hot note taken by the holder of vs", md(false, false));
    dev(net(e, false, id).unwrap());
    // A program whose outputs are not bytes, for s and k to open a synthetic record at any value.
    let mut p = g();
    for (x, r) in [(0, 0), (2, 5)] {
        p.exp[x] = (0..128).map(|i| (r, if i < 64 && i % 2 == 0 { i / 2 } else { 32 })).collect()
    }
    p.exp[1].fill((0, 32));
    // The cells of the byte checks hold (x, x^16), (x, a 16th root of x), or bytes other than x.
    let fv = |n: &mut Network, mode| {
        let (w, e) = (wl_(n, 1).0, n.tb.row(77, 99));
        let a0 = n.p.sy.addr(&[0; 32], &w.ak, false, &mut rows0()).0.a;
        let f = |v, a: &[u64]| rowy(&[0; NY], v, a, &e[1..]);
        let t = rowy(&e[Y0..], gp(1 << 51), &a0, &e[1..]);
        let c: Vec<_> = (0..8)
            .map(|j| {
                let mut a = [0; NA];
                a[j] = 1;
                f(0, &a)
            })
            .collect();
        let mut m: Vec<Vec<u64>> = (8..16).map(|i| c.iter().map(|c| c[i]).chain([t[i]]).collect()).collect();
        for i in 0..8 {
            let q = ki(m[i][i]);
            m[i].iter_mut().for_each(|x| *x = km(*x, q));
            for r in 0..8 {
                if r != i {
                    let (q, u) = (m[r][i], m[i].clone());
                    for j in 0..9 {
                        m[r][j] ^= km(q, u[j])
                    }
                }
            }
        }
        let a: Vec<u64> = (0..NA).map(|i| if i < 8 { m[i][8] } else { 0 }).collect();
        let y = Note {
            s: a[..8].iter().flat_map(|x| toc(*x)).collect(),
            k: f(0, &a).iter().zip(&t).take(8).flat_map(|(x, y)| toc(x ^ y)).collect(),
            v: 1 << 51,
            i: 77,
            dl: false,
        };
        let mut h = ch(n, &w, [&y, &n.dm()], 0, (1 << 51) - 1, N, 0);
        for i in (0..32).chain(64..64 + KL) {
            let (l, j) = bcell(i);
            match mode {
                1 => *h.w(l, j + 1) = (0..12).fold(*h.w(l, j), |y, _| tb().m(y, y)),
                2 => h.by(i, &[0]),
                _ => (),
            }
        }
        go(n, vec![h], H0)
    };
    let n = net(p, false, id).unwrap();
    att(&n, "F-valued s and k open a base row at any value", Defense::Byte, &|n| fv(n, 0));
    att(&n, "the same, with 16th roots beside them", Defense::Byte, &|n| fv(n, 1));
    att(&n, "the same, with other bytes in the byte checks", Defense::Wk, &|n| fv(n, 2));
    // A program whose a_0 is copied from an earlier row: a thief alters the copy to reach the address.
    let mut p = g();
    for r in 1..3 {
        p.wire[r] = (0..NIN).map(|j| Source::R(0, 64 + j % 32)).collect()
    }
    p.exp[0] = (0..128).map(|i| (1 + i / 64, i % 64)).collect();
    att(&net(p, false, id).unwrap(), "payer alters a cell copied between rows", Defense::Wr, &|n| {
        let ((w, a), (t, ta)) = (wl_(n, 1), wl_(n, 9));
        let x = fund(n, &a, &w, [1000, 0]);
        let mut h = ch(n, &t, [&Note { s: t.s(0), ..x[0].clone() }, &n.dm()], 0, 999, N, 0);
        let d: Vec<u16> =
            a.a.iter().zip(&ta.a).flat_map(|(a, b)| toc(a ^ b)).flat_map(|x| [x & 255, x >> 8]).collect();
        for r in 1..3 {
            redo(&mut h, r, 0, &|c| (0..64).for_each(|j| c[j] ^= d[64 * r - 64 + j]))
        }
        h.put(0, &a.a);
        go(n, vec![h], H0)
    });
    let c = unsafe { CT_ };
    println!("passed {} failed {} (with the check off: {})", c[1], c[0], c[2]);
    std::process::exit((c[0] > 0) as i32)
}

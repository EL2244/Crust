//! Traces against the statements and the rules on the state.
use crate::kit::*;
use crate::{tr, Attack, Trace};
use ledger::bundle::Mint;
use ledger::checks::*;
use ledger::net::tag;
use ledger::statement::*;
use ledger::word::*;

fn o() -> Opt {
    Opt::default()
}

fn at(f: impl Fn(&Ch, &[Nt]) -> Outcome + 'static) -> Attack {
    Box::new(f)
}

/// The thief's note 3 is spent at tick t1 on anchor h1, and again at t2 on h2; f edits the second spend.
fn twice(t1: u64, h1: u64, t2: u64, h2: u64, f: impl Fn(&Ch, Tx) -> Tx + 'static) -> Attack {
    at(move |c, n| {
        let c = c.to(t1);
        let c = c.add(&[c.one(n[3], h1, &o())])?.to(t2);
        c.fin(f(&c, c.mk(h2, &[ce(Thief, &[Sp(n[3], 2)])], &o())))
    })
}

fn lift_thrice(c: &Ch, t: Tx) -> Tx {
    c.lift(14, 10, c.lift(10, 6, c.lift(6, 3, t)))
}

/// An old rho again, three epochs later, to make the twin of an output. ed(rho, ground, group, witness).
fn late(groups: fn(&[Nt]) -> Vec<Ce>, q: Opt, ed: impl Fn(W, W, usize, &mut VWit) + Clone + 'static) -> Attack {
    at(move |c, n| {
        let t = c.one(n[3], 3, &o());
        let c = c.add(&[t.clone()])?.to(13);
        let (g, ed) = (c.cm(&n[3]), ed.clone());
        let rho = c.net.h(tag::RHO, &[num(9), g]);
        let r = c.mk(13, &groups(n), &Opt { edit: edit(move |k, w| ed(rho, g, k, w)).edit, ..q.clone() });
        if r.b.pairs.contains(&t.b.pairs[1]) { c.fin(r) } else { Err("no twin".into()) }
    })
}
fn c1(n: &[Nt]) -> Vec<Ce> {
    vec![ce(Thief, &[Sp(n[4], 0), Out(Thief, 10, 0)])]
}
fn c2(n: &[Nt]) -> Vec<Ce> {
    vec![ce(Thief, &[Sp(n[4], 0), Out(Thief, 0, 5)]), ce(Thief, &[Out(Thief, 10, 0)])]
}
fn c3(n: &[Nt]) -> Vec<Ce> {
    vec![ce(Thief, &[Out(Thief, 10, 0), Out(Thief, 0, 5)]), ce(Thief, &[Sp(n[4], 0)])]
}
fn no_ground(w: &mut VWit) {
    w.pos.iter_mut().for_each(|p| p.by_cm = false);
}

/// The victim spends note 0 and pays v to the thief.
fn vt(c: &Ch, n: &[Nt], v: u64, q: &Opt) -> Tx {
    c.one_as(Victim, n[0], 3, q, v)
}

/// The victim signs plan a, and the thief files b.
fn swap(a: impl Fn(&Ch, &[Nt]) -> Tx + 'static, b: impl Fn(&Ch, &[Nt]) -> Tx + 'static) -> Attack {
    at(move |c, n| c.sign(&a(c, n)).fin(b(c, n)))
}

fn fake(n: &[Nt], v: u64) -> Nt {
    Nt { v, ..n[3] }
}

/// A spend of note 3 beside outputs of these values, in full groups.
fn many(c: &Ch, n: &[Nt], values: impl Iterator<Item = u64>) -> Vec<Ce> {
    let acts: Vec<Act> = std::iter::once(Sp(n[3], 0)).chain(values.zip(10..).map(|(v, s)| Out(Thief, v, s))).collect();
    acts.chunks(c.net.p.c).map(|l| ce(Thief, l)).collect()
}

/// Outputs of at most MAX that add up to 2^64.
fn wrap(c: &Ch) -> impl Iterator<Item = u64> {
    let max = c.net.p.max;
    std::iter::repeat_n(max, (u64::MAX / max) as usize).chain([(u64::MAX % max) + 1])
}

pub fn traces() -> Vec<Trace> {
    let out_at = |c: &Ch, g: (W, W)| (c.net.cm(c.kappa(Thief, 0), g.1, 500), g.1);
    let twin_pad = |c: &Ch, n: &[Nt]| {
        let c = c.to(13);
        (c.mk(13, &[ce(Thief, &[Sp(n[3], 0), Out(Victim, 100, 0)])], &Opt { cap: 0, fee: 0, ..o() }), c)
    };
    vec![
        tr("value", "more change", &[LINK], at(|c, n| c.fin(c.one(n[3], 3, &Opt { w: Some(200), ..o() })))),
        tr("value", "total not under the descriptor", &[I_L_S], at(|c, n| c.fin(c.one(n[3], 3, &Opt { w: Some(200), ..o() })))),
        tr("value", "negative output", &[RNG], at(|c, n| c.fin(c.one_as(Thief, n[3], 3, &o(), 50u64.wrapping_neg())))),
        tr("value", "w wraps", &[WMAX], at(|c, n| c.fin(c.one_as(Thief, n[3], 3, &o(), 900)))),
        tr("value", "invented note", &[PATH], at(|c, n| c.fin(c.one(fake(n, 500), 3, &o())))),
        tr("value", "predecessor opened higher", &[LINK], at(|c, n| {
            let q = Opt { w: Some(400), ..edit(|k, w| if k == 1 { w.prev.sigma = 377 }) };
            c.fin(c.mk(3, &[ce(Thief, &[Sp(n[3], 0), Out(Thief, 10, 0)]), ce(Thief, &[Sp(n[4], 0)])], &q))
        })),
        tr("value", "outputs wrap the total", &[COUNT], at(|c, n| c.fin(c.mk(3, &many(c, n, wrap(c)), &o())))),
        tr("value", "vbal out of range", &[VBAL, COUNT], at(|c, n| {
            let (max, half) = (c.net.p.max, 1u64 << 63);
            let mints: Vec<Mint> = (0..half.div_ceil(max)).map(|i| Mint { id: num(100 + i), kappa: ZERO, v: max }).collect();
            let c = c.add_with(&[], &mints)?;
            let outputs = std::iter::repeat_n(max, (half / max) as usize).chain(Some(half % max).filter(|v| *v > 0));
            c.fin(c.mk(3, &many(&c, n, outputs), &Opt { vbal: i64::MAX - 9, ..o() }))
        })),
        tr("value", "cap above w", &[CAPW], at(|c, n| c.fin(c.one(n[3], 3, &Opt { cap: 200, fee: 150, ..o() })))),
        tr("value", "change note larger", &[CM_F], at(|c, n| c.fin(c.one(n[3], 3, &o()).body(|b| b.cm_chg = c.net.cm(c.kappa(Thief, 99), b.head.descriptors[0], 500))))),
        tr("value", "cm on the wire larger", &[G0], at(move |c, n| c.fin(c.one(n[3], 3, &o()).body(|b| b.pairs[1] = out_at(c, b.pairs[1]))))),
        tr("value", "unproved action", &[COUNT], at(move |c, n| {
            let full = many(c, n, std::iter::repeat_n(0, c.net.p.c - 1));
            c.fin(c.mk(3, &full, &o()).body(|b| b.pairs.push(out_at(c, (ZERO, num(5))))))
        })),
        tr("value", "no action, free change", &[COUNT], at(move |c, n| c.fin(c.one(n[3], 3, &o()).body(|b| {
            (b.head.n, b.head.descriptors, b.pairs, b.cm_chg) = (0, vec![], vec![], out_at(c, (ZERO, num(5))).0)
        })))),
        tr("value", "anchor of a dead fork", &[KNOWN], at(|c, _| c.fork().and_then(|(d, x)| c.fin(d.one(x, 3, &o()))))),
        tr("value", "roots not the anchor's", &[ANC], at(|c, _| c.fork().and_then(|(d, x)| c.fin(Tx { anchor: c.anchor(3), ..d.one(x, 3, &o()) })))),
        tr("value", "V not covered", &[COVER_V], at(|c, n| c.fin(Tx { vs: vec![], ..c.one(fake(n, 500), 3, &o()) }))),
        tr("value", "S not covered", &[COVER_S], at(|c, n| c.fin(Tx { ss: vec![], ..vt(c, n, 90, &o()) }))),
        tr("value", "deposit with no input", &[LN_FUND], at(|c, n| c.fin(c.one(n[3], 3, &Opt { vbal: -50, ..o() })))),
        tr("value", "above the pool's counter", &[LN_POOL, PATH], at(|c, n| c.fin(c.one(fake(n, 900), 3, &Opt { vbal: 800, ..o() })))),
        tr("value", "mint out of range", &[MINT], at(|c, _| c.add_with(&[], &[Mint { id: num(5), kappa: num(1), v: c.net.p.max + 1 }]).map(|_| ()))),
        tr("one spend", "lift from a fork", &[LIFT_IN], at(|c, _| c.fork().and_then(|(d, x)| {
            let c = c.to(4);
            c.fin(c.lift(4, 3, d.one(x, 3, &o())))
        }))),
        tr("one spend", "lift under the fork's span", &[LIFT_AN], at(|c, _| c.fork().and_then(|(d, x)| {
            let (c, d) = (c.to(4), d.to(4));
            c.fin(Tx { anchor: c.anchor(4), ..d.lift(4, 3, d.one(x, 3, &o())) })
        }))),
        tr("one spend", "lifted over three epochs", &[AGE], twice(3, 3, 14, 3, lift_thrice)),
        tr("one spend", "lifted, epoch raised", &[XE], twice(3, 3, 14, 3, |c, t| lift_thrice(c, t).body(|b| b.e = 3))),
        tr("one spend", "same epoch", &[P0, P1], twice(3, 3, 4, 4, |_, t| t)),
        tr("one spend", "next epoch", &[P0], twice(4, 3, 10, 8, |_, t| t)),
        tr("one spend", "later epoch first", &[P1], twice(5, 5, 6, 4, |_, t| t)),
        tr("one spend", "expired", &[AGE, KNOWN], twice(3, 3, 13, 3, |_, t| t)),
        tr("one spend", "two epochs back", &[AGE, KNOWN], twice(9, 9, 10, 4, |_, t| t)),
        tr("one spend", "false epoch", &[IDX, XE], twice(3, 3, 6, 4, |_, t| t.body(|b| b.e = 1))),
        tr("one spend", "free tachygrams", &[G0, G1], twice(3, 3, 4, 4, |_, t| t.body(|b| b.pairs = vec![(num(1), num(2))]))),
        tr("one spend", "pair swapped", &[G0, G1], twice(3, 3, 4, 4, |_, t| t.body(|b| b.pairs[0] = (b.pairs[0].1, b.pairs[0].0)))),
        tr("one spend", "nullifiers of another epoch", &[I_AN_E, XE], at(|c, n| {
            let c = c.to(9);
            let c = c.add(&[c.one(n[3], 9, &o())])?;
            let none = c.no_history();
            c.fin(c.mk(10, &[ce(Thief, &[Sp(n[3], 2)])], &edit(move |_, w| (w.e, w.history) = (0, none.clone()))))
        })),
        tr("one spend", "old epoch on a new anchor", &[I_AN_E, AGE], at(|c, n| {
            let c = c.to(13);
            let c = c.add(&[c.one(n[3], 13, &o())])?;
            let none = c.no_history();
            c.fin(c.mk(14, &[ce(Thief, &[Sp(n[3], 2)])], &edit(move |_, w| (w.e, w.history) = (0, none.clone()))).body(|b| b.e = 0))
        })),
        tr("one spend", "one note in two positions", &[NODUP, P0, P1], at(|c, n| c.fin(c.mk(3, &[ce(Thief, &[Sp(n[3], 0), Sp(n[3], 2)])], &o())))),
        tr("one spend", "two bundles in a block", &[P0, P1], at(|c, n| c.add(&[c.one(n[3], 3, &o()), c.mk(3, &[ce(Thief, &[Sp(n[3], 2)])], &o())]).map(|_| ()))),
        tr("one spend", "one pad, two values", &[NODUP, P1], at(|c, n| c.fin(c.mk(3, &[ce(Thief, &[Sp(n[3], 0), Out(Victim, 10, 31)]), ce(Thief, &[Out(Victim, 1, 31)])], &o())))),
        tr("one spend", "rho not from the ground", &[RHO], late(c1, o(), |r, _, _, w| w.rho = r)),
        tr("one spend", "ground not the spend", &[CLR], late(c1, o(), |r, g, _, w| (w.rho, w.ground) = (r, g))),
        tr("one spend", "left owed", &[NEW_OK], late(c1, o(), |r, _, _, w| {
            w.rho = r;
            no_ground(w)
        })),
        tr("one spend", "first group starts none", &[NEW1], late(c1, o(), |r, _, _, w| {
            (w.rho, w.new) = (r, false);
            no_ground(w)
        })),
        tr("one spend", "carried rho changed", &[KEEP], late(c2, o(), |r, _, k, w| if k == 1 { w.rho = r })),
        tr("one spend", "owed rho dropped", &[NEW_OK], late(c3, o(), |r, _, k, w| if k == 0 { w.rho = r } else { w.new = true })),
        tr("one spend", "owed not under the descriptor", &[I_L_OWED], late(c3, o(), |r, _, k, w| if k == 0 { w.rho = r } else { (w.new, w.prev.owed) = (true, false) })),
        tr("one spend", "rho not under the descriptor", &[I_L_RHO], late(c3, o(), |r, _, k, w| if k == 0 { w.rho = r } else { w.prev.rho = w.rho })),
        tr("one spend", "ground not u", &[CLR_U], late(|_| vec![ce(Thief, &[Out(Thief, 10, 0)])], Opt { id: 9, vbal: -20, ..o() }, |r, g, _, w| (w.rho, w.ground) = (r, g))),
        tr("one spend", "pad without rho", &[I_PAD_RHO], at(move |c, n| {
            let (t, c) = twin_pad(c, n);
            if t.b.pairs[1].1 == n[0].psi { c.fin(t) } else { Err("no twin".into()) }
        })),
        tr("one spend", "psi not the pad", &[I_PSI], at(move |c, n| {
            let (t, c) = twin_pad(c, n);
            if t.b.pairs[1].0 == c.cm(&n[0]) { c.fin(t) } else { Err("no twin".into()) }
        })),
        tr("one spend", "bundle with no input", &[HAS_U], at(|c, _| c.fin(c.mk(3, &[ce(Thief, &[Out(Thief, 0, 0)])], &Opt { cap: 0, fee: 0, ..o() })))),
        tr("one spend", "twin change note", &[I_CMF_A], at(|c, n| {
            let t = c.one(n[3], 3, &o());
            let c = c.add(&[t.clone()])?;
            let r = c.one(n[4], 3, &o());
            if r.b.cm_chg == t.b.cm_chg { c.fin(r) } else { Err("no twin".into()) }
        })),
        tr("one spend", "two notes, one mk", &[I_MK_PSI], at(|c, n| {
            let t = c.mk(3, &[ce(Thief, &[Sp(n[3], 0), Out(Victim, 1, 0)])], &o());
            let c = c.add(&[t.clone()])?;
            let twin = Nt { psi: t.b.pairs[1].1, v: 1, ..n[0] };
            let first = |x: Nt| c.mk(4, &[ce(Victim, &[Sp(x, 0)])], &o()).b.pairs[0];
            if first(n[0]) == first(twin) { Ok(()) } else { Err("no twin".into()) }
        })),
        tr("privacy", "nullifier found without nk", &[I_MK_NK], at(|c, n| {
            yes(c.net.nf(c.net.mk(ZERO, c.address(Victim).ak(&c.net), n[0].rcm, n[0].psi), 0) == vt(c, n, 90, &o()).b.pairs[0].0)
        })),
        tr("privacy", "one nullifier in all epochs", &[I_NF_J], at(|c, n| yes(vt(c, n, 90, &o()).b.pairs[0].0 == c.to(13).one_as(Victim, n[0], 13, &o(), 90).b.pairs[0].0))),
        tr("one spend", "block above the room", &[ROOM, COUNT], at(|c, n| c.fin(c.mk(3, &many(c, n, std::iter::repeat_n(0, c.net.p.room as usize)), &o())))),
        tr("one spend", "two anchors in a stamp", &[ONE], at(|c, n| c.add(&[c.one(n[3], 2, &o()), c.one(n[4], 3, &o())]).map(|_| ()))),
        tr("one spend", "twin mint", &[LN_ONCE], at(|c, _| c.add_with(&[], &[Mint { id: num(5), kappa: num(1), v: 9 }; 2]).map(|_| ()))),
        tr("one spend", "identifier twice", &[LN_ONCE], at(|c, _| c.fin(c.mk(3, &[ce(Thief, &[Out(Thief, 10, 40)])], &Opt { vbal: -20, id: 7, ..o() })))),
        tr("authority", "no signature", &[S_SIG], at(|c, n| c.fin(vt(c, n, 90, &o())))),
        tr("authority", "thief's account in S", &[S_OPEN], at(|c, n| {
            let mut t = vt(c, n, 90, &o());
            (t.ss[0].avk, t.ss[0].auth) = (c.address(Thief).avk, c.owner(Thief).quorum.rows(&c.net, &[0]));
            c.fin(t)
        })),
        tr("authority", "keys not under rk", &[I_RK_O], at(|c, n| c.fin(c.one(n[0], 3, &o())))),
        tr("authority", "ak not in pk", &[I_PK_O], at(|c, n| {
            let ak = c.address(Thief).ak(&c.net);
            c.fin(c.one(n[0], 3, &edit(move |_, w| w.pos[0].ak = ak)))
        })),
        tr("authority", "victim beside thief", &[S_OPEN], at(|c, n| c.fin(c.mk(3, &[ce(Thief, &[Sp(n[3], 0), Sp(n[0], 0)])], &o())))),
        tr("authority", "other outputs under the descriptor", &[CELL], at(|c, n| {
            let (t, r) = (vt(c, n, 1, &o()), vt(c, n, 90, &o()));
            let cm_chg = c.net.cm(c.kappa(Victim, 99), t.b.head.descriptors[0], 9);
            let r = r.wit(0, |w| w.prev = t.vs[0].1.prev).body(|b| (b.head.descriptors, b.cm_chg) = (t.b.head.descriptors.clone(), cm_chg));
            c.sign(&t).fin(Tx { ss: t.ss.clone(), ..r })
        })),
        tr("authority", "payee not in alpha", &[I_A], swap(|c, n| c.mk(3, &[ce(Victim, &[Sp(n[0], 0), Out(Victim, 90, 0)])], &o()), |c, n| vt(c, n, 90, &o()))),
        tr("authority", "change key not signed", &[I_F_K], swap(|c, n| vt(c, n, 1, &o()), |c, n| vt(c, n, 1, &Opt { change: Some(Thief), ..o() }))),
        tr("authority", "cap not signed", &[I_F_CAP], swap(|c, n| vt(c, n, 1, &o()), |c, n| vt(c, n, 1, &Opt { cap: 99, fee: 99, ..o() }))),
        tr("authority", "fee above the cap", &[FEE], swap(|c, n| vt(c, n, 1, &o()), |c, n| vt(c, n, 1, &Opt { fee: 99, ..o() }))),
        tr("authority", "memo changed", &[I_M_MEMO], swap(|c, n| vt(c, n, 90, &o()), |c, n| vt(c, n, 90, &Opt { memo: 1, ..o() }))),
        tr("authority", "expiry removed", &[I_M_CTX], swap(|c, n| vt(c, n, 90, &Opt { expiry: 2, ..o() }), |c, n| vt(c, n, 90, &o()))),
        tr("authority", "vbal for change", &[I_M_VBAL, I_F_W], swap(|c, n| vt(c, n, 1, &o()), |c, n| vt(c, n, 1, &Opt { vbal: 90, ..o() }))),
        tr("authority", "withdrawal redirected", &[I_M_LANE], swap(|c, n| vt(c, n, 1, &Opt { vbal: 90, transparent: 1, ..o() }), |c, n| vt(c, n, 1, &Opt { vbal: 90, transparent: 2, ..o() }))),
        tr("authority", "other branch", &[BRANCH], at(|c, n| c.fin(c.one(n[3], 3, &Opt { branch: 2, ..o() })))),
        tr("authority", "foreign nullifier on an output", &[G0], at(|c, n| c.fin(c.one(n[3], 3, &o()).body(|b| b.pairs[1].0 = vt(c, n, 90, &o()).b.pairs[0].0)))),
        tr("authority", "foreign pad on an output", &[G1], at(|c, n| c.fin(c.one(n[3], 3, &o()).body(|b| b.pairs[1].1 = vt(c, n, 90, &o()).b.pairs[1].1)))),
        tr("liveness", "past the expiry", &[EXPIRY], at(|c, n| c.fin(c.one(n[3], 3, &Opt { expiry: 2, ..o() })))),
        tr("liveness", "past e_max", &[X1], at(|c, n| {
            let c = c.to(5);
            c.fin(c.one(n[3], 5, &edit(|_, w| w.e_max = 0)))
        })),
        tr("liveness", "e_max not signed", &[I_L_X], swap(|c, n| vt(c, n, 90, &edit(|_, w| w.e_max = 0)), |c, n| vt(c, n, 90, &o()))),
    ]
}

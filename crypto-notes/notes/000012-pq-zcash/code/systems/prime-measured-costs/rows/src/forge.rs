//! False statements on made-up children, each aimed at one test of a step. Those marked "(flip)" are one flipped value away from failing that test alone.
use crate::signer192::Key;
use crate::{auth::*, circuits::*, gadgets::*, history::*, large::*, small::*, step::Wit, wide::*};

/// bad(why, circuit, roots of the children, witness) must be refused; good(circuit, roots, witness) must pass.
pub fn run(bad: &dyn Fn(&str, &str, &[Dg], &Wit), good: &dyn Fn(&str, &[Dg], &Wit)) {
    let mut g = Rng::new(77);
    let [a, b, x, y, ak, nk, rcm, psi, th, au, tx, m, lo, fin, beta]: [Dg; 15] = std::array::from_fn(|_| g.dg());
    let root = |h: &Hd| if h[0] == 0 { Z } else { hroot(h) };
    let (no, over) = ([0; 24], MAXV + 1);
    let wt = |k: &str, l: Hd, r: Hd, w: Wt| Wt { k: kind(k), l, r, t: tx, ..w };
    let p = |why: &str, k: &str, l: Hd, r: Hd, w: Wt| bad(why, "p", &[root(&l), root(&r)], &wt(k, l, r, w));
    let dn = |d: &[Dg], n: &[u64]| Wt { d: d.to_vec(), n: n.to_vec(), ..Default::default() };
    let li = |y: &[Dg], l: &[Dg], r: &[Dg], w: Wt| Wt { y: [y.to_vec(), vec![]], x: [l.to_vec(), r.to_vec()], ..w };
    let pk = hx("pk", &[&ak, &nk]);
    let cm_of = |rcm: &Dg, pk: &Dg, v: u64, psi: &Dg| hx("cm", &[rcm, pk, &nw(v), psi]);
    let cm = cm_of(&rcm, &pk, 5, &psi);
    let d_of = |rk: &Dg, p: Dg, q: Dg| hx("dg", &[rk, &tx, &sorted(vec![p, q]).concat()]);
    let out = |v: u64| {
        let rk = hx("rk", &[&hx("ou", &[&th, &rcm, &pk, &nw(v)]), &au]);
        d_of(&rk, cm_of(&rcm, &pk, v, &tx), hx("pad", &[&rcm, &pk, &nw(v), &rk]))
    };
    let spend = |ak: &Dg, cm: &Dg, e: u64| {
        let mk = hx("mk", &[&rcm, &nk, cm]);
        d_of(&hx("rk", &[&hx("sp", &[&th, cm]), ak]), hx("nf", &[&mk, &nw(e)]), hx("nf", &[&mk, &nw(e + 1)]))
    };
    // the root f of a fee note of value w with no fee, in epoch 1
    let fee = |w: u64, vb: u64| {
        let fcw = hx("fcw", &[&hx("fm", &[&fmw(w, 0, 1), &hx("fb", &[&pk, &rcm])]), &au]);
        hx("fee", &[&fcw, &Z, &cm_of(&hx("cg", &[&rcm, &nw(1)]), &pk, w, &tx), &nw(vb), &nw(1), &tx])
    };
    let (act, live, stamp) = (
        |net: u64, l: &[Dg]| hd(ACTS, [net, 0, 0], [Z, a, name(ACT, l), Z, Z]),
        |e: u64, cm: Dg| hd(LIVE, [e, 0, 0], [Z, a, cm, Z, Z]),
        |a: Dg, l: &[Dg]| hd(STAMP, [0; 3], [Z, a, name(WD, l), Z, Z]),
    );
    // the target a itself; a path from a word up to a span
    let at = Mem { kind: 1, ch: vec![Z, a, Z], ..Default::default() };
    let span = |v: Dg| {
        let t = Tr::of("ys", DS, vec![v]);
        Mem { ch: vec![Z, Z, t.root()], up: t.path(0), ..Default::default() }
    };
    let pad = |l: &[Dg], n: usize| [l, &vec![Z; n - l.len()]].concat();

    // small steps
    p("value over MAX", "NoteStart", no, no, dn(&[ak, nk, rcm, psi], &[over]));
    p("value over MAX", "OutputAttach", no, no, dn(&[], &[over]));
    p("value over MAX", "SpendAttach", live(1, cm), hd(SECRET, [0, over, 0], [cm, cm, pk, x, Z]), dn(&[], &[]));
    p("spend in the last epoch", "SpendAttach", live(ELAST, cm), hd(SECRET, [0, 5, 0], [cm, cm, pk, x, Z]), dn(&[], &[]));
    for [u, v] in [[Z, x], [x, Z]] {
        let d = d_of(&hx("rk", &[&hx("sp", &[&th, &cm]), &ak]), u, v);
        p("zero nullifier", "SpendRoot", hd(SPH, [5, 0, 0], [u, a, cm, pk, v]), no, li(&[d], &[], &[], dn(&[ak, nk, th], &[])))
    }
    let fw = |w, vb| dn(&[pk, rcm, au], &[w, 0, vb, 1, 1, 0]);
    p("vBal over MAX", "FeeJoin", act(over, &[x]), no, li(&[x, fee(0, over)], &[x], &[], fw(0, over)));
    p("root from nowhere", "FeeJoin", act(5, &[x]), no, li(&[x, y, fee(5, 0)], &[x], &[y], fw(5, 0)));
    p("change from nothing", "FeeStart", no, no, li(&[fee(5, 0)], &[], &[], fw(5, 0)));
    let s = span(empty());
    p(
        "empty anchor",
        "LiftLive",
        hd(LIVE, [1, 0, 0], [Z, empty(), cm, Z, Z]),
        no,
        Wt { up: s.up.clone(), m: vec![s], ..dn(&[], &[]) },
    );
    let leaf = |u: Dg, v: Dg| vec![Mem { ch: vec![u, v, fin], ..Default::default() }];
    for (v, e) in [(10, 1), (20, 1), (15, ELAST)] {
        p("outside the gap or the epochs", "ClearOpen", no, no, Wt { m: leaf(nw(10), nw(20)), ..dn(&[nw(v), lo], &[e]) })
    }
    let hi = shut(&lo, 1, &hx("yl", &[&Z, &x]), &fin);
    p("zero note", "OldLiveOpen", hd(CLEAR, [1, 2, 0], [lo, hi, Z, Z, Z]), no, Wt { m: leaf(Z, x), ..dn(&[], &[]) });
    p(
        "D eats a root (flip)",
        "ActSum",
        act(1, &[x]),
        act(1, &[y]),
        Wt { y: [vec![x], vec![y]], ..li(&[], &[x], &[y], dn(&[], &[])) },
    );
    let (bun, wd) = (hd(BUN, [0; 3], [Z, a, name(ACT, &[x]), Z, Z]), hx("wd", &[&name(ACT, &[x])]));
    good("p", &[root(&bun), Z], &wt("Close", bun, no, li(&[wd], &[], &[], dn(&[], &[]))));
    p("list not canonical", "Close", bun, no, li(&[Z, wd], &[], &[], dn(&[], &[])));
    p("list not canonical", "Close", bun, no, li(&pad(&[wd], 17), &[], &[], dn(&[], &[])));
    p("list not canonical", "Close", bun, no, li(&[wd], &[Z; 17], &[], dn(&[], &[])));
    let h = live(1, cm);
    let w = dn(&h.chunks(4).map(|q| q.try_into().unwrap()).collect::<Vec<_>>(), &[]);
    p("leaf is no Seg", "RangeOpen", hd(RANGE, [0; 3], [Z, Z, hx("rl", &[&h]), Z, Z]), no, w);
    p("two epochs crossed", "LiveCross", h, hd(CLEAR, [1, 3, 0], [lo, hx("ep", &[&a, &nw(3)]), cm, cm, Z]), dn(&[], &[]));
    let w = Wt { m: vec![find(TG, &[cm], &cm)], ..dn(&[lo], &[ELAST + 1]) };
    p("epoch out of range", "LiveOpen", hd(SECRET, [0, 5, 0], [cm, cm, pk, x, Z]), no, w);
    let s = hx("sq", &[&hx("s0", &[&nw(ELAST)]), &x]);
    let (l, r) = (hd(SEG, [ELAST - 1, ELAST, 0], [lo, a, y, Z, Z]), hd(SEG, [ELAST, ELAST + 1, 0], [a, b, s, Z, Z]));
    p("epoch out of range", "ClearJoin", l, r, dn(&[x], &[]));
    let (s0, flip) = (|e| hx("s0", &[&nw(e)]), |v: Dg| [v[0] ^ 1, v[1], v[2], v[3]]);
    for s in [s0(3), flip(s0(2))] {
        let r = hd(SEG, [2, 3, 0], [a, b, hx("sq", &[&s, &x]), Z, Z]);
        p("other chain (flip)", "ClearJoin", hd(SEG, [1, 2, 0], [lo, a, y, Z, Z]), r, dn(&[x], &[]))
    }
    let l = hd(SEG, [2, 3, 0], [a, b, hx("sq", &[&s0(3), &hx("nf", &[&x, &nw(2)])]), Z, Z]);
    p("other chain (flip)", "Bind", l, hd(SECRET, [0, 5, 0], [cm, cm, pk, x, Z]), dn(&[Z], &[]));
    let auths = |l: &[Dg], s: Dg, o: Dg| hd(AUTHS, [0; 3], [Z, Z, name(ACT, l), s, o]);
    p(
        "joined twice",
        "AuthJoin",
        hd(BUN, [0; 3], [Z, a, name(ACT, &[x]), b, Z]),
        auths(&[y], Z, b),
        li(&[x, y], &[x], &[y], dn(&[], &[])),
    );
    let w = Wt { m: vec![at.clone()], ..dn(&[rcm, pk, th, au, rcm, pk, th, au, pk, rcm, au], &[over, 1, 0, 0, 0, 1, 1, 0]) };
    p("value over MAX", "PayAct", act(over + 1, &[x]), no, li(&[x, out(over), out(1), fee(0, 0)], &[x], &[], w));
    // cells: an output, or spends of the note cm
    let (so, ss) = ([au, Z, rcm, pk, tx, Z, th], [ak, nk, rcm, pk, psi, Z, th]);
    let cell = |d: &[[Dg; 7]], n: [u64; 10], m: &[Mem]| Wt { m: [&[at.clone()], m].concat(), ..dn(&d.concat(), &n) };
    p("value over MAX", "Cell", no, no, cell(&[so], [over, 0, 0, 0, 0, 0, 0, 0, 2, 0], &[]));
    p("epoch out of range", "CellS", h, no, cell(&[ss], [5, ELAST + 1, 0, 0, 0, 0, 0, 0, 1, 0], &[]));
    let w = cell(&[ss, ss], [5, 1, 5, 1, 0, 0, 0, 0, 1, 0], &[Mem::default(), find(TG, &[cm], &cm)]);
    p("child in an idle slot", "CellSS", h, h, w);
    let mut w = cell(&[ss], [5, 2, 0, 0, 0, 0, 0, 0, 1, 0], &[find(TG, &[cm], &cm)]);
    w.m[0].ch[1] = hx("st", &[&Z, &nw(3), &name(TG, &[cm])]);
    p("born in another epoch (flip)", "Cell", no, no, w);
    let w = Wt { x: [vec![x], vec![]], ..cell(&[so], [5, 0, 0, 0, 0, 0, 0, 0, 2, 0], &[]) };
    p("thirteenth root dropped (flip)", "CellA", act(0, &[pad(&[x], 12), vec![nw(1)]].concat()), no, w.clone());
    p("list of another kind (flip)", "CellA", hd(ACTS, [0; 3], [Z, a, name(ACT ^ 1, &[x]), Z, Z]), no, w);

    // approvals: n links over the word below, under an account of t of two keys
    let keys = [Key::new(&nw(1)), Key::new(&nw(2))];
    let acct = |t| Acct { m, ..Acct::new(1, t, keys.iter().map(|k| k.vk).collect(), &mut Rng::new(0)) };
    let chain = |avk: &Dg, below: Dg, n: u64| {
        let (mut c, mut links, mut roots) = (below, vec![], vec![]);
        for i in 0..n {
            let l = Link { kind: 0, below: c, x: nw(i), beta };
            let rk = hx("rk", &[&l.x, &hx("ak", &[avk, &beta])]);
            c = hx("c", &[&c, &Z, &rk]);
            links.insert(0, l);
            roots.insert(0, hx("au", &[&rk, &m]))
        }
        (c, links, roots)
    };
    let state = |avk: &Dg, c: &Dg, p1, left| hx("as", &[avk, &m, c, &[p1, left, 0, 0]]);
    let on = |avk: &Dg| hx("on", &[avk, &m]);
    let signed = |t, i: usize, c: Dg| {
        let u = acct(t);
        Sw { c, tx, sig: keys[i].sign(&hx("msg", &[&m, &c, &u.avk])), ..u.wit(i) }
    };
    let av = acct(1).avk;
    let (c, lk, rs) = chain(&av, b, 1);
    let w = |done| li(&rs, &[], &[], dn(&[av, m, c, b, lk[0].x, beta], &[1, 0, 1, done, 0]));
    good("p", &[root(&auths(&[], state(&av, &c, 1, 0), y)), Z], &wt("AuthWalk", auths(&[], state(&av, &c, 1, 0), y), no, w(0)));
    p("walk ends early", "AuthWalk", auths(&[], state(&av, &c, 1, 0), y), no, w(1));
    p("a signer is missing (flip)", "AuthWalk", auths(&[], state(&av, &c, 1, 1), y), no, w(0));
    let (c1, _, r1) = chain(&flip(av), b, 1);
    let w = li(&r1, &[], &[], dn(&[av, m, c1, b, lk[0].x, beta], &[1, 0, 1, 0, 0]));
    p("link of another account (flip)", "AuthWalk", auths(&[], state(&av, &c1, 1, 0), y), no, w);
    bad("17 signers", "sg", &[Z], &signed(17, 0, c0()));
    for (why, t, p1, left) in [("no signer needed", 0, 0, 1), ("one signer too many", 2, 1, 0), ("same seat twice", 2, 2, 1)] {
        let v = acct(t).avk;
        let h = auths(&[], state(&v, &c0(), p1, left), on(&v));
        bad(why, "sg", &[root(&h)], &Sw { on: 1, h, p1, left, ..signed(t, 1, c0()) })
    }
    for (why, pass, low) in
        [("test bits", false, [0, 0]), ("low half of a counter", true, [16, 0]), ("low half of a counter", true, [0, 1 << 14])]
    {
        bad(why, "sg", &[Z], &Sw { sig: keys[0].sign_as(&acct(1).msg(), pass, low), ..acct(1).wit(0) })
    }
    let kw = |h: Hd, old: Vec<Dg>, at, dp| Kw { h, q: [av, m, c], p1: 1, links: lk.clone(), old, at, dp, ..Default::default() };
    let wk = |why: &str, w: Kw| bad(why, "wk", &[root(&w.h)], &w);
    let (s, sub) = (state(&av, &c, 1, 0), |v: Dg| levels(&[v], WALK)[WALK][0]);
    let named = |v: Dg| hd(AUTHS, [0; 3], [Z, Z, hx("list", &[&[ACT, WALK as u64, 0, 0], &sub(v)]), s, y]);
    good("wk", &[root(&named(x))], &kw(named(x), vec![sub(x)], 1, [0, 1]));
    wk("walk ends early", Kw { done: 1, ..kw(auths(&[], s, y), vec![], 0, [0, 0]) });
    wk("other old roots", kw(named(x), vec![sub(y)], 1, [0, 1]));
    wk("graft on a full subtree", kw(named(x), vec![sub(x)], 0, [0, 0]));
    wk("roots from nowhere (flip)", kw(auths(&[], s, y), vec![sub(x)], 1, [0, 1]));
    wk("other state (flip)", kw(auths(&[], flip(s), y), vec![], 0, [0, 0]));

    // the release
    let r = |why: &str, w: Rl| bad(why, "r", &[if w.md == 3 { Z } else { root(&w.s.h) }], &w);
    let idle = |md, h: Hd| Rl { md, s: Sw { h, ..filler() }, ..Default::default() };
    r("empty anchor", Rl { lift: 1, a: span(empty()), ..idle(7, stamp(empty(), &[x])) });
    r("Seg lifted", Rl { lift: 1, a: span(a), ..idle(12, hd(SEG, [1, 2, 0], [lo, a, x, Z, Z])) });
    r("zero word kept", Rl { m: Mem { at: 1, ..find(WD, &[x], &x) }, ..idle(2, stamp(a, &[x])) });
    let (c, lk, rs) = chain(&av, c0(), 1);
    let sig = Sw { links: lk, ..signed(1, 0, c) };
    let join =
        |l: &[Dg], y: &[Dg], s: &Sw| Rl { s: Sw { h: bun, l: l.to_vec(), y: y.to_vec(), ..s.clone() }, ..Default::default() };
    good("r", &[root(&bun)], &join(&[x], &[x, rs[0]], &sig));
    r("root in a hidden chunk (flip)", join(&[pad(&[x], 16), vec![y]].concat(), &[x, y, rs[0]], &sig));
    let (c2, l2, r2) = chain(&acct(2).avk, c0(), 1);
    r("one of two signers", join(&[x], &[x, r2[0]], &Sw { links: l2, ..signed(2, 0, c2) }));
    // one action in the first slot, of kind inp, with value v and epoch e, and no fee
    let pay = |md, h: Hd, inp, d: [Dg; 7], v, e, vb: u64, root: Dg| Rl {
        md,
        lift: 3,
        inp: [inp, 0, 0, 0],
        s: Sw { h, y: vec![root, fee(0, vb), rs[0]], ..sig.clone() },
        a: at.clone(),
        d: [pad(&d, 28), vec![pk, rcm, au]].concat(),
        n: vec![v, e, 0, 0, 0, 0, 0, 0, 0, 0, vb, 1, 1, 0],
        ..Default::default()
    };
    let minus = |v: u64| v.wrapping_neg();
    good("r", &[Z], &pay(3, no, 2, so, 5, 0, minus(5), out(5)));
    good("r", &[root(&h)], &pay(6, h, 4, ss, 5, 0, 5, spend(&ak, &cm, 1)));
    r("epoch out of range", pay(3, no, 2, so, 5, ELAST + 1, minus(5), out(5)));
    r("one unit minted (flip)", pay(3, no, 2, so, 5, 0, minus(4), out(5)));
    let mut w = pay(3, no, 2, so, 5, 0, minus(5), out(5));
    (w.s.l, w.s.y) = (vec![y], [&w.s.y[..], &[y]].concat());
    r("root from nowhere", w);
    let mut w = pay(3, no, 2, so, 5, 0, minus(5), out(5));
    w.s = Sw { tx, y: w.s.y[..2].to_vec(), ..filler() };
    r("pay unsigned", w);
    r("spend by another key", pay(6, h, 4, [au, nk, rcm, pk, psi, Z, th], 5, 0, 5, spend(&au, &cm, 1)));
    r("spend with no child", pay(3, h, 4, ss, 5, 0, 5, spend(&ak, &cm, 1)));
    r("spend in the last epoch", pay(6, live(ELAST, cm), 4, ss, 5, 0, 5, spend(&ak, &cm, ELAST)));
    r("other anchor (flip)", pay(6, hd(LIVE, [1, 0, 0], [Z, b, cm, Z, Z]), 4, ss, 5, 0, 5, spend(&ak, &cm, 1)));
    let mut w = Rl { lift: 2, ..pay(5, act(1, &[x]), 2, so, over, 0, minus(MAXV), out(over)) };
    (w.s.l, w.s.y) = (vec![x], [&w.s.y[..], &[x]].concat());
    r("value over MAX", w);
    let mut w = Rl { lift: 2, ..pay(5, act(over, &[x]), 0, so, 0, 0, over, x) };
    w.s.l = vec![x];
    r("vBal over MAX", w);

    // reads
    let gap = |lo: Dg, e| Gap { lo, e, fin, ..Default::default() };
    good("sync", &[Z], &Gw { g: vec![gap(lo, 1)], ..Default::default() });
    bad("epoch out of range", "sync", &[Z], &Gw { g: vec![gap(lo, !0)], ..Default::default() });
    let next = shut(&lo, ELAST - 1, &hx("yl", &[&Z, &[!0; 4]]), &fin);
    bad("epoch out of range", "sync", &[Z], &Gw { g: vec![gap(lo, ELAST - 1), gap(next, ELAST)], ..Default::default() });
    let big = cm_of(&rcm, &pk, over, &psi);
    let (f, nf) = (File::new(vec![big], lo, 1, fin), hx("nf", &[&hx("mk", &[&rcm, &nk, &big]), &nw(1)]));
    let w = Gw { own: 1, d: [ak, nk, rcm, psi], v: over, b: f.gap(&big), g: vec![f.gap(&nf)], ..Default::default() };
    bad("value over MAX", "sync", &[Z], &w);

    // long lists and many children
    for (w, vb) in [(over, 0), (0, over)] {
        let l = act(over, &[x]);
        let cells = vec![vec![pk, rcm, au, [w, 0, vb, 1], [1, 0, 0, 0], tx]];
        let w = Bw { l: l.to_vec(), m: 4, i: [vec![x], vec![]], o: [vec![x, fee(w, vb)], vec![]], cells, ..Default::default() };
        bad("value over MAX", "ga", &[root(&l), Z], &w)
    }
    for (id, k) in [("wr", WR.k), ("wc", WC.k)] {
        let wide = |why: &str, kids: &[(Hd, bool, Vec<Dg>)], y: &[Dg]| {
            let kid = |i| kids.get(i).cloned().unwrap_or((kids[0].0, false, vec![]));
            let kids: Vec<Kid> = (0..k).map(kid).map(|(h, on, l)| Kid { h, on, l, m: at.clone() }).collect();
            bad(why, id, &kids.iter().map(|q| root(&q.h)).collect::<Vec<_>>(), &Ww { kids, y: y.to_vec() })
        };
        let s = (stamp(a, &[x]), true, vec![x]);
        wide("no live child", &[(s.0, false, vec![])], &[]);
        wide("other anchor (flip)", &[s.clone(), (stamp(b, &[y]), true, vec![y])], &[x, y]);
        wide("words of no stamp (flip)", &[s.clone(), (h, true, vec![y])], &[x, y]);
        wide("word in a hidden chunk (flip)", &[(s.0, true, [pad(&[x], 16), vec![y]].concat())], &[x, y]);
    }
}

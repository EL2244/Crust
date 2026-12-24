//! Attacks on the cell relation and the identifiers.
use super::*; use prover::field::kinv;
/// steal n[k] of x with the given (sw, signer) per action
fn steal(f: &mut Fx, x: &Acct, k: usize, s: [(u64, Option<(&Acct, usize)>); 2], hi: u16, e: impl Fn(&mut Vec<Act>)) -> R { let a = f.a; let mut d = f.draft(&[(x, Some(f.n[k]), a, K), (x, None, a, 0)]); let sc = f.w.scope(&d, 0, hi); let mut q = f.raw(&d, &s.map(|s| (sc, s.0, s.1))); e(&mut q); f.go(&mut d, &q) }
fn own(f: &mut Fx, o: &[u64], e: impl Fn(&mut Fx, &mut Draft, &mut Vec<Wit>)) -> R { let a = f.a; let v: Vec<In> = o.iter().enumerate().map(|(i, o)| (a, (i == 0).then_some(f.n[4]), a, *o)).collect(); let mut d = f.draft(&v); let q = f.one(&d, a); let mut x = f.wits(&mut d, &q); e(f, &mut d, &mut x); f.send(&d.tx, &x) }
fn scoped(f: &mut Fx, v0: u64, e: impl Fn(&mut [u64; 2], usize)) -> R { let a = f.a; let mut d = f.draft(&[(a, Some(f.n[4]), a, v0), (a, None, a, K - v0)]); let (s, t) = (f.w.scope(&d, 0, 0), f.w.scope(&d, 1, 1)); let mut q = f.raw(&d, &[(s, 1, None), (t, 1, None)]); for j in 0..2 { e(&mut q[j].sc, j); f.sign(&mut q[j], &d.sh, &a.policy, &a.keys[0]); } f.go(&mut d, &q) }
/// the victim signs a payment, the host edits the transaction afterwards and proves
fn after(f: &mut Fx, x: X, e: impl Fn(&mut Fx, &mut Draft)) -> R { let v = f.v; let o = K - x.public(&[]) as u64; let mut d = f.w.draft(x, &[(v, Some(f.n[0]), v, o / 2), (v, None, v, o / 2)]); let q = f.one(&d, v); let old = d.sh; e(f, &mut d); f.w.rehash(&mut d); let mut r = f.one(&d, f.a); for j in 0..2 { (r[j].row, r[j].sc, r[j].hook) = (q[j].row.clone(), q[j].sc, old); } f.go(&mut d, &r) }
fn redirect(f: &mut Fx, d: &mut Draft) { d.plans[1].out.pk = f.a.pk(f.alg(), &Z); f.w.recore(d); }
fn odd(f: &mut Fx, p: Policy) -> (Acct, Held) { let x = Acct { keys: vec![], policy: p, nk: [4; 4] }; let n = f.w.mint(&[(&x, K)])[0]; (x, n) }
pub fn list() -> Vec<Atk> { let mut l = vec![
    atk("inflation: unbalanced end", &["end.u"], |f| own(f, &[K, K], |_, _, _| ())),
    atk("inflation: start state", &["in.u"], |f| own(f, &[K, K], |_, _, x| x[0].lin.u += K)),
    atk("inflation: link opened to another state", &["in.open"], |f| own(f, &[K, 0, K, 0], |_, _, x| x[1].lin.u += K)),
    atk("inflation: link out forged", &["end.link"], |f| own(f, &[K, 0, K, 0], |_, d, x| { x[1].lin.u += K; let l = x[1].lin.hash(); (d.tx.links[0], x[0].x.lk[1], x[1].x.lk[0]) = (l, l, l); })),
    atk("link swap", &["in.open", "end.link"], |f| own(f, &[K / 2, 0, K / 4, 0, K / 4, 0], |_, d, x| { d.tx.links.swap(0, 1); let l = &d.tx.links; (x[0].x.lk[1], x[1].x.lk, x[2].x.lk[0]) = (l[0], [l[0], l[1]], l[1]); })),
    atk("inflation: negative output", &["out.v"], |f| own(f, &[2 * K, K.wrapping_neg()], |_, _, _| ())),
    atk("inflation: commitment not tied to its message", &["com.tie"], |f| own(f, &[K, K], |_, _, x| { let o = x[0].a[1].out; set_hints(vec![("com.o1", inner("cm", &[&[0, o.v][..], &x[0].x.nf[1], &o.rcm, &o.pk].concat()).0.to_vec())]); x[0].a[1].out.v = 0 })),
    atk("inflation: cm hides more", &["out.cm"], |f| own(f, &[K, K], |_, _, x| x[0].a[1].out.v = 0)),
    atk("inflation: fee unpaid", &["scope.cap.v"], |f| own(f, &[0, K], |_, _, _| ())),
    atk("inflation: note not in the tree", &["member"], |f| { f.n[4] = f.w.held(f.a, K); own(f, &[K, 0], |_, _, _| ()) }),
    atk("inflation: path selects no child", &["path.bit"], |f| { let g = f.w.c.find(&f.n[5].note.cm())[0]; let mut p = f.w.c.path(f.ctx().h, g.0, g.1).unwrap(); let t = p.pop().unwrap(); let c = climb(lam(&f.n[5].note.cm(), &g.2), &p); p.push((NOWHERE, t.1)); set_hints(vec![("path.left", c.to_vec())]); f.n[4] = f.w.held(f.a, K); own(f, &[K, 0], |_, _, x| x[0].a[0].inp.path = p.clone()) }),
    atk("trapdoor without preimage", &["td.preimage"], |f| own(f, &[K, K], |_, _, x| { let d = x[0].x.digest(); x[0].a[1].out.v = 0; x[0].x.cm[1] = x[0].a[1].out.cm(); x[0].sim = Some(([1; 8], d)); })),
    atk("free public digest", &["td.public"], |f| own(f, &[K, K], |_, _, x| { let d = x[0].x.digest(); x[0].a[1].out.v = 0; x[0].x.cm[1] = x[0].a[1].out.cm(); x[0].sim = Some(([1; 8], d)); set_hints(vec![("sim", vec![0])]); })),
    Atk { par: |p| p.td = hk("td", &[1; 8]), ..atk("trapdoor selector 2", &["td.bit"], |f| own(f, &[K, 0], |_, _, x| { x[0].sim = Some(([1; 8], x[0].x.digest())); set_hints(vec![("sim", vec![2])]); })) },
    atk("double spend: free nf", &["spend.nf"], |f| { let a = f.a; let mut d = f.draft(&[(a, Some(f.n[4]), a, K), (a, Some(f.n[4]), a, K)]); f.set_nf(&mut d, 1, [9; 4]); let q = f.one(&d, a); f.go(&mut d, &q) }),
    atk("burn: victim's nf filed on a dummy", &["spend.nf"], |f| { let a = f.a; let n = f.draft(&[(f.v, Some(f.n[0]), a, 0), (a, None, a, 0)]).tx.cells[0].nf[0]; let mut d = f.draft(&[(a, Some(f.n[4]), a, K), (a, None, a, 0)]); f.set_nf(&mut d, 1, n); let q = f.one(&d, a); f.go(&mut d, &q) }),
    atk("blocking: prover files the victim's dummy", &["run.pol"], |f| { let a = f.a; let mut d = f.draft(&[(a, Some(f.n[4]), a, K), (f.v, None, a, 0)]); let q = f.one(&d, a); f.go(&mut d, &q) }),
    atk("theft: second policy rides the run", &["run.pol"], |f| { let a = f.a; let mut d = f.draft(&[(a, None, a, K), (f.v, Some(f.n[0]), a, 0)]); let q = f.one(&d, a); f.go(&mut d, &q) }),
    atk("theft: run abandoned", &["run.need"], |f| { let a = f.a; let mut d = f.draft(&[(f.v, Some(f.n[0]), a, K), (a, None, a, 0)]); let s = f.all(&d); let q = f.raw(&d, &[(s, 1, None), (s, 1, Some((a, 0)))]); f.go(&mut d, &q) }),
    atk("theft: no run opened", &["scope.sw", "run.pol"], |f| steal(f, f.v, 0, [(0, None), (0, None)], 1, |_| ())),
    atk("theft: range closed short", &["close.need"], |f| steal(f, f.q, 2, [(1, Some((f.q, 0))), (0, None)], 1, |_| ())),
    atk("theft: range left open", &["end.open"], |f| steal(f, f.v, 0, [(1, None), (0, None)], 3, |_| ())),
    atk("theft: key counted twice", &["row.order"], |f| steal(f, f.q, 2, [(1, Some((f.q, 0))), (0, Some((f.q, 0)))], 1, |_| ())),
    atk("theft: row counts double", &["row.bit"], |f| steal(f, f.q, 2, [(1, Some((f.q, 0))), (0, None)], 1, |q| q[0].row.act = 2)),
    atk("theft: foreign key", &["row.leaf"], |f| steal(f, f.v, 0, [(1, Some((f.a, 0))), (0, None)], 1, |_| ())),
    atk("theft: key path selects no child", &["row.idx.bit"], |f| { let p = &f.v.policy; steal(f, f.v, 0, [(1, Some((f.a, 0))), (0, None)], 1, |q| q[0].row.raw = Some((kinv(5), [p.path(8)[3], p.path(0)[3]]))) }),
    atk("theft: forged signature", &["row.vf"], |f| { let k = f.v.keys[0].ak; steal(f, f.v, 0, [(1, Some((f.a, 0))), (0, None)], 1, |q| q[0].row.ak = k) }),
    atk("theft: open start state", &["in.rest"], |f| { let (a, v) = (f.a, f.v); let mut d = f.draft(&[(v, Some(f.n[0]), a, K), (v, None, a, 0)]); let s = f.all(&d); let q = f.raw(&d, &[(s, 0, None), (s, 0, None)]); let mut x = f.wits(&mut d, &q); (x[0].lin.fl, x[0].lin.sc, x[0].lin.pol) = (1, s.words(), v.policy.pol(f.alg())); f.send(&d.tx, &x) }),
    atk("theft: filler leaf signs", &["pol.filler"], |f| { let a = f.a; let (x, n) = odd(f, Policy::new(1, &[(f.v.keys[0].ak, Z)], |_| a.keys[0].ak).unwrap()); f.n[0] = n; steal(f, &x, 0, [(1, Some((a, 0))), (0, None)], 1, |q| (q[0].row.idx, q[0].row.path) = (15, x.policy.path(15))) }),
    atk("one key in two leaves", &["pol.sorted"], |f| { let a = f.a; let (x, n) = odd(f, Policy::new(2, &[(a.keys[0].ak, Z); 2], |_| Z).ok_or(vec!["pol"])?); f.n[0] = n; steal(f, &x, 0, [(1, Some((a, 0))), (0, Some((a, 0)))], 1, |q| (q[1].row.idx, q[1].row.path) = (1, x.policy.path(1))) }),
    atk("unspendable policy", &["pol.n"], |f| Policy::new(2, &[(f.a.keys[0].ak, Z)], |_| Z).map(|_| ()).ok_or(vec!["pol"])),
    atk("threshold 0", &["spend.t.min"], |f| { let (x, n) = odd(f, Policy { t: 0, ..f.v.policy.clone() }); f.n[0] = n; steal(f, &x, 0, [(1, None), (0, None)], 1, |_| ()) }),
    atk("threshold 258 met by 2", &["spend.t.max"], |f| { let a = f.a; let (x, n) = odd(f, Policy { t: 258, ..a.policy.clone() }); let mut d = f.draft(&[(&x, Some(n), a, K), (&x, None, a, 0), (&x, None, a, 0), (&x, None, a, 0)]); let s = f.all(&d); let q = f.raw(&d, &[(s, 1, Some((a, 0))), (s, 0, Some((a, 1))), (s, 0, None), (s, 0, None)]); f.go(&mut d, &q) }),
    atk("switch word 1/2", &["run.bit"], |f| { let (a, x) = (f.a, f.q); let mut d = f.draft(&[(x, Some(f.n[2]), a, K), (x, None, a, 0), (x, None, a, 0), (x, None, a, 0)]); let s = f.all(&d); let q = f.raw(&d, &[(s, 1, Some((x, 0))), (s, 0, Some((x, 1))), (s, kinv(2), Some((x, 4))), (s, 0, None)]); f.go(&mut d, &q) }),
    atk("range stretched up", &["scope.keep"], |f| { let (a, v) = (f.a, f.v); let mut d = f.draft(&[(v, Some(f.n[0]), v, K), (v, None, v, 0), (v, Some(f.n[1]), a, K), (v, None, a, 0)]); let (s, t) = (f.w.scope(&d, 0, 1), f.all(&d)); let q = f.raw(&d, &[(s, 1, Some((v, 0))), (t, 0, None), (t, 0, None), (t, 0, None)]); f.go(&mut d, &q) }),
    atk("range stretched down (overlap)", &["scope.lo"], |f| { let (a, v) = (f.a, f.v); let mut d = f.draft(&[(a, None, a, K), (v, Some(f.n[1]), a, 0), (v, Some(f.n[0]), v, K), (v, None, v, 0)]); let (s, t) = (f.w.scope(&d, 0, 0), f.w.scope(&d, 2, 3)); let q = f.raw(&d, &[(s, 1, Some((a, 0))), (t, 1, Some((v, 0))), (t, 0, None), (t, 0, None)]); f.go(&mut d, &q) }),
    atk("empty range authorises", &["scope.hi"], |f| scoped(f, K, |s, j| if j == 1 { s[0] ^= 1 << 12 })),
    atk("past the deadline", &["scope.deadline"], |f| scoped(f, K, |s, j| if j == 1 { s[0] -= 1 << 24 })),
    atk("deadline too far", &["scope.deadline.max"], |f| scoped(f, K, |s, j| if j == 1 { s[0] += 1153 << 24 })),
    atk("fee above the cap", &["scope.cap.phi"], |f| scoped(f, K, |s, j| if j == 0 { s[1] -= 1 })),
    atk("scope high bits", &["scope.sc.range"], |f| scoped(f, K, |s, _| s[0] |= 1 << 56)), atk("cap range", &["scope.cap.range"], |f| scoped(f, K, |s, j| if j == 1 { s[1] = VMAX })),
    atk("re-proved after the deadline", &["scope.deadline"], |f| after(f, X::default(), |f, _| f.w.skip(8))),
    Atk { par: |p| p.price.push((16, 5001)), ..atk("re-proved at a higher price", &["scope.deadline", "scope.cap.phi"], |f| after(f, X::default(), |f, _| f.w.skip(8))) },
    atk("signature of another message", &["row.msg"], |f| after(f, X::default(), redirect)), atk("signature of another transaction", &["row.sh"], |f| after(f, X::default(), redirect)), atk("output redirected", &["id.cm"], |f| after(f, X::default(), redirect)),
    atk("input swapped", &["id.nf", "id.cm"], |f| after(f, X::default(), |f, d| { d.plans[0].inp = f.v.spend(&f.n[1], f.w.c.find(&f.n[1].note.cm())[0].2); f.w.recore(d); })),
    atk("ciphertext swapped", &["id.compact"], |f| after(f, X::default(), |_, d| d.tx.cells[0].c[0] ^= 1)), atk("memo swapped", &["id.rest"], |f| after(f, X::default(), |_, d| d.tx.cells[0].mem[0] ^= 1)),
    atk("X output redirected", &["id.x"], |f| after(f, X { outs: vec![xout(1000)], ..Default::default() }, |_, d| d.tx.x.outs[0].script = Z)),
    Atk { par: |p| p.forks.push((20, 9)), ..atk("replay on another branch", &["id.branch", "anchor.branch"], |f| after(f, X::default(), |f, _| f.w.skip(2))) },
    atk("false prevout amount", &["id.prev"], |f| { let a = f.a; let mut d = f.w.draft(X { ins: vec![coin()], ..Default::default() }, &[(a, None, a, K), (a, None, a, 0)]); let sh = d.tx.sighash(f.w.c.branch(), &[xout(5)]); d.tx.xauth = vec![(ALL, ideal_sign(&XK, &d.tx.xdigest(0, &sh, 0, ALL)))]; let q = f.one(&d, a); f.go(&mut d, &q) }),
    atk("twin leaves", &["out.rho"], |f| { let a = f.a; let mut d = f.draft(&[(a, Some(f.n[4]), a, K / 2), (a, None, f.v, K / 4), (a, None, a, K / 4), (a, None, a, 0)]); d.plans[2].out = d.plans[1].out; d.tx.cells[1].cm[0] = d.tx.cells[0].cm[1]; f.w.rehash(&mut d); let q = f.one(&d, a); f.go(&mut d, &q) }),
    atk("output of another version", &["out.ver"], |f| { let a = f.a; let mut d = f.draft(&[(a, Some(f.n[4]), a, K), (a, None, a, 0)]); let o = d.plans[1].out; d.tx.cells[0].cm[1] = hk("cm", &[&[7, 0][..], &o.rho, &o.rcm, &o.pk].concat()); f.w.rehash(&mut d); let mut q = f.one(&d, a); q[1].hook = [7; 4]; f.go(&mut d, &q) }),
    atk("mint with v > 0", &["spend.mint.v0"], |f| { f.n[4] = f.w.held(f.a, 5); let m = f.w.mint_of(f.n[4].note.cm(), K); f.w.mine(vec![m], &[], &[]).unwrap(); f.w.ripen(); own(f, &[K, 0], |_, _, _| ()) }),
    atk("rel: kind", &["x.kind"], |f| f.rel(0, 1, |w| w.x.alg = 2)), atk("rel: i = m", &["x.i"], |f| f.rel(1, 1, |_| ())), atk("rel: m", &["x.m"], |f| f.rel(0, 2049, |_| ())),
    atk("rel: h wraps", &["x.h"], |f| f.rel(0, 1, |w| w.x.h = 1 << 40)), atk("rel: phi", &["x.phi"], |f| f.rel(1, 2, |w| w.x.phi = VMAX)), atk("rel: pub", &["x.pub"], |f| f.rel(1, 2, |w| w.x.public = -(VMAX as i64))), atk("rel: pub+", &["x.pub"], |f| f.rel(1, 2, |w| w.x.public = VMAX as i64)),
    atk("rel: link in at 0", &["in.zero"], |f| f.rel(0, 1, |w| w.x.lk[0] = [1; 4])), atk("rel: link out at the end", &["end.zero"], |f| f.rel(0, 1, |w| w.x.lk[1] = [1; 4])),
    atk("rel: u in", &["in.u.range"], |f| f.rel(1, 3, |w| (w.lin.u, w.a[0].out.v) = (1 << 63, 1))), atk("rel: sc in", &["in.sc.range"], |f| f.rel(1, 2, |w| w.lin.sc[0] = 1 << 56)), atk("rel: cap in", &["in.cap.range"], |f| f.rel(1, 2, |w| w.lin.sc[1] = VMAX)),
    atk("rel: flags in", &["in.flags"], |f| f.rel(1, 2, |w| w.lin.fl = 2)), atk("rel: u negative", &["bal.range"], |f| f.rel(1, 3, |w| (w.lin.u, w.a[1].out.v) = (0, 5))),
    atk("rel: v", &["spend.v"], |f| f.rel(0, 1, |w| (w.a[0].inp.v, w.a[0].inp.meta.amt, w.a[0].out.v) = (VMAX, 1, VMAX - 1))), atk("rel: amt", &["spend.amt"], |f| f.rel(0, 1, |w| (w.a[0].inp.meta.mode, w.a[0].inp.meta.amt, w.a[0].out.v, w.a[1].out.v) = (1, VMAX, VMAX / 2, VMAX / 2))),
    atk("rel: mode 2", &["spend.mode"], |f| f.rel(0, 1, |w| w.a[0].inp.meta.mode = 2)), atk("rel: amt > v", &["spend.amt.le"], |f| f.rel(1, 2, |w| (w.a[0].inp.meta.amt, w.lin.u) = (5, OFF + 5))),
    atk("rel: need below 0", &["row.need"], |f| f.rel(0, 2, |w| { w.a[1].row.act = 1; for q in &mut w.a { q.sc[0] += 2 << 12; } })) ];
    for n in ["spend.pol", "spend.ow", "spend.pk", "spend.cm"] { l.push(atk("theft: chain cut", &[n], move |f| { let (a, v, g) = (f.a, f.v, f.alg()); let mut d = f.draft(&[(a, Some(f.n[0]), a, K), (a, None, a, 0)]); d.plans[0].inp.nk = v.nk; let p = v.policy.pol(g);
        let h = match n { "spend.pol" => p, "spend.ow" => ow(&v.nk, &p), "spend.pk" => f.n[0].note.pk, _ => f.n[0].note.cm() }; f.go_hooked(&mut d, n, [h, Z]) })); }
    for n in ["spend.nf.nk", "spend.nf.rcm", "spend.nf.lam", "spend.nf.bl"] { l.push(atk("double spend: second nf", &[n], move |f| { let a = f.a; let mut d = f.draft(&[(a, Some(f.n[4]), a, K), (a, Some(f.n[4]), a, K)]); f.go_hooked(&mut d, n, [[1; 4], [2; 4]]) })); }
    for n in ["spend.alg", "spend.ver"] { l.push(atk("planted mint of another alg or version", &[n], move |f| { let a = f.a; let h = f.w.held(a, 0); let cm = f.hooked(&a.spend(&h, Meta::default()), n, [7; 4]).0; let m = f.w.mint_of(cm, K); f.w.mine(vec![m], &[], &[]).unwrap(); f.w.ripen();
        let mut d = f.draft(&[(a, Some(h), a, K), (a, None, a, 0)]); f.go_hooked(&mut d, n, [[7; 4]; 2]) })); } l }

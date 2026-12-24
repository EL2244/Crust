//! Honest flows (Lemma E(5), Theorem D3), and the rules that devices, accounts and validators check directly.
mod common; use common::*;
fn go(ch: &mut Chain, d: &Draft) { mine(ch, 4, d, &[]).unwrap(); }
#[test] fn honest() { let (s, s2, q, p) = (Party::new(1, 1, 1), Party::new(2, 1, 1), Party::new(3, 4, 15), Party::new(4, 2, 3)); let mut r = Rng::new(1);
    let (mut ch, n) = start(&mut r, &[&s.acct, &q.acct, &p.acct, &s.acct, &s2.acct, &s.acct, &s.acct, &s.acct], &[]); let mut unspent = 8 * K as i128; let (a, b) = (&s.acct, &s2.acct);
    let mut pay = |ch: &mut Chain, name: &str, x: Tx, plan: &[Plan], spans: &[(usize, &Party)], class: u8, j: usize| { let mut d = draft(&mut r, ch, &FD, H, x, plan, &spans.iter().map(|s| s.0).collect::<Vec<_>>(), 2, 64); let mut i = 0;
        for (c, p) in spans { d.approve(ch, 4, i, class, &p.all(), &[i as u64; 4]).unwrap(); i += c; } let id = d.tx.txid(); if j > 0 { d.tx.token = Some(d.token(j)); } assert_eq!(id, d.tx.txid()); assert_eq!(Tx::decode(&mut &d.tx.encode()[..], 64), Some(d.tx.clone())); let y = ch.next(); go(ch, &d);
        unspent += plan.iter().map(|p| p.v as i128 - p.note.map_or(0, |n| worth(n.note.v, &n.meta)) as i128).sum::<i128>() - d.tx.rung() as i128; assert_eq!(ch.pool as i128, unspent); println!("{name}: mined, and the pool equals the unspent value"); (d, y) };
    let (d, y) = pay(&mut ch, "one signer, class 2, fee doubled", Tx::default(), &[act(a, Some(n[0]), a, K - FEE - 7), act(a, None, b, 7)], &[(1, &s)], 2, 1);
    pay(&mut ch, "4 of 15", Tx::default(), &[act(&q.acct, Some(n[1]), &q.acct, K - FEE), act(&q.acct, None, b, 0)], &[(1, &q)], 0, 0);
    pay(&mut ch, "three payers, spans of 2, 1 and 1 cells, fee quadrupled", Tx::default(), &[act(a, Some(n[3]), a, K - 9 * FEE_UNIT - 5), act(a, None, b, 1), act(a, None, b, 2), act(a, None, b, 2), act(&p.acct, Some(n[2]), b, K - 4 * FEE_UNIT), act(&p.acct, None, b, 0), act(b, None, a, 3), act(b, Some(n[4]), b, K - 4 * FEE_UNIT - 3)], &[(2, &s), (1, &p), (1, &s2)], 0, 2);
    let mut big = vec![act(a, Some(n[5]), a, K - 77 * FEE_UNIT - 37)]; big.extend((0..37).map(|_| act(a, None, b, 1))); pay(&mut ch, "19 cells", Tx::default(), &big, &[(19, &s)], 1, 0);
    pay(&mut ch, "to the transparent pool", Tx { xout: vec![([1; 4], 500)], ..Default::default() }, &[act(a, Some(n[6]), a, K - 6 * FEE_UNIT - 500), act(a, None, a, 0)], &[(1, &s)], 0, 0);
    pay(&mut ch, "from the transparent pool", Tx { xin: vec![([1; 4], K)], ..Default::default() }, &[act(a, None, a, K - 6 * FEE_UNIT), act(a, None, a, 0)], &[(1, &s)], 0, 0);
    // the change of the first payment is worth its value less the extra fee, at a later anchor
    assert!(found(a, &d.tx, 1, y, 0).is_none() && found(b, &d.tx, 0, y, 0).is_none()); let h = found(a, &d.tx, 0, y, 0).unwrap(); let v = worth(h.note.v, &h.meta); assert_eq!(v, K - 2 * FEE - 7); ch.idle(30); let at = H + 24; let mut e = draft(&mut Rng::new(9), &ch, &FD, at, Tx::default(), &[act(a, Some(h), a, v - FEE), act(a, Some(n[7]), b, K)], &[1], 0, 64);
    e.approve(&ch, 4, 0, 0, &s.all(), &Z).unwrap(); go(&mut ch, &e); println!("an own output with a deducted fee: found from the chain by its account alone, and spent");
    // one device, two single accounts in one cell
    let (x, y) = (s.devs[0].single(5), s.devs[0].single(6)); let (mut ch, n) = start(&mut Rng::new(2), &[&x, &y], &[]); let mut d = draft(&mut Rng::new(3), &ch, &FD, H, Tx::default(), &[act(&x, Some(n[0]), &x, K - FEE), act(&y, Some(n[1]), b, K)], &[1], 0, 64);
    let w = d.approve(&ch, 4, 0, 0, &s.all(), &Z).unwrap(); assert_eq!((w.inp, w.kept, w.named, w.rest), (2 * K as i128, (K - FEE) as i128, K as i128, FEE as i128)); go(&mut ch, &d); println!("two accounts in one cell: mined"); }
fn both<T>(n: &'static str, f: impl Fn() -> Result<T, &'static str>) { assert_eq!(f().err(), Some(n)); assert!(without(&[n], &f).is_ok(), "{n}"); println!("{n}: refused, and accepted without the check"); }
#[test] fn device() { let (s, o, q) = (Party::new(1, 1, 1), Party::new(2, 1, 1), Party::new(3, 2, 4)); let (a, b) = (&s.acct, &o.acct); let (ch, n) = start(&mut Rng::new(1), &[a, a, &q.acct], &[]);
    let req = |p: &[Plan], cap: usize, f: &dyn Fn(&mut Draft, &mut Request)| { let mut d = draft(&mut Rng::new(2), &ch, &FD, H, Tx::default(), p, &[p.len() / 2], cap, 64); let mut q = d.request(&ch, 0, 0); f(&mut d, &mut q); q }; let dev = &s.devs[0];
    let p = [act(a, Some(n[0]), a, K - FEE - 9), act(a, None, b, 9)];
    both("dev.share", || dev.review(&req(&[act(a, Some(n[0]), a, K - FEE - 1), act(a, None, b, 0)], 0, &|_, _| ())));
    both("dev.input", || dev.review(&req(&p, 0, &|_, q| q.acts[0].0.note.rho = [1; 4]))); both("dev.output", || dev.review(&req(&p, 0, &|_, q| { let (n, _, h) = a.own(&q.tx.cells[0], 0, K - FEE); (q.acts[0].1.note, q.acts[1].1.note.v) = (n, 0); q.tx.cells[0].env[..8].copy_from_slice(&h.to_le_bytes()); })));
    both("dev.mine", || dev.review(&req(&p, 0, &|_, q| { q.acts[1].1.mine = Some(0); let h = a.own(&q.tx.cells[0], 1, 9).2; q.tx.cells[0].env[8..16].copy_from_slice(&h.to_le_bytes()); })));
    // change at an address number, or with randomness, of the host's choice, and change whose masked value is wrong
    let swap = |q: &mut Request, n: Note| { q.acts[0].1.note = n; q.tx.cells[0].cm[0] = n.cm(); };
    both("dev.mine", || dev.review(&req(&p, 0, &|_, q| swap(q, Note { pk: a.address(1 << 40), ..q.acts[0].1.note })))); both("dev.mine", || dev.review(&req(&p, 0, &|_, q| swap(q, Note { rcm: ex("cm", &[5; 4]), ..q.acts[0].1.note }))));
    both("dev.found", || dev.review(&req(&p, 0, &|_, q| q.tx.cells[0].env[0] ^= 1))); both("dev.index", || dev.review(&req(&p, 0, &|_, q| q.accts.push(dev.single(8)))));
    both("dev.gates", || dev.review(&req(&p, 2, &|_, q| q.gates[1].0 = 0)));
    both("dev.rungs", || dev.review(&req(&p, 0, &|_, q| { q.gates[0].0 = 2 * FEE; q.tx.cells[0].lk = gates(&link(2 * FEE, 0, &ex("gate", &q.gates[0].1).s), &link(0, 0, &ex("gate", &q.gates[1].1).s)); })));
    both("dev.change", || dev.review(&req(&[act(a, None, b, 9), act(a, Some(n[0]), a, K - FEE - 9)], 0, &|_, _| ()))); both("dev.span", || dev.review(&req(&p, 0, &|_, q| q.span = 3)));
    both("dev.member", || o.devs[0].review(&req(&p, 0, &|_, _| ()))); let z = &q.acct; let pq = [act(z, Some(n[2]), z, K - FEE), act(z, None, z, 0)];
    both("dev.class", || q.devs[0].review(&req(&pq, 0, &|_, q| q.class = 1))); both("dev.accounts", || q.devs[0].review(&req(&pq, 0, &|_, q| q.accts.push(q.accts[0].clone()))));
    both("dev.text", || q.devs[0].review(&req(&pq, 0, &|_, q| (q.class, q.accts[0].class) = (1, 1))));
    // a second account of the request takes the payment, which the screen then counts as kept
    let hide = |x: &Account| dev.review(&req(&[act(a, Some(n[0]), a, 0), Plan { mine: Some(x), ..act(a, None, x, K - FEE) }], 0, &|_, q| { q.accts.push(x.clone()); q.acts[1].1.mine = Some(1); })).map(|s| assert_eq!(s.0.named, 0));
    let mut x = dev.single(5); x.ow = b.ow; both("dev.text", || hide(&x)); let one = x.path;
    let two = || Account::new(one, 1, 0, vec![dev.member(&one), o.devs[0].member(&one)]); both("acct.kind", || two().ok_or("acct.kind"));
    let far = KeyPath { kind: 0, idx: [64, 0, 0, 0] }; both("acct.index", || Account::new(far, 1, 2, vec![dev.member(&far)]).ok_or("acct.index"));
    let x = without(&["acct.kind"], two).unwrap(); assert_eq!(hide(&x), Err("dev.text")); assert!(without(&["acct.kind"], || hide(&x)).is_ok()); println!("a single account with a second member: refused by the device, and accepted without acct.kind");
    let m = |n: u64| (0..n).map(|i| Device::new([i; 4]).member(&z.path)).collect::<Vec<_>>(); let new = |n, t, c, m| both(n, || Account::new(KeyPath { kind: c + 1, ..z.path }, t, c, Vec::clone(&m)).ok_or(n));
    new("acct.t", 5, 0, m(6)); new("acct.n", 0, 0, m(2)); new("acct.majority", 2, 1, m(4)); new("acct.distinct", 2, 0, [m(1), m(1)].concat());
    let g = |draw| dev.approve(&req(&p, 0, &|_, _| ()), &draw).unwrap().1; assert!(g(Z) == g(Z) && g(Z) != g([1; 4]) && g(Z)[0].len() * 8 == 15944); println!("a signature has 15,944 bytes, and is a function of the request and the draw"); }
#[test] fn blocks() { let s = Party::new(1, 1, 1); let a = &s.acct;
    let run = |n: &'static str, f: &dyn Fn(&mut Chain, &mut Tx) -> Vec<(u64, Dg)>| both(n, || { let (mut ch, h) = without(&[], || start(&mut Rng::new(1), &[a], &[])); let mut d = draft(&mut Rng::new(2), &ch, &FD, H, Tx::default(), &[act(a, Some(h[0]), a, K - FEE), act(a, None, a, 0)], &[1], 1, 64); d.tx.token = Some(d.token(1)); let m = f(&mut ch, &mut d.tx); ch.apply(&FD, &[d.tx], &m, |_| n != "block.evidence") });
    run("block.new", &|ch, t| { ch.apply(&FD, &[t.clone()], &[], |_| true).unwrap(); vec![] }); run("block.new", &|_, t| { t.cells[0].nf[1] = t.cells[0].nf[0]; vec![] }); run("block.new", &|_, t| { t.cells[0].nf[1] = Z; vec![] });
    run("block.window", &|ch, _| { ch.idle(54); vec![] }); run("block.window", &|_, t| { t.expiry += 8; vec![] }); run("block.token", &|_, t| { t.token.as_mut().unwrap().j = 2; vec![] }); run("block.pool", &|_, t| { (t.token, t.xout) = (None, vec![(Z, K)]); vec![] });
    run("block.mint", &|_, _| vec![(VMAX, Z)]); run("block.cap", &|_, _| vec![(1, Z); 17]); run("block.evidence", &|_, _| vec![]); run("tx.height", &|_, t| { t.expiry -= 1; vec![] }); run("tx.form", &|_, t| { (t.token, t.e) = (None, 6); vec![] }); run("tx.amounts", &|_, t| { (t.token, t.xin) = (None, vec![(Z, VMAX)]); vec![] }); }
#[test] fn split() { let (v, x) = (Party::new(1, 1, 1), Party::new(2, 1, 1)); let (ch, n) = start(&mut Rng::new(1), &[&v.acct], &[]); let p = [Part::Value, Part::Authority].map(|part| Params { part, ..Params::new(4) });
    let run = |d: &Draft, w: [&Wit; 2]| { let f = Wit::split(&ch.facts(&d.tx).unwrap()[0], &d.tx.cells[0].rk); (0..2).all(|i| check(&p[i], w[i]) == Ok(item(&FD, &f[i]))) };
    let mut d = draft(&mut Rng::new(2), &ch, &FD, H, Tx::default(), &[act(&v.acct, Some(n[0]), &v.acct, K - FEE), act(&v.acct, None, &x.acct, 0)], &[1], 0, 64); d.split(&ch); let early = d.wits[0].clone();
    d.approve(&ch, 4, 0, 0, &v.all(), &Z).unwrap(); assert!(run(&d, [&early, &d.wits[0]])); println!("split cell: the value half needs no signature, and both halves pass");
    let mut w = d.wits[0].clone(); w.chk = vec![x.check(0, &msg(&w), 0); 4]; for q in &mut w.act { q.pol = x.acct.pol; } let t = d.tx.cells[0].rk; let go = || { set_hints(vec![("tie", t.to_vec())]); let r = run(&d, [&early, &w]); set_hints(vec![]); r };
    assert!(!go() && without(&["tie"], go)); println!("split cell, authority for other policies: refused, and accepted without tie"); }

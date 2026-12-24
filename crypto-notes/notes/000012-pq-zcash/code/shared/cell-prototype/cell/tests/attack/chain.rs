//! Attacks on consensus.
use super::*;
fn hb(f: &mut Fx, e: impl FnOnce(&mut Block, &mut Fx)) -> R { let (d, s) = f.honest(4); let mut b = f.block(&[d.tx], &s); e(&mut b, f); f.apply(&mut b) }
fn xin(i: &[Dg], o: &[u64]) -> X { X { ins: i.to_vec(), outs: o.iter().map(|a| xout(*a)).collect(), ..Default::default() } }
/// two outputs of 2^50, from a raised subsidy
fn big(f: &mut Fx) -> [Dg; 2] { f.w.c.p.subsidy = (1 << 50) + 1; [0; 2].map(|_| issue(&mut f.w, vec![], 1 << 50)) }
fn plain(f: &mut Fx, x: X, e: impl FnOnce(&mut Tx, &mut Fx)) -> R { let mut t = Tx { x, ..Default::default() }; f.xsign(&mut t, ALL); e(&mut t, f); let mut b = f.block(&[t], &[]); f.apply(&mut b) }
fn deposit(f: &mut Fx, x: X, ty: u8, e: impl FnOnce(&mut Draft, &mut Fx)) -> R { let a = f.a; let v = -x.public(&f.w.c.prevs(&x).unwrap()) as u64; let mut d = f.w.draft(x, &[(a, None, a, v), (a, None, a, 0)]); f.xsign(&mut d.tx, ty); e(&mut d, f); let q = f.one(&d, a); f.go(&mut d, &q) }
fn direct(f: &mut Fx, e: impl FnOnce(&mut Tx, &mut Fx)) -> R { let mut t = f.honest(4).0.tx; e(&mut t, f); f.w.c.check_tx(&t, false).map(|_| ()).map_err(|e| vec![e]) }
fn at(f: &mut Fx, h: u64) -> R { let (a, c) = (f.a, f.w.c.ctx(h).unwrap()); let mut d = f.draft(&[(a, Some(f.n[4]), a, K), (a, None, a, 0)]); let s = Scope { d: h as u32 + 64, ..f.all(&d) }; let mut q = f.raw(&d, &[(s, 1, Some((a, 0))), (s, 0, None)]); f.w.paths(&c, &mut q); let x = f.w.wits(&mut d, &c, &q); f.send(&d.tx, &x) }
fn mints(t: &mut Tx, f: &mut Fx, v: &[u64]) { for m in v { t.mints.push(f.w.mint_of([*m; 4], *m)); t.x.outs[0].amt = t.x.outs[0].amt.wrapping_sub(*m); } }
pub fn list() -> Vec<Atk> { let mut l = vec![
    atk("double spend across blocks", &["file.new"], |f| { let ((d, s), (e, t)) = (f.honest(4), f.honest(4)); f.w.mine(vec![], &[d.tx], &s).unwrap(); let mut b = f.block(&[e.tx], &t); f.apply(&mut b) }),
    atk("double spend in a block", &["file.new"], |f| { let ((d, s), (e, t)) = (f.honest(4), f.honest(4)); let mut b = f.block(&[d.tx, e.tx], &[s, t].concat()); f.apply(&mut b) }),
    atk("double spend in a cell", &["file.new"], |f| { let a = f.a; let mut d = f.draft(&[(a, Some(f.n[4]), a, K), (a, Some(f.n[4]), a, K)]); let q = f.one(&d, a); f.go(&mut d, &q) }),
    atk("zero nf", &["file.nonzero", "spend.nf"], |f| { let a = f.a; let mut d = f.draft(&[(a, Some(f.n[4]), a, K), (a, None, a, 0)]); f.set_nf(&mut d, 1, Z); let q = f.one(&d, a); f.go(&mut d, &q) }),
    atk("pool counter", &["counter", "end.u"], |f| { let a = f.a; let mut d = f.w.draft(xin(&[], &[6 * K]), &[(a, None, a, K), (a, None, a, 0)]); let q = f.one(&d, a); f.go(&mut d, &q) }),
    atk("fee spent again", &["file.fee.leaf"], |f| { let (d, s) = f.honest(4); f.w.mine(vec![], &[d.tx], &s).unwrap(); f.w.ripen(); let a = f.a; let mut e = f.draft(&[(a, Some(d.outs[0]), a, K / 2), (a, None, a, 0)]); let q = f.one(&e, a); f.go(&mut e, &q) }),
    atk("mint read as proved", &["file.mint.mode"], |f| { let a = f.a; let h = f.w.held(a, K); let m = f.w.mint_of(h.note.cm(), 1); f.w.mine(vec![m], &[], &[]).unwrap(); f.w.ripen(); let mut d = f.draft(&[(a, Some(h), a, K), (a, None, a, 0)]); let q = f.one(&d, a); f.go(&mut d, &q) }),
    atk("twin mints", &["file.mint.pos"], |f| { f.cb(|t, f| mints(t, f, &[5, 5]))?; let l = &f.w.c.blocks.last().unwrap().leaves; if l[0] == l[1] { Ok(()) } else { Err(vec!["distinct"]) } }),
    atk("blocked after a reorg", &["reorg.xb"], |f| { let (d, s) = f.honest(4); let t = f.w.c.tip(); f.w.mine(vec![], &[d.tx.clone()], &s).unwrap(); f.w.c.rewind(t); if f.w.c.conflicts(&d.tx) { Ok(()) } else { Err(vec!["free"]) } }),
    atk("orphaned anchor", &["stamps.covered"], |f| { let (d, s) = f.honest(4); f.w.c.rewind(0); let m = f.w.mint_of(Z, K); f.w.mine(vec![m], &[], &[]).unwrap(); f.w.ripen(); let mut b = f.block(&[d.tx], &s); f.apply(&mut b) }),
    atk("cells of two versions", &["stamps.verify"], |f| { let a = f.a; let mut d = f.draft(&[(a, Some(f.n[4]), a, K), (a, None, a, 0), (a, None, a, 0), (a, None, a, 0)]); let q = f.one(&d, a); let x = f.wits(&mut d, &q); let s = f.w.prove(&x)?; let y = f.wits(&mut d, &q); let t = f.w.prove(&y)?; let mut b = f.block(&[d.tx], &t); b.stamps[0].1 = s[0].bytes.clone(); f.apply(&mut b) }),
    atk("same bytes 2,048 blocks later", &["stamps.covered"], |f| { let (d, s) = f.honest(4); f.w.skip(2048); let mut b = f.block(&[d.tx], &s); f.apply(&mut b) }),
    atk("no stamp", &["stamps.covered"], |f| hb(f, |b, _| b.stamps.clear())), atk("useless stamp", &["stamps.useful"], |f| hb(f, |b, _| b.stamps.push(b.stamps[0].clone()))),
    atk("deep reorg", &["fin"], |f| { f.w.skip(128); f.w.c.clone().reorg(18).unwrap(); f.w.c.reorg(17).map_err(|e| vec![e]) }),
    atk("three seals", &["stamps.count"], |f| { let a = f.a; let mut v: Vec<In> = vec![(a, None, a, 0); 6]; v[0] = (a, Some(f.n[4]), a, K); let mut d = f.draft(&v); let q = f.one(&d, a); let x = f.wits(&mut d, &q); let s: Vec<St> = f.w.prove(&x)?.iter().map(|s| f.w.ps.seal(s).unwrap()).collect(); let mut b = f.block(&[d.tx], &s); f.apply(&mut b) }),
    Atk { par: |p| p.max_stamps = 20, ..atk("stamp bytes", &["stamps.bytes"], |f| hb(f, |_, _| ())) },
    atk("long map", &["stamps.maps"], |f| { let (d, s) = f.honest(4); let g = f.w.ps.seal(&f.w.ps.and(&vec![s[0].clone(); 600]).unwrap()).unwrap(); let mut b = f.block(&[d.tx], &s); b.stamps = vec![(vec![0; 600], g.bytes)]; f.apply(&mut b) }),
    atk("items with pruning off", &["excl.off"], |f| hb(f, |b, _| b.items = vec![1])), atk("paths with pruning off", &["excl.off"], |f| hb(f, |b, _| b.xpaths = vec![vec![1]])),
    atk("long paths", &["excl.off", "stamps.paths"], |f| hb(f, |b, _| b.xpaths = vec![vec![1; 65537]])), atk("padded map list", &["excl.shape"], |f| hb(f, |b, _| b.xmap = vec![vec![]])),
    atk("trailing byte", &["form.canonical"], |f| hb(f, |b, _| b.txs[1].push(0))), atk("long m", &["form.canonical"], |f| hb(f, |b, _| { b.txs[1].splice(10..11, [253, 1, 0]); })),
    atk("burn claimed", &["form.burn"], |f| hb(f, |_, _| ())), atk("coinbase overpaid", &["form.coinbase.sum"], |f| f.cb(|t, _| t.x.outs[0].amt += 1)), atk("coinbase underpaid", &["form.coinbase.sum"], |f| f.cb(|t, _| t.x.outs[0].amt -= 1)), atk("free mint", &["form.coinbase.sum"], |f| f.cb(|t, f| t.mints.push(f.w.mint_of(Z, K)))),
    atk("17 mints", &["form.mint.count"], |f| f.cb(|t, f| mints(t, f, &[1; 17]))), atk("zero mint", &["form.mint.min"], |f| f.cb(|t, f| mints(t, f, &[0]))), atk("negative mint", &["form.mint.max"], |f| f.cb(|t, f| mints(t, f, &[K.wrapping_neg()]))),
    atk("mint outside the coinbase", &["form.mint.coinbase"], |f| plain(f, xin(&[coin()], &[5]), |t, f| t.mints.push(f.w.mint_of(Z, 9)))),
    atk("coinbase input", &["form.coinbase.empty"], |f| f.cb(|t, f| { t.x.ins.push(coin()); t.x.outs[0].amt += K; f.xsign(t, ALL); })), atk("coinbase height", &["form.coinbase.height"], |f| f.cb(|t, _| t.x.expiry += 1)),
    atk("no input", &["pub.nonempty"], |f| plain(f, xin(&[], &[0]), |_, _| ())), atk("X total", &["pub.range"], |f| { let c = big(f); plain(f, xin(&c, &[1 << 50, 1 << 50]), |_, _| ()) }), atk("X value", &["pub.value"], |f| plain(f, xin(&[coin()], &[K + 1]), |_, _| ())),
    atk("X twice", &["pub.once"], |f| plain(f, xin(&[coin(); 2], &[2 * K]), |_, _| ())),
    atk("X unsigned", &["pub.auth"], |f| deposit(f, xin(&[coin()], &[]), ALL, |d, _| d.tx.xauth[0].1 = Z)), atk("X expired", &["pub.expiry"], |f| deposit(f, X { expiry: 5, ..xin(&[coin()], &[]) }, ALL, |_, _| ())), atk("X locked", &["pub.lock"], |f| deposit(f, X { lock: 99, ..xin(&[coin()], &[]) }, ALL, |_, _| ())),
    atk("cells stripped from a deposit", &["pub.auth"], |f| { let a = f.a; let mut d = f.w.draft(xin(&[coin()], &[1]), &[(a, None, a, K - 1), (a, None, a, 0)]); f.xsign(&mut d.tx, 2); d.tx.cells.clear(); let mut b = f.block(&[d.tx], &[]); f.apply(&mut b) }),
    atk("weak hash type", &["form.sighash.all"], |f| deposit(f, xin(&[coin()], &[9]), 2, |d, f| { d.tx.x.outs[0].script = Z; f.w.rehash(d); })),
    atk("cells added to a public input", &["form.sighash.all", "id.other"], |f| deposit(f, xin(&[coin()], &[]), 2, |d, f| { let mut t = Tx { x: xin(&[coin()], &[9]), ..Default::default() }; f.xsign(&mut t, 2); d.tx.xauth = t.xauth; })),
    atk("X items unpaid", &["fee.nx"], |f| { let a = f.a; let mut d = f.w.draft(xin(&[], &[K - 10_000]), &[(a, Some(f.n[4]), a, 10_000), (a, None, a, 0)]); let q = f.one(&d, a); f.go(&mut d, &q) }),
    atk("expiry marks", &["form.lock"], |f| direct(f, |t, _| t.x.expiry = 99)), atk("lengths", &["form.lengths"], |f| direct(f, |t, _| t.cells[0].mem.clear())), atk("2,049 cells", &["form.m"], |f| direct(f, |t, _| (t.cells, t.links) = (vec![t.cells[0].clone(); 2049], vec![Z; 2048]))),
    Atk { par: |p| p.bx = (1 << 36) - 1, ..atk("phi range", &["form.phi"], |f| direct(f, |t, _| t.x = xin(&[], &[1; 32769]))) },
    atk("pool counter on this block's mints", &["counter", "end.u"], |f| { let a = f.a; let mut d = f.w.draft(xin(&[], &[6 * K]), &[(a, None, a, K), (a, None, a, 0)]); let q = f.one(&d, a); let x = f.wits(&mut d, &q); let s = f.w.prove(&x)?; let m = f.w.mint_of(Z, K); f.w.mine(vec![m], &[d.tx], &s).map_err(|e| vec![e]) }),
    atk("pub range", &["form.pub"], |f| direct(f, |t, f| { t.x = xin(&big(f), &[]); f.xsign(t, ALL); })),
    atk("old anchor", &["anchor.old"], |f| { f.w.skip(54); at(f, 8) }), atk("young anchor", &["anchor.young"], |f| { f.w.skip(7); at(f, 16) }), Atk { par: |p| p.forks.push((16, 9)), ..atk("anchor below the branch", &["anchor.branch"], |f| at(f, 8)) },
    Atk { par: |p| p.max_bytes = 10_000, ..atk("X bytes", &["form.bytes"], |f| plain(f, xin(&[coin()], &[1; 250]), |_, _| ())) },
    Atk { par: |p| (p.dblk, p.dglo) = if KEYED { (3, 19) } else { (5, 31) }, ..atk("cell budget", &["form.cells"], |f| { let a = f.a; let mut v: Vec<In> = vec![(a, None, a, 0); 18]; v[0] = (a, Some(f.n[4]), a, K); let mut d = f.draft(&v); let q = f.one(&d, a); f.go(&mut d, &q) }) } ];
    for (i, n) in ["head.prev", "head.count", "head.txids", "head.wtxids", "head.evidence", "head.durable", "head.ctx", "head.cs"].into_iter().enumerate() { l.push(atk("header field", &[n], move |f| { let mut b = f.block(&[], &[]); let h = &mut b.hdr;
        if i == 1 { h.ntx += 1 } else { [&mut h.prev, &mut [0; 4], &mut h.txids, &mut h.wtxids, &mut h.evidence, &mut h.durable, &mut h.ctx, &mut h.cs][i][0] ^= 1 } f.w.c.apply(f.w.ps.v(), &b).map_err(|e| vec![e]) })); } l }

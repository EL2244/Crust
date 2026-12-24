use base::*; use certificate::{recursion::*, shard::*, *}; use payment::{ledger::*, schedule::{self, Params}, tile::*};
struct Env { p: Params, c: Certifier, n: schedule::Node, inp: Vec<Key>, e: [(Dg, u64); 2], keys: Vec<Key> }
/// 5 shards (two levels); keys with ties on one to four words
fn env() -> Env { let p = Params::short(4, [3, 2, 4, 6, 5]); let mut r = Rng::new(3); let mut keys: Vec<Key> = (0..66).map(|_| r.dg()).collect();
    keys[1][0] = keys[0][0]; keys[3] = [keys[2][0], keys[2][1], keys[3][2], keys[3][3]]; keys[5] = keys[4]; keys[7] = [keys[6][0], keys[6][1], keys[6][2], keys[7][3]]; let mut inp = keys[..29].to_vec(); inp.resize(32, KMAX); inp.extend(&keys[29..]); inp.resize(72, KMAX);
    let s = [7; 4]; Env { n: p.node(3), p, c: Certifier::new(TEST), e: [(s, 5), (absorb(s, &inp), 14)], inp, keys } }
impl Env { fn arr(&self) -> Vec<Key> { Tile::build(&self.p, &self.n, 0, 3, self.keys.clone()).arr }
    fn root(&self, js: &[Job]) -> Dg { let mut l = vec![]; for j in js { let mut o = j.out.clone(); o.resize(19, KMAX); for q in 0..9 { let mut k = o[2 * q..2 * q + 3].to_vec(); if let Some((a, x)) = j.gap { if a == q { k[0] = x } } l.push(leaf_hash(&k)); } } payment::tree::Tree::new(D_TILE, 0, 5, l).root() }
    fn jobs(&self, inp: &[Key], arr: &[Key]) -> Vec<Job> { self.c.jobs(self.e[0].0, inp, arr, [0; 6]) }
    fn proofs(&self, js: &[Job], root: &Dg) -> Vec<Agg> { let g = gamma(&self.n, root, &self.e, &Z); js.iter().map(|j| self.c.prove(&Job { g: if j.g == [0; 6] { g } else { j.g }, ..j.clone() }, true).unwrap()).collect() }
    fn ok(&self, root: &Dg, b: &[u8]) -> bool { self.c.verify(&self.p, &self.n, root, &self.e, &Z, b) }
    /// accepted although the root is not the canonical one
    fn wins(&self, root: &Dg, v: Vec<Agg>) -> bool { assert!(*root != self.root(&self.jobs(&self.inp, &self.arr()))); self.ok(root, &self.c.finish(v, true).unwrap()) }
    fn go(&self, js: Vec<Job>) -> bool { let r = self.root(&js); self.wins(&r, self.proofs(&js, &r)) }
    fn without_key(&self, i: usize) -> Vec<Key> { let mut a = self.arr(); a.remove(i); a }
    fn swap(&self, pred: impl Fn(&Key, &Key) -> bool, h: Option<[u64; 3]>) -> bool { let mut a = self.arr(); let i = (2..66).find(|i| pred(&a[i + 1], &a[*i])).expect("pair"); a.swap(i, i + 1); let mut js = self.jobs(&self.inp, &a); js[i / 18].hint = h.map(|h| (i % 18, h)); self.go(js) } }
use prover::field::{kinv, kmul, F};
fn attack(name: &str, e: &Env) -> bool { let (arr, inp) = (e.arr(), e.inp.clone()); let drop_in = |k: &Key| inp.iter().map(|x| if x == k { KMAX } else { *x }).collect::<Vec<_>>(); let pos = |k: &Key| arr.iter().position(|x| x == k).unwrap();
    match name {
    "cert.n.product" => e.go(e.jobs(&inp, &e.without_key(40))),
    "cert.n.product/added" => { let mut a = arr.clone(); a.insert(40, [a[40][0], 0, 0, 0]); e.go(e.jobs(&inp, &a)) }
    "cert.n.product/changed" => { let mut a = arr.clone(); a[40][2] ^= 1; e.go(e.jobs(&inp, &a)) }
    "cert.n.end" => e.go(e.jobs(&drop_in(&arr[40]), &e.without_key(40))),
    "cert.n.start" => { let mut a = arr.clone(); a.retain(|k| !inp[..16].contains(k)); let mut js = e.jobs(&inp, &arr); js.remove(0); for (i, j) in e.jobs(&inp, &a).into_iter().take(4).enumerate() { js[i].out = j.out; } e.go(js) }
    "cert.n.first" => { let mut a = arr.clone(); a[0] = [0, 0, 0, 5]; e.go(e.jobs(&inp, &a)) }
    "cert.n.root" => { let r = e.root(&e.jobs(&inp, &e.without_key(40))); e.wins(&r, e.proofs(&e.jobs(&inp, &arr), &r)) }
    "cert.n.gamma" => { let mut a = arr.clone(); a[40][0] ^= 1; let mut js = e.jobs(&inp, &a); for j in &mut js { j.g = [1, 2, 3, 0, 0, 0]; } e.go(js) }
    "cert.n.gamma+cert.n.nonzero" => { let mut js = e.jobs(&inp, &e.without_key(40)); for j in &mut js { j.g[..3].copy_from_slice(&arr[9][1..]); } e.go(js) }
    // challenge known before the root: move one key and solve for another
    "cert.n.gamma.root" => { let g = gamma(&e.n, &Z, &e.e, &Z); let f = |k: Key| F([g[0] ^ k[1], g[1] ^ k[2], g[2] ^ k[3]]) + F([g[3], g[4], g[5]]).mulk(k[0]); let mut a = arr.clone(); let p = f(a[40]) * f(a[41]); a[40][2] ^= 1; let l = (p * f(a[40]).inv() + f([a[41][0], 0, 0, 0])).0; a[41][1..].copy_from_slice(&l); a.sort(); e.go(e.jobs(&inp, &a)) }
    "cert.n.proof" => { let js = e.jobs(&inp, &e.without_key(40)); let r = e.root(&js); let mut w = words(&e.c.finish(e.proofs(&js, &r), true).unwrap()); w.copy_within(25..28, 28); e.ok(&r, &bytes(&w)) }
    // shards proved under a circuit that lacks a check
    "cert.n.decide" => { let bad = without(&["shard.sorted"], || Certifier::new(TEST)); let mut a = arr.clone(); a.swap(40, 41); let js = e.jobs(&inp, &a); let r = e.root(&js); let g = gamma(&e.n, &r, &e.e, &Z); let mut f = Certifier::new(TEST);
        let mut ci = bad.r.c[1].clone().unwrap(); ci.vk = e.c.r.c[1].as_ref().unwrap().vk; f.r.c[1] = Some(ci); let v = without(&["shard.sorted"], || js.iter().map(|j| f.prove(&Job { g, ..j.clone() }, true).unwrap()).collect()); e.ok(&r, &f.finish(v, true).unwrap()) }
    "shard.sorted" => e.swap(|a, b| a[0] != b[0], None),
    "shard.eq0" => e.swap(|a, b| a[0] != b[0] && a[1] < b[1], Some([1, 0, 0])),
    "shard.eq1" => { let mut e2 = env(); e2.keys[1][2] = if e2.keys[0][1] < e2.keys[1][1] { 0 } else { !0 }; e2.inp[1] = e2.keys[1]; e2.e[1].0 = absorb(e2.e[0].0, &e2.inp); e2.swap(|a, b| a[0] == b[0] && a[1] != b[1], Some([1, 1, 0])) }
    "shard.strict" => e.swap(|a, b| a[0] == b[0] && a[1] != b[1], Some([0; 3])),
    "shard.e1.bit" => { let i = pos(&e.keys[0]).max(pos(&e.keys[1])); e.swap(|a, b| a[0] == b[0] && a[1] != b[1], Some([kmul(arr[i][0], kinv(arr[i][0] ^ arr[i][1])), 0, 0])) }
    "shard.top" => { let mut a = arr.clone(); a[40][0] ^= 1; e.go(e.jobs(&inp, &a)) }
    "shard.eq2" => { let mut e2 = env(); e2.keys[3][3] = if e2.keys[2][2] < e2.keys[3][2] { 0 } else { !0 }; e2.inp[3] = e2.keys[3]; e2.e[1].0 = absorb(e2.e[0].0, &e2.inp); e2.swap(|a, b| a[..2] == b[..2] && a[2] != b[2], Some([1; 3])) }
    "shard.e2.bit" => { let i = pos(&e.keys[2]).max(pos(&e.keys[3])); e.swap(|a, b| a[..2] == b[..2] && a[2] != b[2], Some([1, kmul(arr[i][1], kinv(arr[i][1] ^ arr[i][2])), 0])) }
    "shard.e2.e1" | "shard.e3.e2" => { let mut e2 = env(); let (i, j) = (inp.iter().position(|k| *k == arr[41]).unwrap(), e.keys.iter().position(|k| *k == arr[41]).unwrap()); let q = 1 + (name == "shard.e3.e2") as usize; let mut k = arr[41]; (k[q], k[q + 1]) = (arr[40][q], k[0] ^ arr[40][q]); (e2.inp[i], e2.keys[j]) = (k, k); e2.e[1].0 = absorb(e2.e[0].0, &e2.inp); e2.swap(|a, _| *a == k, Some([0, 2 - q as u64, q as u64 - 1])) }
    "shard.overlap" => { let mut js = e.jobs(&inp, &arr); js[1].gap = Some((4, arr[20])); e.go(js) }
    "shard.link" => { let mut js = e.jobs(&inp, &e.without_key(pos(&inp[16]))); let t = absorb(js[1].st, &inp[16..24]); js[1].inp[0] = KMAX; js[1].link = Some((4, t)); e.go(js) }
    "comb.chain" => { let mut js = e.jobs(&inp, &e.without_key(pos(&inp[16]))); js[1].inp[0] = KMAX; e.go(js) }
    "comb.chain/repeat" => { let mut a = arr.clone(); a.retain(|k| !inp[32..48].contains(k)); a.extend(&inp[16..29]); a.sort(); let mut js = e.jobs(&inp, &a); (js[2].st, js[2].inp) = (js[1].st, js[1].inp.clone()); e.go(js) }
    "comb.edge" => { let mut js = e.jobs(&inp, &arr); js[1].out[0] = arr[10]; e.go(js) }
    "comb.edge/order" => { let mut js = e.jobs(&inp, &arr); let t = js[1].out.clone(); js[1].out = js[2].out.clone(); js[2].out = t; e.go(js) }
    "comb.gamma+cert.n.nonzero" => { let mut js = e.jobs(&inp, &e.without_key(40)); js[4].g = [!0, !0, !0, 0, 0, 0]; e.go(js) }
    "comb.off.max" => { let js = e.jobs(&inp, &arr); let mut lay = js.clone(); lay.insert(2, Job::default()); let r = e.root(&lay); let v = e.proofs(&js, &r); e.wins(&r, vec![e.c.merge(&v[..2], true).unwrap(), e.c.merge(&v[2..], true).unwrap()]) }
    "comb.level" => { let js = e.jobs(&inp, &arr); let m = |r: &Dg| { let v = e.proofs(&js, r); let b = e.c.merge(&v[3..], true).unwrap(); e.c.merge(&[e.c.merge(&v[..3], true).unwrap(), e.c.merge(&[b], true).unwrap()], true).unwrap() };
        let pad = payment::tree::pads(D_TILE, 5); let r = h3(app(D_TILE, 5), &m(&Z).pay[8..12].try_into().unwrap(), &pad[4], &pad[4]); e.wins(&r, vec![m(&r)]) }
    "cert.n.height" | "comb.height.less" => { let js = e.jobs(&inp, &arr); let r = e.root(&js); let v = e.proofs(&js, &r); let v = [e.c.merge(&v[..3], true).unwrap(), e.c.merge(&v[3..], true).unwrap()];
        e.ok(&r, &e.c.finish(vec![step(&e.c.r, 3, &[&v[0], &v[1], &v[1]], &[1, 1], if name == "cert.n.height" { 12 } else { 1 }, true).unwrap()], true).unwrap()) }
    _ => unreachable!() } }
#[test] fn mutation() { let full = env();
    for a in ["cert.n.product", "cert.n.product/added", "cert.n.product/changed", "cert.n.end", "cert.n.start", "cert.n.first", "cert.n.root", "cert.n.gamma", "cert.n.gamma+cert.n.nonzero", "cert.n.gamma.root", "cert.n.proof", "cert.n.decide", "cert.n.height", "shard.sorted", "shard.eq0", "shard.eq1", "shard.strict", "shard.e1.bit", "shard.e2.e1", "shard.e3.e2", "shard.e2.bit", "shard.eq2", "shard.top",
        "shard.overlap", "shard.link", "comb.chain", "comb.chain/repeat", "comb.edge", "comb.edge/order", "comb.gamma+cert.n.nonzero", "comb.off.max", "comb.level", "comb.height.less"] {
        let (x, y) = (attack(a, &full), without(&a.split('/').next().unwrap().split('+').collect::<Vec<_>>(), || attack(a, &env()))); println!("{a}: full {x}, deleted {y}"); assert!(!x && y, "{a}"); for n in a.split('+').filter(|n| *n != a) { assert!(!without(&[n], || attack(a, &env())), "{n}"); } }
    println!("{:?}", seen()); }
#[test] fn honest() { let e = env(); let js = e.jobs(&e.inp, &e.arr()); let r = e.root(&js); assert_eq!(r, Tile::build(&e.p, &e.n, 0, 3, e.keys.clone()).rec.root); let b = e.c.finish(e.proofs(&js, &r), false).unwrap(); assert!(e.ok(&r, &b));
    assert!(!e.c.verify(&e.p, &e.p.node(5), &r, &e.e, &Z, &b) && !e.c.verify(&e.p, &e.n, &r, &e.e, &[1; 4], &b)); for i in (0..b.len()).step_by(b.len() / 150) { let mut x = b.clone(); x[i] ^= 4; assert!(!e.ok(&r, &x)); } for n in [0, 8, 300, b.len() - 8, b.len() - 1] { assert!(!e.ok(&r, &b[..n])); } assert!(!e.ok(&r, &[&b[..], &[0; 8]].concat()));
    for n in [0, 1, 16, 17, 48, 145] { let mut g = Rng::new(n); let k: Vec<Key> = (0..n).map(|_| [g.below(4), g.below(3), g.below(2), g.below(9)]).collect(); let mut i = k.clone(); i.resize((k.len() + 7) / 8 * 8, KMAX); let mut p = e.p.clone(); p.dtile = 4; let t = Tile::build(&p, &e.n, 0, 3, k.clone()); let s = [(Z, 0), (absorb(Z, &i), i.len() as u64 / 8)];
        let f = native::build(4, NULL, [&[[0; 4]][..], &k].concat()); assert!(f.rec.root == t.rec.root && f.tree.lv == t.tree.lv);
        let v = e.c.jobs(Z, &i, &t.arr, gamma(&e.n, &t.rec.root, &s, &Z)).iter().map(|j| e.c.prove(j, false).unwrap()).collect(); assert!(e.c.verify(&p, &e.n, &t.rec.root, &s, &Z, &e.c.finish(v, false).unwrap())); } }

use prover::{circuit::*, prove::*};
fn both(name: &str, f: impl Fn() -> bool) { let (a, b) = (f(), without(&[name], &f)); println!("{name}: full {a} deleted {b}"); assert!(!a && b); }
/// a non-bit third selector is refused
#[test] fn selector_bit() { for h in [kinv(2), 1 ^ kinv(2)] { assert!(!env().swap(|a, b| a[..3] == b[..3] && a[3] != b[3], Some([1, 1, h]))); } }
#[test] fn acc() { both("agg.acc", || { let mut e = env(); let root = [6; 4]; let real = e.c.r.c[1].clone().unwrap(); let end = absorb(e.e[1].0, &vec![KMAX; 8]);
    let pay = [&e.e[0].0[..], &end, &root, &Z, &[0; 4], &KMAX, &[1; 6], &gamma(&e.n, &root, &e.e, &Z), &[5]].concat(); let d = hchain("cpay", D_CERT, &pay); let ci = Circuit { vk: real.vk, ..Circuit::empty(&real.sh) };
    let mut c = Cx::new(Mode::Witness, &real.sh); for i in 0..4 { let w = c.ck(d[i]); c.public(1 + i, &w); } let f = Agg { proof: prove_dbg(&ci, &real.vk, c.finish().0, &Z, false, &mut Dbg::default()).unwrap(), pay, acc: vec![], id: 0, height: 0 };
    e.c.r.c[0] = Some(ci); let w = step(&e.c.r, 5, &[&f], &[], 1, true).unwrap(); e.c.r.c[0] = None; let t = step(&e.c.r, TERM, &[&w], &[], 2, true).unwrap(); e.ok(&root, &bytes(&[&[2][..], &t.pay, &t.acc, &t.proof].concat())) }); }
#[test] fn child_bit() { both("comb.on.bit", || { let e = env(); let js = e.jobs(&e.inp, &e.arr()); let v = e.proofs(&js, &e.root(&js)); verify_agg(&e.c.r, &step(&e.c.r, 2, &[&v[3], &v[4], &v[4]], &[1, 5, 0], 1, true).unwrap()) }); }
#[test] fn key() { both("comb.key", || { let mut e = env(); let js = e.jobs(&e.inp, &e.arr()); let r = e.root(&js); let v = e.proofs(&js, &r); let k = e.c.r.key; e.c.r.key = [6; 4]; let m = [e.c.merge(&v[..3], true).unwrap(), e.c.merge(&v[3..], true).unwrap()]; let m = e.c.merge(&m, true).unwrap();
    let ci = e.c.r.c[4].clone().unwrap(); let mut c = Cx::new(Mode::Witness, &ci.sh); let mut w = build(&mut c, &e.c.r, true, 4, &[&m], &[], 3); w.proof = prove_dbg(&ci, &k, c.finish().0, &Z, false, &mut Dbg::default()).unwrap(); e.c.r.key = k;
    set_hints(vec![("key", vec![6; 4])]); let t = step(&e.c.r, TERM, &[&w], &[], 4, true).unwrap(); set_hints(vec![]); e.ok(&r, &bytes(&[&[4][..], &t.pay, &t.acc, &t.proof].concat())) }); }
#[test] fn tiling() { let e = env(); let js = e.jobs(&e.inp, &e.arr()); let r = e.root(&js); let v = e.proofs(&js, &r);
    // hole between the last real shard and the all-ones shard: same root, alternative layout, accepted
    let m = [e.c.merge(&v[..3], true).unwrap(), step(&e.c.r, 2, &[&v[3], &v[4], &v[4]], &[1, 0, 1], 1, true).unwrap()]; assert!(e.ok(&r, &e.c.finish(m.to_vec(), true).unwrap()));
    // an extra shard of padding
    let mut j6 = js.clone(); j6.push(Job { st: absorb(e.e[1].0, &vec![KMAX; 8]), ..Default::default() }); assert!(!e.ok(&r, &e.c.finish(e.proofs(&j6, &r), true).unwrap()));
    // a pad traded for a zero key
    let mut a = e.arr(); a.insert(1, [0; 4]); assert!(!e.go(e.jobs(&e.inp, &a)));
    // over-tall tree: only the true root is accepted
    let mut m = e.c.merge(&m, true).unwrap(); for _ in 0..3 { m = e.c.merge(&[m], true).unwrap(); } assert!(e.ok(&r, &e.c.finish(vec![m.clone()], true).unwrap()) && !e.ok(&m.pay[8..12].try_into().unwrap(), &e.c.finish(vec![m.clone()], true).unwrap())); }
#[test] fn length() { let e = env(); let t = Tile::build(&e.p, &e.n, 0, 3, vec![]); let s = [(Z, 0), (Z, 0)]; let v = e.c.prove(&e.c.jobs(Z, &[], &t.arr, gamma(&e.n, &t.rec.root, &s, &Z))[0], false).unwrap();
    let mut n = 0; for cl in 0..40u64 { let c = [cl, 0, 0, 0]; let v = if cl == 0 { v.clone() } else { e.c.prove(&e.c.jobs(Z, &[], &t.arr, gamma(&e.n, &t.rec.root, &s, &c))[0], false).unwrap() }; for h in 1..4 { let w = step(&e.c.r, 5, &[&v], &[], h, false).unwrap(); for g in h + 1..12 { let x = step(&e.c.r, TERM, &[&w], &[], g, false).unwrap(); let b = bytes(&[&[g][..], &x.pay, &x.acc, &x.proof].concat()); n += 1;
        if b[b.len() - 1] == 0 { println!("tries {n}"); both("cert.n.length", || e.c.verify(&e.p, &e.n, &t.rec.root, &s, &c, &b[..b.len() - 1])); return; } } } } panic!("no proof ends in a zero byte"); }
/// The script that finds proximity certificates has the parameters used here.
#[test] fn every_tile_shape_has_a_certificate() { let lines: Vec<&str> = include_str!("../../certificates.out").lines().collect();
    for sh in FULL.sh.map(Shape::parse) { let head = format!("nb {}, n_fin {}, ", sh.nb, sh.nfin); assert!(sh.lanes == 1 && (0..lines.len()).any(|i| lines[i].contains(&head) && sh.lv.iter().enumerate().all(|(j, l)| lines[i + 1 + j].contains(&format!("level ({}, {}, {}, {})", l.k, l.d, l.t, l.g))))); } }

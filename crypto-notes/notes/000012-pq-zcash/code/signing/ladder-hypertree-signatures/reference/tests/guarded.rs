use ladder::hash::*; use ladder::signer::{guarded::*, *};
const PATH: Dg = [1, 0, 0, 0];
fn main_set(share: bool) -> Scheme { Scheme { s: Set::coded(&[10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], 4, 75, 8), share } }
fn small() -> Vec<Scheme> { [(Set::coded(&[2, 3, 2], 2, 20, 4), false), (Set::coded(&[2, 3, 2], 2, 20, 4), true), (Set::skip(&[2, 3, 2], 2, 20, 4), false), (Set::uncoded(&[2, 3, 2], 2, 20, 4), false)].map(|(s, share)| Scheme { s, share }).to_vec() }
fn name(c: &Scheme) -> String { format!("{} rows per ladder, shared roots {}", c.s.v + 1, c.share) }
fn req(k: &(Dg, Dg, Vec<[u64; 2]>), m: Dg, stop: usize) -> Request { Request { path: PATH, ak: k.0, tau: k.1, m, stop: Some(stop) } }
/// Signatures verify in the stated number of calls, and a change to any row, key bit or message is refused.
#[test] fn full_size() { for share in [false, true] { let c = main_set(share); let g = Guarded::new([2, 7, 7, 7], &c, 1 << 16); let k = g.keygen(&PATH, [3; 4]); let m = [5; 4];
    let o = g.session(&req(&k, m, 0), &|| m, true, [4; 4], &[]).unwrap(); let sg = c.expand(&k.0, &m, &o.out, &k.2); assert_eq!(count(|| c.verify(&k.0, &m, &sg)), (true, c.rows() as u64)); assert_eq!(verify(&c.s, &k.0, &m, &sg), !share); assert!(!c.verify(&k.0, &[6; 4], &sg));
    assert_eq!(o.out, g.session(&req(&k, m, 0), &|| m, true, [9; 4], &[]).unwrap().out); let mut n = 0;
    for i in 0..c.rows() - 1 { for w in [i % 3, 3 + i % 8, 3 + (i + 3) % 8] { let mut a = sg.clone(); { let mut v: Vec<&mut Row> = a.segs.iter_mut().flat_map(|x| x.sel.iter_mut().chain(x.lad.iter_mut())).chain(a.bot.iter_mut()).collect(); if w < 3 { v[i].0[w] ^= 2 } else { v[i].1[w - 3] ^= 2 } } assert!(!c.verify(&k.0, &m, &a)); n += 1; } }
    for b in 0..256 { let mut ak = k.0; ak[b / 64] ^= 1 << (b % 64); assert!(!c.verify(&ak, &m, &sg)); n += 1; }
    for stop in [1, 4] { let p = g.session(&req(&k, m, stop), &|| m, true, [4; 4], &[]).unwrap().out; assert!(o.out.starts_with(&p) && !p.is_empty()); }
    println!("shared roots {share}: rows {}, changes refused {n}", c.rows()); } }
/// No approval, a wrong token, or tries used up: nothing or a prefix leaves, in the same number of calls.
#[test] fn refusals() { for c in small() { let mut g = Guarded::new([3; 4], &c, 1 << 15); let k = g.keygen(&PATH, [3; 4]); let m = [1; 4]; let q = req(&k, m, 0);
    let (o, n) = count(|| g.session(&q, &|| m, true, Z, &[]).unwrap()); assert!(c.verify(&k.0, &m, &c.expand(&k.0, &m, &o.out, &k.2))); assert_eq!(n, 2 * g.calls[0]);
    assert!(g.session(&q, &|| m, false, Z, &[]).is_none() && g.session(&Request { stop: None, ..q }, &|| m, false, Z, &[]).is_none());
    let (p, t) = count(|| g.session(&Request { tau: Z, ..q }, &|| m, true, Z, &[]).unwrap()); assert!(p.out.is_empty() && t == n);
    assert!(g.session(&q, &|| [2; 4], true, Z, &[]).unwrap().out.is_empty());
    for t0 in [1, 10, 300, 1000, 2000] { g.t0 = t0; let (p, t) = count(|| g.session(&q, &|| m, true, Z, &[]).unwrap()); assert!(o.out.starts_with(&p.out) && o.times.starts_with(&p.times) && t == n); } } }
/// One fault per session: the output is a prefix of the honest one, and its chunks leave at the honest call numbers.
#[test] fn faults() { for c in small() { let g = Guarded::new([6; 4], &c, 6000); let k = g.keygen(&PATH, [3; 4]); let mut r = Rng::new(1);
    let m = (0..).map(|i| [i; 4]).find(|m| { let o = g.session(&req(&k, *m, 0), &|| *m, true, Z, &[]).unwrap(); o.times.len() > 9 && o.out.len() == Guarded::new([6; 4], &c, 1 << 15).session(&req(&k, *m, 0), &|| *m, true, Z, &[]).unwrap().out.len() }).unwrap();
    for q in [req(&k, m, 0), Request { path: PATH, ak: Z, tau: Z, m: Z, stop: None }] { let run = |f: &[Glitch]| g.session(&q, &|| m, true, [8; 4], f).unwrap(); let (o, n) = count(|| run(&[]));
        let at = |p: usize, r: &mut Rng| { let mut f: Vec<Glitch> = (0..n / 2).step_by(5).map(|i| Glitch::Call(p, i + r.below(5), r.below(256) as u32)).collect(); f.extend((0..600).step_by(7).map(|i| Glitch::Item(p, i))); f.extend((0..1025).step_by(8).map(|b| Glitch::Request(p, b))); f.extend((0..256).step_by(8).map(|b| Glitch::Seed(p, b))); f };
        let mut fs = [at(0, &mut r), at(1, &mut r)].concat(); fs.push(Glitch::Gate); let mut cut = 0;
        for f in &fs { let p = run(&[*f]); assert!(o.out.starts_with(&p.out) && o.times.starts_with(&p.times), "{f:?}"); cut += (p.out.len() < o.out.len()) as u32; }
        let (mut same, mut all) = (0, 0); for f in at(0, &mut r).iter().step_by(9) { let two = match *f { Glitch::Call(_, i, b) => Glitch::Call(1, i, b), Glitch::Item(_, i) => Glitch::Item(1, i), _ => continue }; all += 1; same += !o.out.starts_with(&run(&[*f, two]).out) as u32; }
        println!("{}, {}: {} single faults, none leaves anything but a prefix at the honest times, {cut} cut the output; the same fault in both passes changes it in {same} of {all}", name(&c), if q.stop.is_some() { "signing" } else { "key generation" }, fs.len()); } } }
/// Prints, for the same build and for builds that deviate, whether the fingerprint differs and how many bytes a signing session releases, and how many of 64 stuck root bits the fingerprint sees (nothing is asserted).
#[test] fn builds() { let c = main_set(false); let g = Guarded::new([2, 7, 7, 7], &c, 1 << 16); let k = g.keygen(&PATH, [3; 4]); let ((f0, cs), n) = count(|| fingerprint(&c, g.v)); println!("public seed {} counters {cs:?} calls {n}", g.v);
    let rep = |nm: &str| println!("{nm}: fingerprint differs {}, bytes released {}", fingerprint(&c, g.v).0 != f0, g.session(&req(&k, Z, 0), &|| Z, true, Z, &[]).unwrap().out.len());
    rep("same build"); TAG.set(8 ^ 3); rep("node tag"); TAG.set(0); NORESET.set(true); rep("counter not reset"); NORESET.set(false);
    let mut hit = 0; for b in 0..64 { STUCK.set(1 << b); hit += (fingerprint(&c, g.v).0 != f0) as u32; } STUCK.set(0); println!("stuck bit in on-path root seen by the fingerprint: {hit} of 64"); }
/// Forcing a seed bit to 0 in one pass reveals the bit, by whether there is any output (short trees, one approved session per bit).
#[test] fn stuck_seed_bit() { let g = Guarded::new(Rng::new(4).dg(), &small()[0], 6000); let q = Request { path: PATH, ak: Z, tau: Z, m: Z, stop: None };
    let n: u32 = (0..256).map(|b| (g.session(&q, &|| Z, true, Z, &[Glitch::Seed(0, b)]).unwrap().out.is_empty() == (g.seed[b / 64] >> (b % 64) & 1 == 1)) as u32).sum(); println!("seed bits read: {n} of 256"); }

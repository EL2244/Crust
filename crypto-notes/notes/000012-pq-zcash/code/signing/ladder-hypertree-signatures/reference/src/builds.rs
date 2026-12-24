//! Deviating builds without a fingerprint, and the filler-key signer, on the main set.
use super::*;
fn main_set() -> Set { Set::coded(&[10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], 4, 75, 8) }
#[test] fn filler() { let s = main_set(); let k = Key::new(2, &s); let kk = k.dev.k(); let p = pid(&k.ak); let mut g = Rng::new(9); let (mut tot, mut ok) = (0, 0);
  let mut cur = k.cache.clone(); let mut lv = vec![]; for j in (0..5).rev() { let hi = 2 * (5 - j) as u32; let bs: Vec<Blk> = cur.chunks(4).map(|c| blk(c)).collect(); cur = bs.iter().enumerate().map(|(i, b)| lb(&up(&p, 0, 256 + j, (i as u128) << hi, &([0; 3], *b)))).collect(); lv.push(bs); }
  for i in 0..200u64 { let m = [i; 4]; let (sg, n) = count(|| { let mut r = uncounted(|| g.dg()); let d = loop { let d = digest(&r, &k.ak, &m); if bits(&d, 0, s.g0) == 0 { break d; } r[3] = r[3].wrapping_add(1); }; let idx = s.index(&d);
     let mut bot = vec![([0; 3], C); s.lp + 1]; for j in (1..=s.lp).rev() { let l = lb(&bo(&s, &p, j, s.win(&d, j), idx, &bot[j])); let c = s.digit(&d, j); bot[j - 1].1[2 * c] = l[0]; bot[j - 1].1[2 * c + 1] = l[1]; }
     let mut y = loop { let y = head(&s, &p, s.d(), idx, &bot[0]); if s.valid(&y) { break y; } bot[0].0[0] += 1; }; let mut segs = vec![Seg::default(); s.d()];
     for k in (0..s.d()).rev() { let at = idx >> s.below(k + 1); let e = s.pos(&y); let n = s.sel(k); let q = &mut segs[k]; q.lad = vec![([0; 3], C); e.len()]; q.sel = vec![([0; 3], C); n];
       if k == 0 { kk.ladder(0, &kk.top, at, |a, r, _| if let Some(i) = e.iter().position(|&z| z == a) { q.lad[i] = *r }); for j in 0..n { let (_, a) = s.step(0, at, j); q.sel[j].1 = lv[4 - j][(a >> (2 * (5 - j))) as usize]; } continue; }
       let mut l = s.build(|a, b| if let Some(i) = e.iter().position(|&z| z == a) { q.lad[i] = ([0; 3], *b); lb(&up(&p, k, a, at, &q.lad[i])) } else { [1, 1] });
       for j in (0..n).rev() { let (c, a) = s.step(k, at, j); q.sel[j].1[2 * c] = l[0]; q.sel[j].1[2 * c + 1] = l[1]; if j > 0 { l = lb(&up(&p, k, 256 + j, a, &q.sel[j])); } else { y = loop { let y = up(&p, k, 256, a, &q.sel[0]); if s.valid(&y) { break y; } q.sel[0].0[0] += 1; }; } } }
     Sig { r, segs, bot } }); tot += n; ok += verify(&s, &k.ak, &m, &sg) as u32; }
  println!("filler signer: {ok} of 200 verify, mean calls {}", tot / 200); assert_eq!(ok, 200); }
/// Without a fingerprint: patterns opened per level-0 ladder by a build that keeps the head counter between levels.
#[test] fn counter_kept() { let s = main_set(); let k = Key::new(2, &s); NORESET.set(true); assert_eq!(Key::new(2, &s).ak, k.ak); let kk = k.dev.k(); let (p, mut first) = (pid(&k.ak), 0);
  let mut seen = std::collections::HashMap::<u128, std::collections::HashSet<Vec<usize>>>::new();
  for i in 1..=1000u64 { let m = [i; 4]; let g = expand(&s, &k.ak, &m, &kk.pass(&k.ak, &m, None, 0, Fault::None).clear, &k.cache); assert!(verify(&s, &k.ak, &m, &g));
     let at = s.index(&digest(&g.r, &k.ak, &m)) >> s.below(1); seen.entry(at).or_default().insert(s.pos(&head(&s, &p, 1, at, &g.segs[1].sel[0])));
     if first == 0 && seen[&at].len() == 3 { first = i; println!("counter kept: first ladder with 3 patterns after {i} signatures"); }
     if i == 200 || i == 1000 { println!("counter kept, {i} verifying signatures: ladders with 2, 3, 4, 5 patterns {:?}", (2..6).map(|n| seen.values().filter(|v| v.len() == n).count()).collect::<Vec<_>>()); } } NORESET.set(false); }
/// Without a fingerprint: a build with another node tag accepts the token and opens ladder secrets off the honest patterns.
#[test] fn other_tag() { let s = main_set(); let k = Key::new(2, &s); let ses = || k.dev.session(&k.ak, Some(&k.tau), &|| [1; 4], 0, true, NF).unwrap(); let a = ses(); TAG.set(8 ^ 3); let b = ses(); TAG.set(0); assert!(b.out == b.clear);
  let off: Vec<_> = (0..s.d()).map(|l| b.xs.iter().filter(|x| x.0 >= b.cuts[l] && b.cuts.get(l + 1).is_none_or(|&e| x.0 < e) && a.xs.iter().all(|y| y.1 != x.1)).count()).collect(); println!("other node tag: off-pattern secrets per level {off:?}"); }

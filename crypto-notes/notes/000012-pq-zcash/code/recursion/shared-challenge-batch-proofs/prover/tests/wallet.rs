use shared_batch::{client::*, common::*, field::*, hash::*};
const P: Par = Par { d3: 4, d4: 4, t: 24, cp: 5, e: 4, g: 4, kap: 9, t2: 30, e2: 5, s0: 200, gmax: 2, seeded: false, shuffle: true };
fn f(i: u64) -> F { let d = h(1, &[i, 0, 0, 0], &[0; 8]); F([d[0], d[1], d[2]]) }
fn ch(r: u64) -> Vec<F> { if r == 6 { vec![f(100+r), f(200+r)] } else { vec![f(100+r)] } }
/// long: 10^6 pairs of challenges
#[test] #[ignore] fn span() { let mut bad = 0; let n = 1_000_000u64; for i in 0..n { let (l3, l4) = (lag(6, f(2*i+1000)), lag(5, f(2*i+1001)));
  let e: Vec<F> = (32..2048).map(|b| l3[b & 63] * l4[b >> 6]).collect(); if rank_f2(&e) != 192 { bad += 1; } } println!("span failures {} of {}", bad, n); }
#[test] fn repin() { let (z, x) = witness(&P, &[1, 1, 2, 3]); let (mut c, _) = Client::new(P, x, z, [1, 5, 5, 5], None);
  assert!(c.round(&(0..16).map(f).collect::<Vec<_>>()).is_none()); assert!(c.pin(&[3;4]).is_some()); assert!(c.round(&(0..17).map(f).collect::<Vec<_>>()).is_none());
  c.round(&(0..16).map(f).collect::<Vec<_>>()).unwrap(); for r in 2..8 { c.round(&ch(r)).unwrap(); }
  for _ in 0..500 { assert!(c.pin(&[4;4]).is_none()); assert!(c.round(&[f(1)]).is_none()); } println!("no second pin after step 7"); }
#[test] fn repin_abort() { let (z, x) = witness(&P, &[1, 1, 2, 3]); let (mut c, _) = Client::new(P, x, z, [1, 5, 5, 5], None);
  c.pin(&[3;4]); c.round(&(0..16).map(f).collect::<Vec<_>>()); c.round(&[f(20)]); c.round(&[f(21)]); c.round(&[F::k(omega(3))]); assert!(c.round(&[F::k(omega(5))]).is_none());
  for _ in 0..500 { assert!(c.round(&[f(1)]).is_none()); assert!(c.pin(&[4;4]).is_none()); assert!(c.open(&[1]).is_none()); } println!("dead after abort"); }

//! Derive: admission by rows, the tree generator and hedged draws.
use crate::circuit::*; use crate::field::*; use crate::hash::*; use crate::prove::*; use crate::reprove::*;
/// Test every row of the circuit on the generated wires; returns the number of failing glue rows and failing block rows.
pub fn rows(ci: &Circuit, wit: &mut Witness) -> (usize, usize) { use crate::block::*; use std::arch::x86_64::*;
    let sh = &ci.sh; let (st, zb, ln, k) = (sh.stride(), sh.zb(), sh.lanes, 1usize << ci.kb); let mut bad = (0, 0);
    for g in (zb..wit.used).step_by(64) { let n = 64.min(wit.used - g); let mut ab = vec![0u64; 64 * 2 * RW]; let mut z = vec![0u64; 64 * 200];
        for l in 0..n { let (mut a, mut b) = ([0; RW], [0; RW]); let w = &mut wit.w[(g + l) * st..(g + l + 1) * st]; trace(w, &mut a, &mut b); ab[l * 2 * RW..][..RW].copy_from_slice(&a); ab[l * 2 * RW + RW..][..RW].copy_from_slice(&b); z[l * 200..][..200].copy_from_slice(&w[..200]); }
        let sl = |src: &[u64], s: usize, words: usize| { let mut o = vec![0u64; 64 * 512]; for j in (0..words).step_by(8) { unsafe { let mut t: [__m512i; 64] = std::array::from_fn(|u| _mm512_loadu_si512(src.as_ptr().add(u * s + j) as *const _)); transpose64(&mut t);
            for i in 0..64 { _mm512_storeu_si512(o.as_mut_ptr().add(i * 512 + j) as *mut _, t[i]); } } } o };
        let (zs, abs) = (sl(&z, 200, 200), sl(&ab, 2 * RW, 2 * RW)); let r = apply(|y| zs[(y >> 8) * 512 + (y & 255)], |a, b| a ^ b);
        for i in 0..64 { for j in 0..RW { let y = ix(j, i); bad.1 += ((r[0][y] & r[1][y] ^ r[2][y]) | (r[0][y] ^ abs[i * 512 + j]) | (r[1][y] ^ abs[i * 512 + RW + j])).count_ones() as usize; } } }
    let ev = |s: usize, n: usize| { let (row, c) = if n < ci.base(s) { (ci.rep[s].row(n / k), n % k) } else { (ci.top[s].row(n - ci.base(s)), 0) }; let mut u = Wide::zero();
        for e in row { let b = e.0 as usize >> 8; u.acc(e.1.widek(wit.w[(b + if b >= ci.tb { c } else { 0 }) * st + (e.0 as usize & 255)])); } u.red() }; let len = |s: usize| ci.base(s) + ci.top[s].ptr.len();
    for l in 0..ln { assert_eq!(len(4 * l), wit.ab[l].len()); for n in 0..len(4 * l) { let (a, b) = (ev(4 * l, n), ev(4 * l + 1, n)); bad.0 += (a * b != ev(4 * l + 2, n) || (a, b) != wit.ab[l][n]) as usize; } for n in 0..len(4 * l + 3) { bad.0 += !ev(4 * l + 3, n).is_zero() as usize; } }
    for n in 0..len(S_DC) { let mut u = ev(S_DC, n); let mut e = false; for i in 0..8 { let (a, b) = (ev(S_DA + i, n), ev(S_DB + i, n)); u += a * b; e |= (a, b) != wit.ab[ln][8 * n + i]; } bad.0 += (e || !u.is_zero()) as usize; } bad }
/// Admission by the circuit's own rows: o in slot 0, fixed accumulation coins (the last row then also compares the fast weight routine with E), each claim decided alone in accumulate.
pub fn admit(s: &Sys, id: usize, o: &Obj) -> bool { if !typed(s, id, &[o], &App::default()) { return false; } let ci = s.r.c[id].as_ref().unwrap(); let mut c = Cx::new(Mode::Witness, &ci.sh);
    build(&mut c, s, true, id, &[o], &App::default(), &mut Hook { coins: vec![0; ncoins(s)], ..Default::default() }); let mut w = c.finish().0; let ok = w.ok; rows(ci, &mut w) == (0, 0) && ok }
/// One attempt of Derive: each claim decided alone, all rows tested before proving, admission of the output.
pub fn derive(s: &Sys, id: usize, ch: &[&Obj], app: &App, hk: &mut Hook) -> Option<Obj> { if !typed(s, id, ch, app) { return None; } let ci = s.r.c[id].as_ref()?;
    let mut c = Cx::new(Mode::Witness, &ci.sh); let mut o = build(&mut c, s, true, id, ch, app, hk); let mut w = c.finish().0; if !w.ok || rows(ci, &mut w) != (0, 0) { return None; }
    o.proof = prove_dbg(ci, &s.r.key, w, &[0; 4], false, &mut hk.dbg)?; admit(s, id, &o).then_some(o) }
/// Tree generator, arity 8, labels of 13 words, for t strata of 2^d leaves (d a multiple of 3, 8t <= 512).
pub fn seed_len(t: usize, d: usize) -> usize { d / 3 * 8 * t * 13 + (d / 3 - 1) * 194 }
pub fn salts8(seed: &[u64], t: usize, d: usize) -> Vec<u64> { use std::arch::x86_64::*; const W: usize = 13; let k = 8 * t; assert!(k <= 512 && d % 3 == 0); let (mut p, mut o) = (seed[..k * W].to_vec(), k * W);
    for i in (0..d / 3 - 1).rev() { let w = if i > 0 { W } else { 9 }; let (m, b, pl) = (&seed[o..o + 103], &seed[o + 103..o + 194], &seed[o + 194..o + 194 + k * W]); o += 194 + k * W; let n = p.len() / W * 8; let mut q = vec![0u64; n * w + 8];
        let mut cf = vec![0u64; 512 * w + 16]; for j in 0..k { cf[j * w..][..w].copy_from_slice(&pl[j * W..][..w]); } let mut buf = vec![0u64; 512 * w + 16];
        for s in (0..n).step_by(512) { unsafe { crate::pcs::ntt(buf.as_mut_ptr(), cf.as_ptr(), w, 9, s as u64, n as u64, 0); }
            for j in 0..64 { let l = &p[(s / 8 + j) * W..][..W]; for c in 0..8 { for x in 0..w { let y = (8 * j + c) * w + x; q[s * w + y] = buf[y] ^ if c == 0 { l[x] } else { let r = (c - 1) * W + x; let mut z = unsafe { _mm_setzero_si128() }; for u in 0..W { z = unsafe { _mm_xor_si128(z, kwide(m[r + u], l[u])) }; } kred(z) ^ b[r] }; } } } }
        q.truncate(n * w); p = q; } p }
/// Hedged draws: tape = (t0, t1); draws = t1 + F2(in, t0 + F1(in, t1)); then the tree generator on the last part.
pub fn hedged(s: &Sys, id: usize, key: &Dg, inp: &[u64], t0: &Dg, mut t1: Vec<u64>) -> Hook<'static> { let sh = &s.ty[id].as_ref().unwrap().sh; let (t, d) = (sh.lv[0].t, sh.lv[0].d);
    let ch = |k: Dg, tg: u64, v: &[u64]| v.chunks(8).enumerate().fold(h(tweak(T_PRG, 5, tg, 0), &k, &[v.len() as u64; 8]), |k, (i, c)| h(tweak(T_PRG, 6, tg, i as u64), &k, &std::array::from_fn(|j| *c.get(j).unwrap_or(&0))));
    let ki = ch(*key, 0, inp); let a = ch(ki, 1, &t1); let k2 = ch(ki, 2, &std::array::from_fn::<u64, 4, _>(|i| a[i] ^ t0[i])); let n = t1.len(); for (x, y) in t1.iter_mut().zip(prg(&k2, 0, n)) { *x ^= y; }
    let sd = t1.split_off(n - seed_len(t, d)); let rest = t1.split_off(ncoins(s)); let mut pool = salts8(&sd, t, d); pool.extend(rest); Hook { coins: t1, dbg: Dbg { pool, ..Default::default() }, ..Default::default() } }
pub fn tape_words(s: &Sys, id: usize) -> usize { let sh = &s.ty[id].as_ref().unwrap().sh; let (t, d) = (sh.lv[0].t, sh.lv[0].d); ncoins(s) + pool_len(sh) - 9 * (t << d) + seed_len(t, d) }
/// Derive: up to ATTEMPTS attempts, each on a fresh tape hedged under the wallet key with everything the prover reads.
pub fn derive_true(s: &Sys, id: usize, ch: &[&Obj], app: &App, key: &Dg, build_id: &Dg, tape: &mut dyn FnMut(usize) -> Vec<u64>) -> Option<Obj> {
    let mut v = [&build_id[..], &s.r.key, &[0, id as u64, ch.len() as u64], &app.sk].concat(); for a in ch { v.extend([a.id as u64, a.proof.len() as u64]); v.extend(a.x.iter().chain(&a.acc).chain(&a.proof)); }
    v.push(app.path.as_ref().map_or(0, |p| 1 + p.len() as u64)); for e in app.path.iter().flatten() { v.push(e.0 as u64); v.extend(e.1.concat()); } if let Some((t, x)) = app.sim { v.extend(t); v.extend(x); }
    (0..ATTEMPTS).find_map(|a| { v[8] = a; let t0 = tape(4).try_into().unwrap(); derive(s, id, ch, app, &mut hedged(s, id, key, &v, &t0, tape(tape_words(s, id)))) }) }

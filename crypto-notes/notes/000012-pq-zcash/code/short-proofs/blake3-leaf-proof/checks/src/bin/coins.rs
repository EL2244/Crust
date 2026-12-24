use prover::{circuit::*, field::*, hash::*, pcs::*, prove::*, verify::*};
use rayon::prelude::*;
fn g(c: &mut Cx, n: usize, x: u64, pb: u64) { let mut a = c.digest(&[x, 1, 2, 3]); for i in 0..n { a = c.hw(tweak(T_APP, 0, 0, i as u64), &a); let u = Fv::pack(&a); c.mul(&u, &u); } let k = c.word(pb); for i in 1..8 { c.public(i, &k); } }
fn xof(k: &Dg, t: u64, m: &[u8]) -> [u64; 8] { let kb: [u8; 32] = unsafe { std::mem::transmute(*k) }; let mut x = blake3::Hasher::new_keyed(&kb).update(m).finalize_xof(); x.set_position(64 * t); let mut o = [0u8; 64]; x.fill(&mut o); unsafe { std::mem::transmute(o) } }
fn slow(a: u64, b: u64) -> u64 { let (mut s, mut a) = (0, a); for i in 0..64 { if b >> i & 1 == 1 { s ^= a; } a = a << 1 ^ if a >> 63 == 1 { 0x1b } else { 0 }; } s }
/// prove_tape as a function of its seed and tape, without the operating system's coins
fn seeded(ci: &Circuit, w: Witness, seed: &Dg, mut tape: Vec<u64>) -> Option<Vec<u64>> { let sh = &ci.sh; let g = tape.split_off(tape.len() - (3 << sh.m(0))); let z = tape.split_off(tape.len() - sh.zb() * sh.stride());
    prove_dbg(ci, &ci.vk, w, seed, false, &mut Dbg { tape, rnd: Some((z, g.chunks(3).map(|c| F([c[0], c[1], c[2]])).collect())), ..Default::default() }) }
fn main() { let k = [3, 1 << 63, 5, !0]; let blk: Vec<u8> = (0..16).flat_map(|i| IV[i % 8].rotate_left(i as u32).to_le_bytes()).collect();
    for x in [0u64, 1, 15, 16, (1 << 30) - 1] { assert_eq!(salts(&k, x), xof(&k, tweak(T_PRG, 0, 0, x), &[0; 64])); }
    for st in 0..4 { let p = prg(&k, st, 1024); let p32: Vec<u32> = p.iter().flat_map(|w| [*w as u32, (*w >> 32) as u32]).collect(); for b in 0..128usize { let o: [u32; 16] = unsafe { std::mem::transmute(xof(&k, tweak(T_PRG, 1, st, b as u64), &blk)) }; for i in 0..16 { assert_eq!(p32[b / 16 * 256 + 16 * i + b % 16], o[i]); } } }
    println!("salts and prg streams are standard keyed-BLAKE3 XOF output of fixed blocks at disjoint counters");
    // all level-0 leaf digests against a naive encoder + Hankel coset map + chain
    for (w, ns, salt, zero, m, d, t) in [(19, 8, false, 0, 7, 4, 11), (52, 8, false, 0, 6, 5, 3), (28, 7, false, 4, 8, 4, 17), (67, 8, false, 4, 5, 7, 2), (28, 0, true, 0, 7, 6, 5), (52, 7, false, 0, 3, 4, 3)] { for tp in [false, true] {
        let f = Fmt { level: 0, w, salt, ns, bin: zero > 0, zero, sid: 7 << 32 }; let msg = prg(&k, 9, (w << m) + 8); let mut a = prg(&k, 8, w + 8); for i in w + ns.max(1) - 1..w + 8 { a[i] = 0; } let tape = if tp { prg(&k, 7, 8 * t << d) } else { vec![] };
        let c = commit(&msg, f, m, d, t, &a, &k, &tape);
        for x in 0..t << d { let tn = tensor(x as u64, m); let s = if tp { tape[8 * x..8 * x + 8].try_into().unwrap() } else { salts(&k, x as u64) }; let mut v = vec![0; zero]; v.extend(&s[..if salt { 4 } else { ns }]);
            for q in 0..w { v.push((0..1 << m).fold(0, |u, p| u ^ kmul(msg[p * w + q], tn[p])) ^ (0..ns).fold(0, |u, i| u ^ slow(a[q + i], s[i]))); } while v.len() % 8 != 4 { v.push(0); }
            let mut st: Dg = v[..4].try_into().unwrap(); for (i, b) in v[4..].chunks(8).enumerate() { st = h(f.tw(T_LEAF, i as u64, x as u64), &st, b.try_into().unwrap()); } assert_eq!(st, c.tr[x >> d][0][x & ((1 << d) - 1)]); } } }
    println!("every leaf digest = H_x(s, u + T_a s), tape and PRG modes");
    for a in ["6,16,1,1,8,0,80,4,5,11,2,2,6,3,1", "7,49,2,1,7,2,72,6,4,19,2,2,6,3,1"] { let s = Shape::parse(a); let n = s.cap() - s.zb() - 1; let mut c = Cx::new(Mode::Setup, &s); g(&mut c, n, 0, 0); let ci = c.finish().1.unwrap();
        let wt = |x, p| { let mut c = Cx::new(Mode::Witness, &s); g(&mut c, n, x, p); c.finish().0 }; let tape = prg(&k, 5, tape_len(&s)); let p0 = seeded(&ci, wt(1, 5), &[1; 4], tape.clone()).unwrap();
        let (n0, zl, gl) = (8 * s.lv[0].t << s.lv[0].d, s.zb() * s.stride(), 3 << s.m(0));
        let gs = |x, sd: u64| { let mut d = Dbg::default(); prove_dbg(&ci, &ci.vk, wt(x, 5), &[sd; 4], false, &mut d); prg(&d.sd, 3, tape.len()) }; let m1 = gs(1, 1);
        for sd in 2..5 { let t: Vec<u64> = tape.iter().zip(&m1).zip(gs(1, sd)).map(|((a, b), c)| a ^ b ^ c).collect(); assert_eq!(seeded(&ci, wt(1, 5), &[sd; 4], t).unwrap(), p0); } // the proof is a function of tape ^ prg(sd,3) only
        { let mut t = tape.clone(); t[0] ^= 1; let p1 = seeded(&ci, wt(1, 5), &[1; 4], t).unwrap(); let h = 6 + s.rows + s.ns; let df = |a: &[u64], b: &[u64]| (h..h + 189).map(|i| a[i] ^ b[i]).collect::<Vec<_>>();
          for x in 1..4 { let r = |p: &Vec<u64>| prove_dbg(&ci, &ci.vk, wt(x, 5), &[99; 4], false, &mut Dbg { replay: p.clone(), ..Default::default() }).unwrap(); println!(" same seed+witness, tapes differing in one bit: candidate witness {x} confirmed from the two proofs: {}", df(&r(&p0), &r(&p1)) == df(&p0, &p1)); } }
        let un: Vec<usize> = (0..tape.len()).into_par_iter().filter(|&i| { let mut t = tape.clone(); t[i] ^= 1 << (i % 64); seeded(&ci, wt(1, 5), &[1; 4], t).unwrap()[..4] == p0[..4] }).collect();
        let ex: Vec<usize> = (0..tape.len()).filter(|&i| if i < n0 { i % 8 >= s.ns } else if i < n0 + 128 { i - n0 >= s.rows + 2 + s.ns } else if i < n0 + 128 + zl { (i - n0 - 128) % s.stride() >= s.words() } else { (i - n0 - 128 - zl) / 3 >= s.dim(0) }).collect(); assert_eq!(un, ex);
        println!("{a}: tape proof depends on tape^prg(sd,3) only; tape {} words, used {}, unused set as expected; gl {gl}", tape.len(), tape.len() - un.len());
        // seed binding: which witness words change the derived seed. Words 0..159 of each block should not: they are derived from inputs that do.
        // Expected below: "prove returns false" (the statement no longer matches the witness) and "same proof false" (system randomness is mixed in).
        let sd = |w: Witness| { let mut d = Dbg::default(); prove_dbg(&ci, &ci.vk, w, &[1; 4], false, &mut d); d.sd }; let s0 = sd(wt(1, 5)); let st = s.stride();
        let nb: Vec<usize> = (s.zb() * st..s.cap() * st).into_par_iter().filter(|&i| { let mut w = wt(1, 5); w.w[i] ^= 1; sd(w) == s0 }).collect(); println!(" unbound words: max j {:?}, count {} of {}", nb.iter().map(|i| i % st).max(), nb.len(), (s.cap() - s.zb()) * st);
        let mut w = wt(1, 5); w.x[3] ^= 1; println!(" x field alone binds seed: {}; prove returns {}", sd(w) != s0, { let mut w = wt(1, 5); w.x[3] ^= 1; prove(&ci, &ci.vk, w, &[1; 4], false).is_some() });
        println!(" other x binds {}, same inputs same proof {}", sd(wt(1, 6)) != s0, prove(&ci, &ci.vk, wt(1, 5), &[1; 4], false) == prove(&ci, &ci.vk, wt(1, 5), &[1; 4], false));
        // tape reuse on two witnesses; expected "false": the salting keys differ, since the tape is added to the seeded stream
        let p1 = seeded(&ci, wt(2, 5), &[1; 4], tape.clone()).unwrap(); println!(" tape reuse: published a equal {}", p1[4..20] == p0[4..20]); assert!(verify(&ci, &wt(2, 5).x, &p1).0); }
    for g in [1u32, 4, 9, 14] { for i in 0..20u64 { let m = [i; 8]; let n = grind(77, &k, &m, g).unwrap(); let ok = |n| { let mut m = m; m[7] = n; h(77, &k, &m)[0] & ((1 << g) - 1) == 0 }; assert!(ok(n) && (0..n).all(|j| !ok(j))); } } println!("grinding returns the least nonce: true"); }

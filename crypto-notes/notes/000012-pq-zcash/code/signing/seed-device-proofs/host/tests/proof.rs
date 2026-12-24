//! The device proof: honest runs under both witnesses, altered replies, deviating provers and the view of Lemma 6.
use base::{set_hints, without, Rng}; use prover::{circuit::*, field::*, hash::h}; use seed_proof::{prove::*, verify::*, *};
fn case(i: u64) -> (Keys, Stmt) { let mut r = Rng::new(i); let k = Keys::derive(&r.dg(), 1, i as u32); let s = k.statement(&r.dg(), &target(), [join(&r.dg(), &r.dg()), join(&r.dg(), &r.dg())]); (k, s) }
fn ok(t: usize, tt: &Dg, p: &[u64]) -> bool { verify(t, tt, p).0.is_some() }
/// The verdict of a real proof of a circuit that contains the verifier.
fn real(t: usize, tt: &Dg, p: &[u64]) -> bool { let sh = Shape::parse("10,50,1,1,8,0,256,6,10,57,10,4,10,32,10"); let f = |c: &mut Cx, p: &[u64]| { let x = verify_in(c, t, tt, p); for i in 0..4 { c.public(1 + i, &x[i]); } };
    let mut c = Cx::new(Mode::Setup, &sh); f(&mut c, &[]); let ci = c.finish().1.unwrap(); let mut x = [0; 8];
    let pr = (0..9).find_map(|i| { let mut c = Cx::new(Mode::Witness, &sh); f(&mut c, p); let w = c.finish().0; x = w.x; prover::prove::prove_dbg(&ci, &ci.vk, w, &[i, 9, 9, 9], false, &mut Default::default()) }).expect("no proof"); base::failed();
    prover::verify::verify(&ci, &x, &pr).0 }
#[test] fn honest() { for t in [32, 33, 36] { let n = (0..20).filter(|&i| { let (k, s) = case(i); let x = trace(&k, &s); let r = prove(t, &s, &x, &k.cs, Build::default()).unwrap(); valid(&x, &s) && r.identity && verify(t, &target(), &r.words).0 == Some(s) }).count();
        let (k, s) = case(0); let r = prove(t, &s, &trace(&k, &s), &k.cs, Build::default()).unwrap(); println!("t {t}: {n} of 20 accepted, {} bytes, real proof {}", 8 * r.words.len(), real(t, &target(), &r.words)); assert_eq!(n, 20); } }
#[test] fn second_witness() { let u = [7; 4]; let tt = h(ROLE[0], &u, &[0; 8]); let mut r = Rng::new(2); let s = Stmt { ak: r.dg(), m: r.dg(), t: tt, tg: r.dg(), rho: [[1; 8], [2; 8]], mk: [r.dg(), r.dg()] }; let x = trace_second(&u);
    let p = prove(33, &s, &x, &Z, Build::default()).unwrap().words; let s2 = Stmt { t: target(), ..s }; let q = prove(33, &s2, &x, &Z, Build::default()).unwrap().words;
    println!("random statement from a preimage of T: valid {}, accepted {}, real {}; under another T: valid {}, accepted {}", valid(&x, &s), ok(33, &tt, &p), real(33, &tt, &p), valid(&x, &s2), ok(33, &target(), &q)); assert!(ok(33, &tt, &p) && !ok(33, &target(), &q) && !ok(33, &target(), &p)); }
#[test] fn altered() { let (t, tt, (k, s)) = (33, target(), case(1)); let x = trace(&k, &s); let pv = |f| prove(t, &s, &x, &k.cs, Build { fault: f, ..Default::default() }).unwrap(); let g = pv(Fault::None).words; let mut r = Rng::new(1);
    let acc = (0..g.len()).filter(|&i| { let mut f = g.clone(); f[i] ^= 1 << r.below(64); ok(t, &tt, &f) }).count(); println!("one bit flipped in each of {} words: accepted {acc}", g.len()); assert_eq!(acc, 0);
    let run = |nm: &str, l: Vec<Fault>, want: bool| { let a = l.iter().filter(|f| ok(t, &tt, &pv(**f).words)).count(); let step = l.len().div_ceil(3); let b = l.iter().step_by(step).filter(|f| real(t, &tt, &pv(**f).words)).count();
        println!("{nm}: {} tried, accepted {a}; in a real proof {} tried, accepted {b}", l.len(), l.len().div_ceil(step)); assert_eq!((a, b), if want { (l.len(), l.len().div_ceil(step)) } else { (0, 0) }); };
    run("trace bit", (0..64).filter(|i| i % 16 != 15).flat_map(|i| (0..32).step_by(3).map(move |w| Fault::Trace(i, (w + i) % 32, [0, 31, 13][w % 9 / 3]))).chain([Fault::Trace(15, 0, 0)]).collect(), false);
    run("free slot (allowed)", vec![Fault::Trace(15, 0, 1), Fault::Trace(15, 1, 0), Fault::Trace(31, 0, 0), Fault::Trace(63, 31, 31)], true);
    run("tied pad", [32, 33, 34].into_iter().chain(68..80).map(Fault::Pad).collect(), false); run("free pad (allowed)", [0, 16, 35, 36, 67, 80, 127].map(Fault::Pad).to_vec(), true);
    run("message", (0..52 * 4).map(|i| Fault::Message(i / 4, 977 * i)).collect(), false); run("column entry", (0..44).map(|r| Fault::Column(2, r)).collect(), false); run("no proof of work", vec![Fault::NoGrind], false);
    for f in 0..10 { let mut w = s.words(); if f == 2 { continue; } w[4 * f + 1] ^= 4; let s2 = Stmt::read(&w); let p = prove(t, &s2, &x, &k.cs, Build::default()).unwrap(); assert!(!p.identity && !ok(t, &tt, &p.words)); } println!("false statements: 9 tried, accepted 0");
    // each check is the one that rejects
    let mut s2 = s; s2.tg[0] ^= 1; let lie = |f| prove(t, &s2, &x, &k.cs, Build { fault: f, ..Default::default() }).unwrap();
    for (nm, p) in [("sd.final", lie(Fault::None).words), ("sd.path", lie(Fault::PatchY).words), ("sd.grind", pv(Fault::NoGrind).words)] { let (a, b) = (real(t, &tt, &p), without(&[nm], || real(t, &tt, &p))); println!("{nm}: with {a}, without {b}"); assert!(!a && b); }
    let p = lie(Fault::PatchY); set_hints(vec![("sd.col", p.unsent)]); let (a, b) = (real(t, &tt, &p.words), without(&["sd.col"], || real(t, &tt, &p.words))); set_hints(vec![]); println!("sd.col: with {a}, without {b}"); assert!(!a && b); }
/// With the challenges fixed, the view is affine over K in the masks, apart from the rows that hold the tied pads. With the t opened columns and one more, its rank is the number of free words in Lemma 6.
#[test] fn view() { let (t, (k, s)) = (33, case(3)); let (x, kp) = (trace(&k, &s), t + 45); let v = |f| { let r = prove(t, &s, &x, &k.cs, Build { fixed: true, fault: f, ..Default::default() }).unwrap(); [r.closed, r.words].concat() }; let b = v(Fault::None);
    let rank = |keep: &dyn Fn(usize, usize) -> bool| { let nw = 32 * (t + 13); let at = |i: usize| if i < nw { (if i / 32 <= t { i / 32 } else { i / 32 + 32 }, i % 32) } else { ((i - nw) / 12, 32 + (i - nw) % 12) };
        let tied = |c: usize, r: usize| c >= t + 33 && r < 32 && [32, 33, 34].into_iter().chain(68..80).any(|n| n == 4 * r + (c - t - 33) / 3);
        let mut m: Vec<Vec<u64>> = (0..nw + 12 * kp).filter(|&i| { let (c, r) = at(i); !tied(c, r) && keep(c, r) }).map(|i| v(Fault::Mask(i)).iter().zip(&b).enumerate().filter(|(j, _)| *j < b.len() - 48 * t || (j - (b.len() - 48 * t)) % 48 < 32).map(|(_, (p, q))| p ^ q).collect()).collect();
        let (n, mut k) = (m.len(), 0); for c in 0..m[0].len() { if let Some(p) = (k..n).find(|&i| m[i][c] != 0) { m.swap(k, p); let (iv, q) = (kinv(m[k][c]), m[k].clone()); for r in &mut m[k + 1..] { if r[c] != 0 { let g = kmul(r[c], iv); for j in c..q.len() { r[j] ^= kmul(g, q[j]); } } } k += 1; } } (n, k) };
    // R, the 64 messages of Steps 2, 3 and 5 with free pads, the 10 of Step 7, epsilon_2, Y and the entries in t + 1 columns
    let want = 9 * kp + 3 * (64 + 10 + 1) + 3 * kp + 32 * (t + 1); let full = rank(&|_, _| true);
    println!("masks, rank: all {full:?}, expected rank {want}; without the spare pads {:?}; without D_3 {:?}; two hiding positions fewer {:?}", rank(&|c, r| c < t + 33 || !(20..32).contains(&r)), rank(&|_, r| r < 41), rank(&|c, r| c > 1 || r > 31)); assert_eq!(full.1, want); }

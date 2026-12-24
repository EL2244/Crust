//! The line gadget: call counts, single-word mutations of the witness (all natively, a sample with real proofs), and deleted checks.
use base::*; use prover::circuit::*; use sigrows::{line::{Set::*, *}, line_gadget::{Fr::*, *}};
const ALL: [(Set, Fr, usize); 4] = [(Four, Sq, 168), (Four, Fold, 174), (Three, Sq, 199), (Three, Fold, 205)]; const M: Dg = [1, 2, 3, 4];
/// (accepted, hash calls, failed checks); mu = (number of the prover-chosen word, xor)
fn native(z: Set, f: Fr, ak: &Dg, s: &[u64], mu: (usize, u64)) -> (bool, usize, Vec<&'static str>) { let mut c = Cx::native(); let (a, m) = (c.cd(ak), c.cd(&M)); CNT.set(0); MUT.set(mu); verify_in(&mut c, z, f, &a, &m, s); MUT.set((!0, 0)); (c.ok, c.n.hash, failed()) }
fn circuit(c: &mut Cx, z: Set, f: Fr, ak: &Dg, s: &[u64]) { let (a, m) = (c.digest(ak), c.digest(&M)); CNT.set(0); verify_in(c, z, f, &a, &m, s); let d = c.hw(11 << 54, &[a, m].concat()); for i in 0..4 { c.public(1 + i, &d[i]); } }
fn setup(z: Set, f: Fr) -> Circuit { let mut c = Cx::new(Mode::Setup, &Shape::parse(SHAPE)); circuit(&mut c, z, f, &Z, &[]); failed(); c.finish().1.unwrap() }
const SHAPE: &str = "10,56,1,1,8,1,256,6,10,57,10,4,10,32,10";
fn real(ci: &Circuit, z: Set, f: Fr, ak: &Dg, s: &[u64], mu: (usize, u64)) -> bool { let mut x = [0; 8];
    let p = (0..9).find_map(|i| { let mut c = Cx::new(Mode::Witness, &ci.sh); MUT.set(mu); circuit(&mut c, z, f, ak, s); MUT.set((!0, 0)); let w = c.finish().0; x = w.x; prover::prove::prove_dbg(ci, &ci.vk, w, &[i, 9, 9, 9], false, &mut Default::default()) }).expect("no proof"); failed(); prover::verify::verify(ci, &x, &p).0 }
fn honest(z: Set) -> (Key, Dg, Vec<u64>) { let k = gen(z, b"a"); let (ak, s) = (z.akof(&k.kap), sign(z, &k, &M)); (k, ak, s) }
/// each word twice: its lowest bit, and a higher bit, which the named check must catch
#[test] fn mutations() { std::thread::scope(|t| for (z, f, calls) in ALL { t.spawn(move || { let (_, ak, s) = honest(z); let r = native(z, f, &ak, &s, (!0, 0)); let n = CNT.get(); assert!(r.0 && r.1 == calls); let (mut first, mut rg) = (vec![], Rng::new(3));
    for i in 0..n { assert!(!native(z, f, &ak, &s, (i, 1)).0, "{i}"); let mu = (i, 2 << rg.below(63)); let r = native(z, f, &ak, &s, mu); let h = HIT.get(); assert!(!r.0 && (h.is_empty() || r.2.contains(&h)), "{z:?} {f:?} word {i}: {h} {:?}", r.2); if first.iter().filter(|x: &&(&str, _)| x.0 == h).count() < 1 + 5 * h.is_empty() as usize && (!h.is_empty() || i % 97 == 0) { first.push((h, mu)); } }
    let ci = setup(z, f); assert!(real(&ci, z, f, &ak, &s, (!0, 0))); for (h, mu) in &first { assert!(!real(&ci, z, f, &ak, &s, *mu), "{h}"); }
    println!("{z:?} {f:?}: {calls} calls, {n} words changed and refused, {} of them with real proofs", first.len()); }); }); }
/// a signature under another key digest, or with a grinding skipped: refused, and accepted once the named check is deleted
#[test] fn deleted_checks() { for (z, f, _) in ALL { let (k, ak, _) = honest(z); let ci = setup(z, f);
    for (n, h) in [("ls.ak", "ls.akv"), ("ls.g2", "ls.g2"), ("ls.g3", "ls.g3"), ("ls.gb", "ls.gb"), ("ls.grho", "ls.grho")].into_iter().take(3 + 2 * (f == Fold) as usize) { let a = if n == "ls.ak" { [9; 4] } else { ak }; set_hints(vec![(h, a.to_vec())]); let s = sign(z, &k, &M);
        assert_eq!(native(z, f, &a, &s, (!0, 0)).2, [n]); assert!(!real(&ci, z, f, &a, &s, (!0, 0)) && without(&[n], || real(&setup(z, f), z, f, &a, &s, (!0, 0))), "{n}"); set_hints(vec![]); } } }
/// the native verifier refuses a signature under another key, or with a challenge that lacks its zero bits
#[test] fn native_checks() { for z in [Four, Three] { let k = gen(z, b"a"); let ak = z.akof(&k.kap);
    for h in ["ls.akv", "ls.g2", "ls.g3"] { set_hints(vec![(h, vec![9; 4])]); let s = sign(z, &k, &[1; 4]); set_hints(vec![]); assert!(!verify(z, &[9; 4], &[1; 4], &s) && !verify(z, &ak, &[1; 4], &s), "{h}"); } } }
/// prints line_hints.txt: the hints of the folded verifier for the signatures of set Four in line_vectors.txt
#[test] #[ignore] fn print_hints() { for l in include_str!("../line_vectors.txt").lines().filter(|l| l.starts_with("Four")) { let w: Vec<u64> = l.split(' ').skip(2).map(|x| x.parse().unwrap()).collect();
    let mut c = Cx::native(); let (a, m) = (c.cd(&Four.akof(&w[4..])), c.cd(&w[..4].try_into().unwrap())); HINTS.set(Some(vec![])); verify_in(&mut c, Four, Fold, &a, &m, &w[4..]); assert!(c.ok);
    println!("Hints {}", HINTS.take().unwrap()[..47].iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ")); } }

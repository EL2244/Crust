//! Named deletable rules, hashes, ideal signature; local hashes for the circuit domains.
use std::cell::RefCell; use std::collections::{BTreeSet, HashMap};
pub type D = [u8; 32]; pub const Z: D = [0; 32]; pub type E = &'static str;
thread_local!(pub static OFF: RefCell<Vec<String>> = RefCell::new(vec![]); pub static SEEN: RefCell<Option<BTreeSet<E>>> = RefCell::new(None);
  pub static SIG: RefCell<HashMap<D, D>> = RefCell::new(HashMap::new()));
pub fn on(n: E) -> bool { SEEN.with_borrow_mut(|s| if let Some(s) = s { s.insert(n); }); OFF.with_borrow(|o| !o.iter().any(|x| x == n)) }
pub fn need(n: E, ok: bool) -> Result<(), E> { if on(n) && !ok { Err(n) } else { Ok(()) } }
/// x if the rule is on, else nothing (a hash input that the mutant drops)
pub fn opt<'a>(n: E, x: &'a [u8]) -> &'a [u8] { if on(n) { x } else { &[] } }
thread_local!(pub static HC: std::cell::Cell<u64> = std::cell::Cell::new(0));
fn st(t: &str, p: &[&[u8]]) -> blake3::Hasher { HC.set(HC.get() + 1); let mut s = blake3::Hasher::new(); s.update(&[t.len() as u8]); s.update(t.as_bytes()); for x in p { s.update(&(x.len() as u32).to_le_bytes()); s.update(x); } s }
pub fn h(t: &str, p: &[&[u8]]) -> D { *st(t, p).finalize().as_bytes() }
pub fn xof(t: &str, p: &[&[u8]], n: usize) -> Vec<u8> { let mut o = vec![0; n]; st(t, p).finalize_xof().fill(&mut o); o }
pub fn le(x: u64) -> [u8; 8] { x.to_le_bytes() }
pub fn u(b: &[u8]) -> u64 { u64::from_le_bytes(b[..8].try_into().unwrap()) }
pub fn c16(b: &[u8]) -> [u8; 16] { b[..16].try_into().unwrap() }
pub type Nn = [u8; 24]; pub fn c24(b: &[u8]) -> Nn { b[..24].try_into().unwrap() }
pub fn xor(a: &[u8], b: &[u8]) -> Vec<u8> { a.iter().zip(b).map(|(x, y)| x ^ y).collect() }
#[derive(Clone)] pub struct Rng(pub D, pub u64);
impl Rng { pub fn new(s: u64) -> Rng { Rng(h("rng", &[&le(s)]), 0) } pub fn d(&mut self) -> D { self.1 += 1; h("r", &[&self.0, &le(self.1)]) }
  pub fn n(&mut self, n: usize) -> usize { (u(&self.d()) % n.max(1) as u64) as usize } pub fn p(&mut self, pc: usize) -> bool { self.n(100) < pc }
  pub fn shuf<T>(&mut self, v: &mut [T]) { for i in (1..v.len()).rev() { let j = self.n(i + 1); v.swap(i, j); } } }
/// number of workers; THREADS overrides it
pub fn threads() -> usize { std::env::var("THREADS").ok().and_then(|x| x.parse().ok()).unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |x| x.get())) }
/// f(0), .., f(n - 1) in order; each call runs on a thread of its own, so thread-local tables start empty
pub fn par<T: Send>(n: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> { let (k, o) = (std::sync::atomic::AtomicUsize::new(0), std::sync::Mutex::new(vec![]));
  std::thread::scope(|s| for _ in 0..threads() { s.spawn(|| loop { let i = k.fetch_add(1, std::sync::atomic::Ordering::Relaxed); if i >= n { break; } let r = std::thread::scope(|t| t.spawn(|| f(i)).join().unwrap()); o.lock().unwrap().push((i, r)); }); });
  let mut o = o.into_inner().unwrap(); o.sort_by_key(|x| x.0); o.into_iter().map(|x| x.1).collect() }
thread_local!(static UW: RefCell<HashMap<D, D>> = RefCell::new(HashMap::new()));
/// side table for the witness uw of a key leaf
pub fn leaf(ak: &D, uw: &D) -> D { let l = h_pl(ak, uw); UW.with_borrow_mut(|m| m.insert(l, *uw)); l } pub fn uw_of(l: &D) -> D { UW.with_borrow(|m| m.get(l).cloned().unwrap_or(Z)) }
#[cfg(not(feature = "crates"))] include!("circuit_ideal.rs");
#[cfg(feature = "crates")] include!("circuit_crates.rs");

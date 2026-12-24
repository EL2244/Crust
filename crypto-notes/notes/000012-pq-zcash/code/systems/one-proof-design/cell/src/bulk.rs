//! Distinct valid one-cell payments in bulk, for benchmarks, with a C interface (cell.h).
use crate::{keys::*, layout::*, relation::*, tree::Tree, tx::*, values::{item, IN_BLOCK}, wallet::*};
use base::*;
use rayon::prelude::*;
use std::ffi::{c_char, CStr};
pub const ACCOUNTS: usize = 64; /** 592 bytes and the ciphertext of our diversified KEM at its set L34 */ pub const ENVELOPE: usize = 592 + 1488;
pub struct World { pub lay: Layout, pub chain: Chain, pub fd: Dg, seed: u64, devs: Vec<Device>, accts: Vec<Account>, h: u64, y: u64 }
const WORTH: u64 = 1_000_000;
impl World {
    pub fn new(r: usize, blocks: usize, seed: u64, n: usize, fd: Dg) -> World { World::cached(&Params::new(r), blocks, seed, n, fd, None) }
    /// Mints two notes for each of n payments, in one block. The block's tree is kept in the file, if one is named, for later runs with the same seed and n.
    pub fn cached(p: &Params, blocks: usize, seed: u64, n: usize, fd: Dg, file: Option<&str>) -> World { let devs: Vec<Device> = (0..ACCOUNTS).map(|i| Device::new(Rng::new(seed ^ (i as u64) << 40).dg())).collect(); let accts = devs.iter().map(|d| d.single(0)).collect();
        let mut w = World { lay: Layout::new(p, blocks), chain: Chain::new(), fd, seed, devs, accts, h: FIRST + 8, y: FIRST };
        let size: Vec<usize> = (0..=IN_BLOCK).map(|l| (2 * n).div_ceil(1 << l)).collect();
        match file.and_then(|f| std::fs::read(f).ok()) {
            Some(b) if b.len() == 32 * size.iter().sum::<usize>() => { let (mut t, mut d) = (Tree::new(0, IN_BLOCK, vec![]), b.chunks(32).map(|c| -> Dg { std::array::from_fn(|i| u64::from_le_bytes(c[8 * i..][..8].try_into().unwrap())) }));
                t.lv = size.iter().map(|&s| d.by_ref().take(s).collect()).collect(); w.chain.append(t, &[], 2 * n as u128 * WORTH as u128); }
            _ => { let m: Vec<(u64, Dg)> = (0..2 * n).into_par_iter().map(|i| (WORTH, w.held(i).note.cm())).collect(); w.chain.max_mints = m.len(); w.chain.apply(&fd, &[], &m, |_| true).unwrap();
                if let Some(f) = file { let g = format!("{f}.{}", std::process::id()); std::fs::write(&g, bytes(&w.chain.blocks[FIRST as usize].lv.concat().concat())).unwrap(); std::fs::rename(g, f).unwrap(); } } }
        w.chain.idle(18); w }
    fn held(&self, i: usize) -> Held { let mut r = Rng::new(self.seed ^ 1 << 63); r.1 = 2 * i as u64; let a = &self.accts[i / 2 % ACCOUNTS]; Held { bl: a.blind(i as u64), note: mint(&mut r, a, i as u64), meta: [1, WORTH, self.y, i as u64], at: (self.y, i) } }
    /// Payment i before approval: two inputs, change and a payee.
    pub fn draft(&self, i: usize) -> Draft { let (a, b) = (&self.accts[i % ACCOUNTS], &self.accts[(i + 1) % ACCOUNTS]); let mut r = Rng::new(self.seed ^ 1 << 62); r.1 = (i as u64) << 10; let pay = 1 + r.below(WORTH);
        let p = [Plan { from: a, note: Some(self.held(2 * i)), to: Z, v: 2 * WORTH - pay - 5 * FEE_UNIT, mine: Some(a) }, Plan { from: a, note: Some(self.held(2 * i + 1)), to: b.address(i as u64), v: pay, mine: None }];
        let mut d = draft(&mut r, &self.chain, &self.fd, self.h, Tx::default(), &p, &[1], 2, ENVELOPE); if self.lay.p.part != Part::Whole { d.split(&self.chain); } d }
    /// the item as a validator computes it
    pub fn item(&self, t: &Tx) -> Dg { let f = self.chain.facts(t).unwrap()[0]; item(&self.fd, &match self.lay.p.part { Part::Whole => f.digest(), p => Wit::split(&f, &t.cells[0].rk)[(p == Part::Authority) as usize] }) }
    pub fn approve(&self, i: usize, d: &mut Draft) { d.approve(&self.chain, self.lay.p.r.max(4), 0, (i % 3) as u8 % 2, &[&self.devs[i % ACCOUNTS]], &[i as u64, 0, 0, 0]).unwrap(); }
    pub fn payment(&self, i: usize) -> Draft { let mut d = self.draft(i); self.approve(i, &mut d); d }
}
pub fn params(s: &str) -> Params { match s { "value" => Params { part: Part::Value, ..Params::new(0) }, "authority" => Params { part: Part::Authority, ..Params::new(4) }, r => Params::new(r.parse().unwrap()) } }
unsafe fn text<'a>(p: *const c_char) -> Option<&'a str> { (!p.is_null()).then(|| CStr::from_ptr(p).to_str().unwrap()) }
#[no_mangle] pub unsafe extern "C" fn cell_world(part: *const c_char, blocks: usize, seed: u64, n: usize, fd: *const u64, mints: *const c_char) -> *mut World { Box::into_raw(Box::new(World::cached(&params(text(part).unwrap()), blocks, seed, n, *(fd as *const Dg), text(mints)))) }
#[no_mangle] pub unsafe extern "C" fn cell_draft(w: *const World, i: usize) -> *mut Draft { Box::into_raw(Box::new((*w).draft(i))) }
#[no_mangle] pub unsafe extern "C" fn cell_approve(w: *const World, i: usize, d: *mut Draft) { (*w).approve(i, &mut *d) }
#[no_mangle] pub unsafe extern "C" fn cell_free(d: *mut Draft) { drop(Box::from_raw(d)); }
#[no_mangle] pub unsafe extern "C" fn cell_witness(w: *const World, d: *const Draft, out: *mut u64, item: *mut u64) -> i32 { thread_local!(static B: std::cell::RefCell<Vec<u64>> = const { std::cell::RefCell::new(vec![]) });
    let l = &(*w).lay; match B.with_borrow_mut(|b| l.witness(&(&(*d).wits)[0], std::slice::from_raw_parts_mut(out, l.blocks * WORDS), b)) { Some(x) => { *(item as *mut Dg) = x; 1 } None => 0 } }
#[no_mangle] pub unsafe extern "C" fn cell_item(w: *const World, d: *const Draft, item: *mut u64) { *(item as *mut Dg) = (*w).item(&(*d).tx); }
#[no_mangle] pub unsafe extern "C" fn cell_bytes(d: *const Draft, out: *mut u8, room: usize) -> usize { let b = (*d).tx.encode(); if b.len() <= room { std::ptr::copy_nonoverlapping(b.as_ptr(), out, b.len()); } b.len() }

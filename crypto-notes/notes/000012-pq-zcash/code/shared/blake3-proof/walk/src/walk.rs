//! The walk signature: allocation-free verifier and device.
use crate::hash::*;
pub type Label = [u64; 2];
/// 192-bit slot; honest secrets use 168 bits (three per PRF block).
pub type Sec = [u64; 3];
pub const HMAX: usize = 12; pub const WMAX: usize = 10; pub const GMAX: usize = 16; pub const LMAX: usize = 121;
pub const AMASK: u64 = (1 << 44) - 1;
/// Key types; a type fixes the row count the verifier uses and the kind of message the key may sign.
pub const TY_DIRECT: u64 = 1; pub const TY_CHAIN: u64 = 2; pub const TY_BATCH: u64 = 3; pub const TY_EXPOSED: u64 = 4;
#[derive(Clone, Copy, Debug, PartialEq)] pub struct Params { pub l: usize, pub h: usize, pub w: usize, pub g: usize, pub ty: u64 }
impl Params {
    pub fn ok(&self) -> bool { self.h <= HMAX && (1..=WMAX).contains(&self.w) && self.g <= GMAX && self.l <= LMAX && self.l > self.h + self.w && self.ty < 16 }
    /// window mask (20) | selector mask (24) | type (4) | grind mask (16); masks are stored decoded
    pub fn word(&self) -> u64 { ((1u64 << (2 * self.w)) - 1) | ((1u64 << (2 * self.h)) - 1) << 20 | self.ty << 44 | ((1u64 << self.g) - 1) << 48 }
    pub fn lp(&self) -> usize { self.l - 1 - self.h }
    pub fn width(&self) -> usize { 1 << (2 * self.w) }
    pub fn insts(&self) -> usize { 1 << (2 * self.h) }
    pub fn layer(&self, i: usize) -> usize { 1 << (2 * i.min(self.w)) }
    pub fn inst_nodes(&self) -> usize { (0..=self.lp()).map(|i| self.layer(i)).sum() }
}
/// Descriptor: root (128) | pid (64) | parameter word (64).
pub type Desc = Dg;
pub fn ty(d: &Desc) -> u64 { d[3] >> 44 & 15 }
#[derive(Clone, Copy, Default, PartialEq, Debug)] pub struct Row { pub x: Sec, pub b: Blk }
/// digit j = 1.. of the digest
#[inline] pub fn digit(d: &Dg, j: usize) -> usize { (d[(j - 1) / 32] >> (2 * ((j - 1) % 32)) & 3) as usize }
/// Unmasked address word of row j: first min(j,12) digits | last min(j,10) digits (newest lowest). Linear in the digest bits.
pub fn raw_addr(d: &Dg, j: usize) -> u64 { let pre = d[0] & ((1u64 << (2 * j.min(HMAX))) - 1);
    let mut win = 0; for k in 0..j.min(WMAX) { win |= (digit(d, j - k) as u64) << (2 * k); } pre << 20 | win }
#[inline] pub fn label(pid: u64, j: usize, addr: u64, x: &Sec, b: &Blk) -> Label { let o = xof(tw(T_NODE, j as u64, addr), &[x[0], x[1], x[2], pid], b); [o[0], o[1]] }
pub fn digest(r: &Dg, ak: &Desc, m: &Dg) -> Dg { h3(tw(T_MSG, 0, 0), r, ak, m) }
pub fn ground(ak: &Desc, d: &Dg) -> bool { (d[3] & ak[3]) >> 48 == 0 }
/// Universal verifier: l + 1 compressions for every (h, w, g).
pub fn verify(l: usize, want_ty: u64, ak: &Desc, m: &Dg, r: &Dg, rows: &[Row]) -> bool {
    if rows.len() != l || l > LMAX { return false; }
    let d = digest(r, ak, m); let mut ok = ground(ak, &d) && ty(ak) == want_ty; let mut want = [ak[0], ak[1]];
    for j in 0..l { ok &= label(ak[2], j, raw_addr(&d, j) & ak[3] & AMASK, &rows[j].x, &rows[j].b) == want;
        if j + 1 < l { let c = digit(&d, j + 1); want = [rows[j].b[2 * c], rows[j].b[2 * c + 1]]; } }
    ok }
/// First counter that meets the grind mask; r0 supplies 224 bits.
pub fn grind(r0: &Dg, ak: &Desc, m: &Dg) -> (Dg, Dg) { let mut r = *r0; r[3] &= !0 << 32;
    loop { let d = digest(&r, ak, m); if ground(ak, &d) { return (r, d); } r[3] += 1; } }

/// Node (instance, layer i, window value v of the last min(i,w) instance digits, newest lowest).
pub fn inst_of(p: &Params, d: &Dg) -> usize { (d[0] & ((1u64 << (2 * p.h)) - 1)) as usize }
pub fn win_of(p: &Params, d: &Dg, i: usize) -> usize { (0..i.min(p.w)).map(|k| digit(d, p.h + i - k) << (2 * k)).sum() }
/// Masked address of a node; for i < w the window reaches back into the selector digits.
pub fn node_addr(p: &Params, inst: usize, i: usize, v: usize) -> u64 { let mut win = v as u64;
    for k in i..p.w.min(p.h + i) { win |= (inst as u64 >> (2 * (p.h + i - k - 1)) & 3) << (2 * k); } (inst as u64) << 20 | win }
pub fn sel_addr(p: &Params, j: usize, pre: usize) -> u64 { let mut win = 0; for k in 0..p.w.min(j) { win |= (pre as u64 >> (2 * (j - k - 1)) & 3) << (2 * k); } (pre as u64) << 20 | win }
/// Processing order inside a layer: the four nodes with common children are adjacent.
#[inline] pub fn ord(p: &Params, i: usize, v: usize) -> usize { if i < p.w { v } else { (v & (p.width() / 4 - 1)) << 2 | v >> (2 * (p.w - 1)) } }
#[inline] fn unord(p: &Params, i: usize, s: usize) -> usize { if i < p.w { s } else { s >> 2 | (s & 3) << (2 * (p.w - 1)) } }
/// In-place position: instance digit n lives in slot (n-1) mod w.
#[inline] pub fn pos(p: &Params, i: usize, v: usize) -> usize { let mut o = 0; for k in 0..i.min(p.w) { o |= (v >> (2 * k) & 3) << (2 * ((i - k - 1) % p.w)); } o }
fn third(o: &Blk, k: usize) -> Sec { let mut by = [0u8; 64]; for i in 0..8 { by[8 * i..8 * i + 8].copy_from_slice(&o[i].to_le_bytes()); }
    let mut s = [0u8; 24]; s[..21].copy_from_slice(&by[21 * k..21 * k + 21]); core::array::from_fn(|i| u64::from_le_bytes(s[8 * i..8 * i + 8].try_into().unwrap())) }
fn prf_blk(seed: &Dg, inst: usize, i: usize, s3: usize) -> Blk { xof(tw(T_PRF, i as u64, (inst as u64) << 20 | s3 as u64), seed, &[0; 8]) }
pub fn secret(p: &Params, seed: &Dg, inst: usize, i: usize, v: usize) -> Sec { let s = ord(p, i, v); third(&prf_blk(seed, inst, i, s / 3), s % 3) }
/// Replaces the labels of layer i+1 held in ram by those of layer i. Returns the row of node 'want' if asked.
pub fn step(p: &Params, seed: &Dg, pid: u64, inst: usize, i: usize, ram: &mut [Label], want: Option<usize>) -> Row {
    let (mut pb, mut b, mut out) = ([0; 8], [0; 8], Row::default()); let sh = 2 * (i % p.w);
    for s in 0..p.layer(i) { let v = unord(p, i, s); let at = pos(p, i, v);
        if i < p.lp() && (i < p.w || s & 3 == 0) { let base = at & !(3 << sh); for c in 0..4 { let l = ram[base | c << sh]; b[2 * c] = l[0]; b[2 * c + 1] = l[1]; } }
        if s % 3 == 0 { pb = prf_blk(seed, inst, i, s / 3); }
        let x = third(&pb, s % 3); if want == Some(v) { out = Row { x, b }; }
        ram[at] = label(pid, p.h + i, node_addr(p, inst, i, v), &x, &b); }
    out }
/// Streaming selector tree; instances arrive in digit-reversed order so that only 4h labels are held.
pub struct Top { p: Params, pid: u64, st: [Blk; HMAX], n: usize }
impl Top { pub fn new(p: &Params, pid: u64) -> Top { Top { p: *p, pid, st: [[0; 8]; HMAX], n: 0 } }
    pub fn inst(p: &Params, n: usize) -> usize { (0..p.h).map(|k| (n >> (2 * k) & 3) << (2 * (p.h - 1 - k))).sum() }
    pub fn push(&mut self, mut l: Label) -> Option<Label> { let inst = Top::inst(&self.p, self.n); self.n += 1;
        for j in (0..self.p.h).rev() { let c = inst >> (2 * j) & 3; self.st[j][2 * c] = l[0]; self.st[j][2 * c + 1] = l[1]; if c != 3 { return None; }
            l = label(self.pid, j, sel_addr(&self.p, j, inst & ((1 << (2 * j)) - 1)), &[0; 3], &self.st[j]); }
        Some(l) } }

/// A signer that holds only its seed. Every subkey is bound to the key index and to all parameters.
pub struct Device { pub p: Params, pub seed: Dg, kr: Dg, kmac: Dg, pub pid: u64 }
impl Device {
    pub fn new(sk: &Dg, index: u64, p: &Params) -> Device { assert!(p.ok()); let c = cat(&[index, p.word(), p.l as u64, 0], &Z);
        let a = xof(tw(T_KDF, 1, 0), sk, &c); let b = xof(tw(T_KDF, 2, 0), sk, &c);
        Device { p: *p, seed: a[..4].try_into().unwrap(), kr: a[4..].try_into().unwrap(), kmac: b[..4].try_into().unwrap(), pid: b[4] } }
    /// Emits each instance root (and, through 'layer', every layer of labels); returns the descriptor and a token for it.
    pub fn keygen(&self, ram: &mut [Label], mut root: impl FnMut(usize, Label), mut layer: impl FnMut(usize, usize, &[Label])) -> (Desc, Dg) {
        let p = &self.p; let mut top = Top::new(p, self.pid); let mut r = None;
        for n in 0..p.insts() { let inst = Top::inst(p, n);
            for i in (0..=p.lp()).rev() { step(p, &self.seed, self.pid, inst, i, ram, None); layer(inst, i, ram); }
            root(inst, ram[0]); r = top.push(ram[0]); }
        let r = r.unwrap(); let ak = [r[0], r[1], self.pid, p.word()]; (ak, self.token(&ak)) }
    fn token(&self, ak: &Desc) -> Dg { kdf(&self.kmac, 3, ak, &Z) }
    /// The host stores (ak, token); the device accepts only its own descriptor.
    pub fn owns(&self, ak: &Desc, token: &Dg) -> bool { self.token(ak) == *token }
    fn coin(&self, ak: &Desc, m: &Dg) -> (Dg, Dg) { grind(&kdf(&self.kr, 4, ak, m), ak, m) }
    /// Recomputes one instance; emits rows l-1 down to h. No host-cached label is read.
    pub fn sign(&self, ak: &Desc, token: &Dg, m: &Dg, ram: &mut [Label], mut emit: impl FnMut(usize, Row)) -> Option<Dg> {
        if !self.owns(ak, token) { return None; } let p = &self.p; let (r, d) = self.coin(ak, m); let inst = inst_of(p, &d);
        for i in (0..=p.lp()).rev() { emit(p.h + i, step(p, &self.seed, self.pid, inst, i, ram, Some(win_of(p, &d, i)))); } Some(r) }
    /// Emits only the secrets on the path; the host holds all labels.
    pub fn sign_secrets(&self, ak: &Desc, token: &Dg, m: &Dg, emit: impl FnMut(usize, Sec)) -> Option<Dg> {
        if !self.owns(ak, token) { return None; } let (r, d) = self.coin(ak, m); self.open(&d, emit); Some(r) }
    /// Opens a path for an arbitrary digest. Public only for the tests that show why the host must not choose R.
    pub fn open(&self, d: &Dg, mut emit: impl FnMut(usize, Sec)) { let p = &self.p; let inst = inst_of(p, d);
        for i in 0..=p.lp() { emit(p.h + i, secret(p, &self.seed, inst, i, win_of(p, d, i))); } }
}

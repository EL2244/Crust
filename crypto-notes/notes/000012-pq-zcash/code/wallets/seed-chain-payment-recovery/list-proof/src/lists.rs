//! The server's list and the reader's tuple, through the C code of reader/.
use crate::circuit::*;
use crate::gadgets::*;
use crate::plan::*;
use prover::hash::{blake3, bytes_of, Dg, IVW};
use std::ffi::c_void;

/// An excerpt, as in lists.c.
#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct Cut {
    pub date: u32,
    pub size: u8,
    pub fat: u8,
    pub long: u8,
    pad: u8,
    pub w: u64,
    pub n: u64,
    pub d: u64,
    pub o: u64,
    place: [u32; 2],
}
extern "C" {
    static mut NOX: i32;
    static mut JF: i32;
    fn h_init(chain: *const u8, net: u64);
    fn seed(s: u64);
    fn gen_block(o: *mut u8, height: u32, mean: f64, junk: i32, room: i64, branch: u32, count: *mut u32) -> i64;
    fn open_unit(blocks: *const u8, out: *mut u8, roots: *mut Dg) -> i64;
    fn check_unit(p: *const u8, len: i64, roots: *const Dg, c: *mut Cut, cap: i32) -> i32;
    fn st_new() -> *mut c_void;
    fn st_add(st: *mut c_void, unit: u32, c: *const Cut, n: i32, flags: *mut u8);
    fn relist(st: *mut c_void, unit: u32, c: *mut Cut, n: i32, list: *mut u8) -> i64;
    fn dec(list: *const u8, len: i64, unit: u32, c: *mut Cut, cap: i32, widths: *mut i32) -> i32;
    fn prod(c: *const Cut, n: i32, chi: *const u64, pi: *mut u64);
}
pub const BRANCHES: [u64; 2] = [1, 1];
/// bundles under one proof, as in opening.c
pub const PER: usize = 910;
const CAP: usize = 1 << 19;

/// The sort keys of the last 16 units, from which the flags follow.
pub struct Keys(*mut c_void);
impl Keys {
    pub fn new() -> Keys {
        unsafe {
            h_init([0; 32].as_ptr(), 1);
            Keys(st_new())
        }
    }
}
/// Eight generated blocks. junk is 0, or the groups in a bundle of junk, or 3 for all widths; fat is its share in 105.
pub fn generate(unit: u32, rate: f64, junk: i32, fat: i32) -> Vec<u8> {
    let (mut b, mut at) = (vec![0u8; (80e3 * 8.0 * rate) as usize + (24 << 20)], 0);
    for k in 0..8 {
        let mut n = 0;
        let len = unsafe {
            (NOX, JF) = (1, fat);
            seed((8 * unit + k) as u64);
            gen_block(b[at + 4..].as_mut_ptr(), 8 * unit + k, 75.0 * rate, junk, 1 << 21, 1, &mut n) as usize
        };
        b[at..at + 4].copy_from_slice(&n.to_le_bytes());
        at += 4 + len;
        b[at..at + 40].copy_from_slice(&[&[1, 0, 0, 0][..], &[k as u8 + 1; 32], &[1, 0, 0, 0]].concat()); // one mint
        at += 40;
    }
    b.truncate(at + 64);
    b
}
/// The block roots, the excerpts in tree order with their flags, and the list.
pub fn serve(keys: &Keys, unit: u32, blocks: &[u8]) -> ([Dg; 8], Vec<Cut>, Vec<u8>) {
    let (mut o, mut roots, mut c) = (vec![0u8; 2 * blocks.len() + 4096], [[0; 4]; 8], vec![Cut::default(); CAP]);
    unsafe {
        let len = open_unit(blocks.as_ptr(), o.as_mut_ptr(), roots.as_mut_ptr());
        let n = check_unit(o.as_ptr(), len, roots.as_ptr(), c.as_mut_ptr(), CAP as i32);
        c.truncate(usize::try_from(n).unwrap());
    }
    let list = list(keys, unit, &mut c);
    (roots, c, list)
}
/// Sets the flags of these excerpts and gives their list.
pub fn list(keys: &Keys, unit: u32, c: &mut [Cut]) -> Vec<u8> {
    let mut list = vec![0u8; 40 * c.len() + 64];
    let len = unsafe { relist(keys.0, unit, c.as_mut_ptr(), c.len() as i32, list.as_mut_ptr()) };
    list.truncate(usize::try_from(len).unwrap());
    list
}
pub fn decode(unit: u32, list: &[u8]) -> Option<(Vec<Cut>, [usize; 3])> {
    let (padded, mut c, mut w) = ([list, &[0; 16]].concat(), vec![Cut::default(); list.len() / 3 + 1], [0; 3]);
    let n = unsafe { dec(padded.as_ptr(), list.len() as i64, unit, c.as_mut_ptr(), c.len() as i32, w.as_mut_ptr()) };
    c.truncate(usize::try_from(n).ok()?);
    Some((c, w.map(|x| x as usize)))
}
pub fn product(c: &[Cut], chi: &[u64]) -> [u64; 3] {
    let mut pi = [0; 3];
    unsafe { prod(c.as_ptr(), c.len() as i32, chi.as_ptr(), pi.as_mut_ptr()) };
    pi
}
/// The reader's tuple. chi is the extended output of plain BLAKE3, on an input that no circuit hashes.
pub fn tuple(unit: u32, roots: &[Dg; 8], phi: &Dg, list: &[u8]) -> Option<([u64; 22], Vec<Cut>)> {
    let (c, w) = decode(unit, list)?;
    let up = |l: Vec<Dg>| l.chunks(2).map(|p| hash2(NODE, &p[0], &p[1])).collect::<Vec<_>>();
    let (u, fat) = (up(up(up(roots.to_vec())))[0], c.iter().filter(|x| x.fat == 1).count());
    let head = [&BRANCHES[..], &u, &[power((c.len() - fat) as u64), power(fat as u64), widths(w)], phi].concat();
    let chi = blake3(&IVW, 0, &[b"list proof: chi", bytes_of(&head), list].concat()).xof(6);
    Some(([&head[..], &chi, &product(&c, &chi)].concat().try_into().unwrap(), c))
}
/// The test of the flags against the sort keys.
pub fn flags_hold(keys: &Keys, unit: u32, c: &[Cut]) -> bool {
    let mut f = vec![0; c.len() + 1];
    unsafe { st_add(keys.0, unit, c.as_ptr(), c.len() as i32, f.as_mut_ptr()) };
    c.iter().zip(f).all(|(c, f)| c.long == f)
}
/// The prover's work on a unit, with the flags of these excerpts.
pub fn work(blocks: &[u8], cuts: &[Cut]) -> Work {
    let (mut u, mut flags) = (Unit::parse(blocks, PER, BRANCHES), cuts.iter().map(|c| c.long == 1));
    u.bundles().filter(|b| b.exact).for_each(|b| b.long.iter_mut().for_each(|f| *f = flags.next().unwrap()));
    u.work()
}

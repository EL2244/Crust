//! The sealer's kernels in C: transcript, table, layers, commitment and opening. They keep one format at a time, in global state.
use crate::field::*;
use crate::format::*;
use crate::layout::*;
use crate::oracle::*;
use std::arch::x86_64::__m512i as V;
use std::ffi::{c_char, CString};

#[repr(C)]
pub struct Tr {
    st: [u8; 32],
    pf: *mut u8,
    n: usize,
    len: usize,
    buf: *mut u8,
    nb: usize,
    ver: i32,
    bad: i32,
    calls: i64,
    rd: u32,
}
#[repr(C)]
pub struct Wt {
    low: [K; 16],
    inner: [K; 512],
    top: *mut K,
}
#[allow(improper_ctypes)]
extern "C" {
    fn tr_init(t: *mut Tr, proof: *mut u8, len: usize, unused: i32);
    fn tr_free(t: *mut Tr);
    fn tr_pub(t: *mut Tr, p: *const u8, n: usize);
    fn tr_sendb(t: *mut Tr, p: *mut u8, n: usize);
    fn tr_xof(t: *mut Tr, g: i32, out: *mut K, n: usize);
    fn seal_init(d: *const i32, shape: *const c_char, constants: *const [u32; 8], header: *mut i32);
    fn seal_tags(tags: *const u8);
    fn seal_block(unit: i64, al: i64) -> *mut V;
    fn seal_inputs(tile: i64, al: i64) -> *mut V;
    fn seal_trace();
    fn seal_commit(t: *mut Tr);
    fn seal_layers(t: *mut Tr, w: *mut Wt, folds: *mut K);
    fn seal_open(t: *mut Tr, w: *const Wt);
    fn seal_fold(w: *const Wt, low: *const K, s: *mut K);
    fn omp_set_num_threads(n: i32);
    static mut seal_count: [i32; 8];
    static mut seal_lazy: i32;
    static mut ly_mend: i32;
    static mut seal_grinding: f64;
    static mut seal_tries: f64;
    static mut seal_expected: f64;
    static mut eb_u: [[K; CUBE]; 8];
    static mut pc_xi: [K; 6];
    static mut pc_s: *const K;
}

/// The sealer's transcript.
pub struct Writer {
    t: Tr,
    proof: Vec<u8>,
}
impl Writer {
    pub fn new(g: &Oracle) -> Writer {
        unsafe {
            let mut w = Writer { t: std::mem::zeroed(), proof: vec![0; 1 << 21] };
            seal_tags(g.tags.concat().as_ptr());
            tr_init(&mut w.t, w.proof.as_mut_ptr(), w.proof.len(), 0);
            w
        }
    }
    pub fn len(&self) -> usize {
        self.t.n
    }
    pub fn finish(mut self) -> Vec<u8> {
        unsafe { tr_free(&mut self.t) };
        self.proof.truncate(self.t.n);
        self.proof
    }
}
impl Channel for Writer {
    fn public(&mut self, b: &[u8]) {
        unsafe { tr_pub(&mut self.t, b.as_ptr(), b.len()) }
    }
    fn message(&mut self, b: &mut [u8]) {
        unsafe { tr_sendb(&mut self.t, b.as_mut_ptr(), b.len()) }
    }
    fn draw(&mut self, bits: Option<u32>, n: usize) -> Vec<K> {
        let mut o = vec![K::ZERO; n];
        unsafe { tr_xof(&mut self.t, bits.map_or(-99, |b| b as i32), o.as_mut_ptr(), n) };
        o
    }
}

/// A weight as tables.
pub struct Dense {
    w: Box<Wt>,
    top: Vec<K>,
}
impl Dense {
    pub fn zero(lay: &Layout) -> Dense {
        let mut top = vec![K::ZERO; lay.units()];
        Dense { w: Box::new(Wt { low: [K::ZERO; 16], inner: [K::ZERO; 512], top: top.as_mut_ptr() }), top }
    }
    pub fn of(lay: &Layout, w: &Weight) -> Dense {
        let mut d = Dense::zero(lay);
        let (Inner::Eq(p), Top::List(u)) = (&w.inner, &w.top) else { unreachable!() };
        d.w.low[..lay.g].copy_from_slice(&w.low);
        d.w.inner.copy_from_slice(&eq_low(p));
        for (i, x) in u {
            d.top[*i] = *x;
        }
        d
    }
}

/// The table of one format. Only the newest value may be used.
pub struct Table {
    pub lay: Layout,
    _constants: Vec<[u32; 8]>,
}
unsafe impl Sync for Table {}
impl Table {
    pub fn new(f: &Format, lay: Layout, p: &Levels, constants: Vec<[u32; 8]>) -> Table {
        unsafe {
            omp_set_num_threads(rayon::current_num_threads() as i32);
            let nh = lay.nh();
            let d = [
                lay.g,
                lay.a[0],
                lay.a[1],
                lay.c[0],
                lay.c[1],
                lay.h[0],
                lay.h[1],
                lay.ln(),
                lay.chunks(),
                nh,
                (lay.tiles() << lay.g).div_ceil(1 << nh),
                f.x as usize,
            ]
            .map(|x| x as i32);
            for (i, v) in p.lv.iter().enumerate() {
                seal_count[i] = v.queries as i32;
            }
            let (shape, mut h) = (CString::new(f.shape_text(100 * f.unique as u32)).unwrap(), [0; 80]);
            seal_init(d.as_ptr(), shape.as_ptr(), constants.as_ptr(), h.as_mut_ptr());
            assert!(h[5] as usize == p.tail && p.lv.iter().enumerate().all(|(l, v)| h[14 + 8 * l] as usize == v.pins));
            Table { lay, _constants: constants }
        }
    }
    /// 64 rows of 32 lanes of 8 words. Callers write disjoint blocks.
    pub fn block(&self, unit: usize, al: usize) -> &mut [[u64; 8]] {
        unsafe { std::slice::from_raw_parts_mut(seal_block(unit as i64, al as i64) as *mut _, 2048) }
    }
    /// The inputs of a tile's calls: in each row 8 words of chaining value, 8 of constants and 16 of message, at place 2 * slot + half.
    pub fn inputs(&self, tile: usize, al: usize) -> &mut [[u32; 16]] {
        unsafe { std::slice::from_raw_parts_mut(seal_inputs(tile as i64, al as i64) as *mut _, 2048) }
    }
    /// Fill the tiles from the inputs.
    pub fn trace(&self) {
        unsafe { seal_trace() }
    }
    pub fn commit(&self, t: &mut Writer) {
        unsafe { seal_commit(&mut t.t) }
    }
    /// Returns, for layers 0 to 3, the weight, the weights on the cube and the fold.
    pub fn layers(&self, t: &mut Writer) -> Vec<(Dense, Vec<K>, Vec<K>)> {
        unsafe {
            let mut d: Vec<Dense> = (0..4).map(|_| Dense::zero(&self.lay)).collect();
            let mut w: Vec<Wt> = d.iter().map(|x| std::ptr::read(&*x.w)).collect();
            let mut s = vec![K::ZERO; 4 * CUBE];
            seal_layers(&mut t.t, w.as_mut_ptr(), s.as_mut_ptr());
            for (d, w) in d.iter_mut().zip(w) {
                *d.w = w;
            }
            let u = &*std::ptr::addr_of!(eb_u);
            d.into_iter()
                .zip(s.chunks(CUBE))
                .enumerate()
                .map(|(l, (d, s))| (d, u[2 + l].to_vec(), s.to_vec()))
                .collect()
        }
    }
    /// The fold of the table under a weight, on the cube.
    pub fn fold(&self, d: &Dense) -> Vec<K> {
        unsafe {
            let (low, mut s) = (eq_top(&d.w.low[..self.lay.g]), vec![K::ZERO; CUBE]);
            seal_fold(&*d.w, low.as_ptr(), s.as_mut_ptr());
            s
        }
    }
    /// The switch, the levels and the tail, for the weights nu^m w_m. At most eight.
    pub fn open(&self, t: &mut Writer, mut w: Vec<Dense>, nu: K, xi: [K; 6], s: &[K]) {
        unsafe {
            for (d, n) in w.iter_mut().zip(powers(nu, 8)) {
                for x in &mut d.top {
                    *x *= n;
                }
            }
            while w.len() < 8 {
                w.push(Dense::zero(&self.lay));
            }
            let wt: Vec<Wt> = w.iter().map(|x| std::ptr::read(&*x.w)).collect();
            (pc_xi, pc_s) = (xi, s.as_ptr());
            seal_open(&mut t.t, wt.as_ptr());
        }
    }
}
/// Milliseconds spent on nonces, the number of tries and its mean, since the last call.
pub fn grinding() -> (f64, f64, f64) {
    unsafe {
        let r = (seal_grinding, seal_tries, seal_expected);
        (seal_grinding, seal_tries, seal_expected) = (0., 0., 0.);
        r
    }
}
/// Cheating in the kernels: skip grinding; mend the last claim of each layer step.
pub fn cheat(lazy: bool, mend: bool) {
    unsafe { (seal_lazy, ly_mend) = (lazy as i32, mend as i32) }
}

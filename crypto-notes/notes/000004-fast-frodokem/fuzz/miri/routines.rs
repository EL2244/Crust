//! The symbols of the 40 routines, defined in Rust. Each makes references of its pointers, at the extents
//! that the Kani harnesses check, and keeps them while the routine itself, in a shared library, runs on
//! copies. That way Miri judges the pointers, and no code that it cannot see shares the crate's memory. The
//! `rows_sa` routines, given a pointer into a buffer, have here only the extent that they read from it.

use core::slice::{from_raw_parts, from_raw_parts_mut};

#[repr(align(64))]
struct Line(#[allow(dead_code)] [u8; 64]);

struct Region<'a> {
    read: Option<&'a [u8]>,
    write: Option<&'a mut [u8]>,
    copy: Vec<Line>,
}

impl Region<'_> {
    unsafe fn new(at: *mut u8, len: usize, written: bool) -> Self {
        let read = (!written).then(|| unsafe { from_raw_parts(at, len) });
        let write = written.then(|| unsafe { from_raw_parts_mut(at, len) });
        Self { read, write, copy: Vec::with_capacity(len / 64 + 1) }
    }

    fn copied(&mut self) -> *mut u8 {
        let (from, to) = (self.read.or(self.write.as_deref()).unwrap(), self.copy.as_mut_ptr().cast());
        unsafe { from.as_ptr().copy_to(to, from.len()) };
        to
    }

    fn back(&mut self) {
        if let Some(to) = &mut self.write {
            unsafe { to.as_mut_ptr().copy_from(self.copy.as_ptr().cast(), to.len()) };
        }
    }
}

/// Names, the rows or states `k` of the variant, the arguments, and the bytes read or written at each pointer.
macro_rules! routines {
    ($($($name:ident $($k:literal)?),+ => |$v:pat_param| $args:tt $regions:tt)*) => {
        $($(routines!(@ $name ($($k)?) $v, $args $regions);)+)*
    };
    (@ $name:ident $k:tt $v:pat_param, ($($arg:ident: $ty:ty),*) {$($at:ident: $how:ident $len:expr),*}) => {
        #[unsafe(export_name = concat!("fastfrodo_", stringify!($name)))]
        unsafe extern "C" fn $name($($arg: $ty),*) {
            unsafe extern "C" {
                #[link_name = concat!("native_fastfrodo_", stringify!($name))]
                fn native($($arg: $ty),*);
            }
            #[allow(unused_parens)]
            let $v = $k;
            $(let mut $at = unsafe { Region::new($at, $len, stringify!($how) == "written") };)*
            {
                $(let $at = $at.copied();)*
                unsafe { native($($arg),*) };
            }
            $($at.back();)*
        }
    };
}

type P = *mut u8;
type N = usize;

#[cfg(target_arch = "x86_64")]
routines! {
    sha3_keccak_f1600_x1_scalar, sha3_keccak_f1600_x1_avx512 => |()| (a: P, rc: P) {a: written 200, rc: read 192}
    sha3_keccak_f1600_x2_avx2 => |()| (a: P, rc: P, counts: P) {a: written 400, rc: read 192, counts: read 640}
    frodo_sample => |()| (x: P, cdf: P, len: N) {x: written len, cdf: read 24}
    frodo_rows_as_avx2, frodo_rows_as_vl, frodo_rows_as_vnni => |()|
        (out: P, s: P, rows: P, n: N, stride: N, count: N)
        {out: written 16 * count, s: read 16 * n, rows: read count * stride}
    frodo_rows_sa_avx2 4, frodo_rows_sa_vl 8, frodo_rows_sa_vnni 8 => |k|
        (out: P, column: P, rows: P, n: N, stride: N)
        {out: written 16 * n, column: read 14 * n + 2 * k, rows: read k * stride}
    frodo_shake_rows4_avx2 4, frodo_shake_rows4_vl 4, frodo_shake_rows8 8 => |k|
        (out: P, seed: P, rc: P, first: N, blocks: N, stride: N)
        {out: written k * stride, seed: read 16, rc: read 192}
    frodo_sponge2 => |()| (st: P, table: P, input: P, out: P, blocks: N, rates: N)
        {st: written 400, table: read 1088, input: read blocks * (rates & 0xffff), out: written blocks * (rates >> 16)}
    frodo_aes_as_aesni, frodo_aes_as_vaes, frodo_aes_as_vl, frodo_aes_as_vnni, frodo_aes_as_wino,
    frodo_aes_sa_aesni, frodo_aes_sa_vaes, frodo_aes_sa_vl, frodo_aes_sa_vnni, frodo_aes_sa_wino => |()|
        (out: P, s: P, rk: P, stream: P, scratch: P, shape: N)
        {out: written 16 * (shape & 0xffff), s: read 16 * (shape & 0xffff), rk: read 176,
         stream: written (shape >> 16 & 0xffff) * (shape >> 32), scratch: written 30_976 + 16 * (shape & 0xffff)}
}

#[cfg(target_arch = "aarch64")]
routines! {
    sha3_keccak_f1600_x1_scalar, sha3_keccak_f1600_x1_sha3 => |()| (a: P, rc: P) {a: written 200, rc: read 192}
    frodo_sample => |()| (x: P, len: N, cdf: P) {x: written len, cdf: read 24}
    frodo_prep_mla, frodo_prep_dot => |()| (tab: P, s: P, rk: P, n: N, step: N)
        {tab: written 32 * n + 256, s: read 16 * n, rk: read 176}
    frodo_sa_mla, frodo_sa_dot => |()| (out: P, tab: P, rk: P, n: N, first: N, states: P, count: N, rc: P)
        {out: written 128, tab: written 32 * n + 256, rk: read 176, states: written 200 * count, rc: read 192}
    frodo_as_mla 8, frodo_as_dot 4 => |k| (out: P, tab: P, rk: P, n: N, first: N, states: P, count: N, rc: P)
        {out: written 16 * k, tab: read 32 * n + 256, rk: read 176, states: written 200 * count, rc: read 192}
    frodo_rows_as_mla, frodo_rows_as_dot => |()| (out: P, rows: P, stride: N, tab: P, n: N)
        {out: written 64, rows: read 4 * stride, tab: read 32 * n + 256}
    frodo_rows_sa_mla, frodo_rows_sa_dot => |()| (out: P, rows: P, stride: N, part: P, n: N, count: N)
        {out: written 16 * n, rows: read count * stride, part: read 32 * count}
    frodo_squeeze2 2, frodo_squeeze3 3, frodo_squeeze4 4 => |k| (out: P, stride: N, states: P, blocks: N, rc: P)
        {out: written k * stride, states: read 200 * k, rc: read 192}
}

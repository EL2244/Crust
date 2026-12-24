//! The crate of ../../code/small under the names of its fastp.h, for diff.c. Curves, keys, peers and extras hold pointers to the crate's values.
use fastp::*;
use std::slice::{from_raw_parts as sl, from_raw_parts_mut as slm};
#[repr(C)]
pub struct C {
    a: Option<&'static P384<'static>>,
    b: Option<&'static P521<'static>>,
}
static mut WORK: Work = Work::new();
#[allow(static_mut_refs)]
unsafe fn w() -> &'static mut Work {
    &mut WORK
}
#[no_mangle]
pub extern "C" fn fastp_cpu() -> u32 {
    Cpu::detect().bits() & !Cpu::AVX512
}
#[no_mangle]
pub unsafe extern "C" fn fastp_init_with(c: *mut C, _: *mut u8, bits: i32, m: u32, me: u32) -> i32 {
    let cpu = Cpu::from_bits(m | Cpu::detect().bits() & Cpu::AVX512);
    let words = vec![0u64; CURVE_WORDS].leak();
    c.write(if bits == 384 {
        C { a: Some(Box::leak(Box::new(P384::with(words, w(), cpu, me as usize).unwrap()))), b: None }
    } else {
        C { a: None, b: Some(Box::leak(Box::new(P521::with(words, w(), cpu, me as usize).unwrap()))) }
    });
    0
}
macro_rules! on { ($c:ident, $x:ident, $L:ident, $e:expr) => { if let Some($x) = $c.a { const $L: usize = 48; $e } else { let $x = $c.b.unwrap(); const $L: usize = 66; $e } } }
unsafe fn sec<const L: usize>(p: *const u8) -> Secret<L> {
    Secret(*(p as *const [u8; L]))
}
unsafe fn two<const L: usize>(p: *const u8) -> [[u8; L]; 2] {
    *(p as *const [[u8; L]; 2])
}
unsafe fn put<const L: usize>(o: *mut u8, r: Result<[[u8; L]; 2], Error>) -> i32 {
    slm(o, 2 * L).copy_from_slice(r.unwrap_or([[0; L]; 2]).as_flattened());
    r.is_err() as i32
}
unsafe fn keep<T>(k: *mut *mut u8, r: Result<T, Error>) -> i32 {
    if !(*k).is_null() {
        drop(Box::from_raw(*k as *mut T))
    }
    match r {
        Ok(x) => {
            *k = Box::into_raw(Box::new(x)).cast();
            0
        }
        Err(_) => {
            *k = std::ptr::null_mut();
            1
        }
    }
}
#[no_mangle]
pub unsafe extern "C" fn fastp_public_key(c: &C, _: *mut u8, o: *mut u8, d: *const u8) -> i32 {
    on!(c, x, L, put(o, x.public_key(w(), &sec::<L>(d)).map(|q| q.0)))
}
#[no_mangle]
pub unsafe extern "C" fn fastp_ecdh(c: &C, _: *mut u8, o: *mut u8, d: *const u8, p: *const u8, seed: *const u8) -> i32 {
    on!(c, x, L, {
        let mut s = Secret([9; L]);
        let r = x.ecdh(w(), &mut s, &sec::<L>(d), &Point(two::<L>(p)), &sec::<32>(seed));
        slm(o, L).copy_from_slice(&s.0);
        r.is_err() as i32
    })
}
#[no_mangle]
pub unsafe extern "C" fn fastp_sign(c: &C, _: *mut u8, o: *mut u8, d: *const u8, k: *const u8, e: *const u8, n: usize) -> i32 {
    on!(c, x, L, put(o, x.sign(w(), &sec::<L>(d), &sec::<L>(k), sl(e, n)).map(|q| q.0)))
}
#[no_mangle]
pub unsafe extern "C" fn fastp_verify(c: &C, _: *mut u8, p: *const u8, e: *const u8, n: usize, s: *const u8) -> i32 {
    on!(c, x, L, x.verify(w(), &Point(two::<L>(p)), sl(e, n), &Signature(two::<L>(s))).is_err() as i32)
}
#[no_mangle]
pub unsafe extern "C" fn fastp_prepare_key(c: &C, _: *mut u8, k: *mut *mut u8, p: *const u8) -> i32 {
    on!(c, x, L, keep(k, x.prepare_key(w(), vec![7u64; KEY_WORDS], &Point(two::<L>(p)))))
}
#[no_mangle]
pub unsafe extern "C" fn fastp_verify_prepared(c: &C, _: *mut u8, k: *const *const u8, e: *const u8, n: usize, s: *const u8) -> i32 {
    if (*k).is_null() {
        return 1;
    }
    on!(c, x, L, x.verify_prepared(w(), &*(*k as *const Key<L, Vec<u64>>), sl(e, n), &Signature(two::<L>(s))).is_err() as i32)
}
#[no_mangle]
pub unsafe extern "C" fn fastp_prepare_peer(c: &C, _: *mut u8, k: *mut *mut u8, p: *const u8, seed: *const u8) -> i32 {
    on!(c, x, L, keep(k, x.prepare_peer(w(), vec![7u64; PEER_WORDS], &Point(two::<L>(p)), &sec::<32>(seed))))
}
#[no_mangle]
pub unsafe extern "C" fn fastp_ecdh_prepared(c: &C, _: *mut u8, o: *mut u8, d: *const u8, k: *const *const u8) -> i32 {
    on!(c, x, L, {
        if (*k).is_null() {
            slm(o, L).fill(0);
            return 1;
        }
        let mut s = Secret([9; L]);
        let r = x.ecdh_prepared(w(), &mut s, &sec::<L>(d), &*(*k as *const Peer<L, Vec<u64>>));
        slm(o, L).copy_from_slice(&s.0);
        r.is_err() as i32
    })
}

type X = *const *const u8;
unsafe fn ex<const L: usize>(e: X) -> &'static Extra<'static, L> {
    &*(*e as *const Extra<'static, L>)
}
unsafe fn pts<const L: usize>(p: *const u8, n: usize) -> Vec<Point<L>> {
    (0..n).map(|i| Point(two::<L>(p.add(2 * L * i)))).collect()
}
unsafe fn outp<const L: usize>(o: *mut u8, v: &[Point<L>]) {
    for (i, q) in v.iter().enumerate() {
        slm(o.add(2 * L * i), 2 * L).copy_from_slice(q.0.as_flattened())
    }
}
#[no_mangle]
pub unsafe extern "C" fn fastp_extend(c: &C, e: *mut *const u8) -> i32 {
    on!(c, x, L, {
        let v: Extra<'static, L> = x.extend(vec![0u64; EXTRA_WORDS].leak(), w()).unwrap();
        *e = Box::into_raw(Box::new(v)).cast();
        0
    })
}
#[no_mangle]
pub unsafe extern "C" fn fastp_check_point(c: &C, _: *mut u8, p: *const u8) -> i32 {
    on!(c, x, L, x.check_point(w(), &Point(two::<L>(p))).is_err() as i32)
}
#[no_mangle]
pub unsafe extern "C" fn fastp_multiply(c: &C, e: X, _: *mut u8, o: *mut u8, d: *const u8, p: *const u8, seed: *const u8) -> i32 {
    on!(c, _x, L, {
        let mut s = Secrets([[9; L]; 2]);
        let r = ex::<L>(e).multiply(w(), &mut s, &sec::<L>(d), &Point(two::<L>(p)), &sec::<32>(seed));
        slm(o, 2 * L).copy_from_slice(s.0.as_flattened());
        r.is_err() as i32
    })
}
#[no_mangle]
pub unsafe extern "C" fn fastp_public_keys8(c: &C, e: X, _: *mut u8, o: *mut u8, d: *const u8) -> i32 {
    on!(c, _x, L, ex::<L>(e).public_keys8(w(), &mut *(o as *mut [[[u8; L]; 2]; 8]), &Secrets(*(d as *const [[u8; L]; 8]))).is_err() as i32)
}
#[no_mangle]
pub unsafe extern "C" fn fastp_sign8(c: &C, e: X, _: *mut u8, o: *mut u8, d: *const u8, k: *const u8, g: *const u8, n: usize) -> i32 {
    on!(
        c,
        _x,
        L,
        ex::<L>(e)
            .sign8(
                w(),
                &mut *(o as *mut [[[u8; L]; 2]; 8]),
                &Secrets(*(d as *const [[u8; L]; 8])),
                &Secrets(*(k as *const [[u8; L]; 8])),
                sl(g, 8 * n)
            )
            .is_err() as i32
    )
}
#[no_mangle]
pub unsafe extern "C" fn fastp_decompress(c: &C, e: X, _: *mut u8, o: *mut u8, p: *const u8, n: usize) -> i32 {
    on!(c, _x, L, {
        let mut v = vec![Point([[9; L]; 2]); n];
        let r = ex::<L>(e).decompress(w(), &mut v, sl(p, n * (L + 1)));
        outp(o, &v);
        r.is_err() as i32
    })
}
#[no_mangle]
pub unsafe extern "C" fn fastp_multiples(c: &C, e: X, _: *mut u8, o: *mut u8, p: *const u8, n: i32) -> i32 {
    on!(c, _x, L, {
        let mut v = vec![Point([[9; L]; 2]); n as usize];
        let r = ex::<L>(e).multiples(w(), &mut v, &Point(two::<L>(p)));
        outp(o, &v);
        r.is_err() as i32
    })
}
#[no_mangle]
pub unsafe extern "C" fn fastp_verify_multiples(c: &C, e: X, _: *mut u8, m: *const u8, k: i32, g: *const u8, n: usize, s: *const u8) -> i32 {
    on!(c, _x, L, ex::<L>(e).verify_multiples(w(), &pts::<L>(m, k as usize), sl(g, n), &Signature(two::<L>(s))).is_err() as i32)
}
#[no_mangle]
pub unsafe extern "C" fn fastp_verify_even(c: &C, e: X, _: *mut u8, p: *const u8, g: *const u8, n: usize, s: *const u8) -> i32 {
    on!(c, _x, L, ex::<L>(e).verify_even(w(), &Point(two::<L>(p)), sl(g, n), &Signature(two::<L>(s))).is_err() as i32)
}
unsafe fn cl<const L: usize>(p: *const u8) -> Claim<L> {
    Claim { key: Point(two::<L>(p)), r: Point(two::<L>(p.add(2 * L))), s: *(p.add(4 * L) as *const [u8; L]), h: *(p.add(5 * L) as *const [u8; L]) }
}
#[no_mangle]
pub unsafe extern "C" fn fastp_check_claim(c: &C, e: X, _: *mut u8, p: *const u8) -> i32 {
    on!(c, _x, L, ex::<L>(e).check_claim(w(), &cl::<L>(p)).is_err() as i32)
}
#[no_mangle]
pub unsafe extern "C" fn fastp_check_claims(c: &C, e: X, _: *mut u8, room: *mut u64, p: *const u8, z: *const u8, n: usize) -> i32 {
    on!(c, _x, L, {
        let v: Vec<Claim<L>> = (0..n).map(|i| cl::<L>(p.add(6 * L * i))).collect();
        ex::<L>(e).check_claims(w(), slm(room, ROOM_WORDS), &v, sl(z as *const [u8; 16], n)).is_err() as i32
    })
}

//! Adapter (../../adapter.h) for Verified Garbage, in a crate of its own.  Its argument is the name in the results.
#![allow(dead_code)]
use std::ffi::{c_char, c_int, c_void, CStr, CString};

#[repr(C)]
pub struct Input {
    len: usize,
    digest_len: usize,
    d: [u8; 66],
    k: [u8; 66],
    a: [u8; 66],
    b: [u8; 66],
    x: [u8; 66],
    y: [u8; 66],
    q: [u8; 133],
    p: [u8; 133],
    msg: [u8; 32],
    digest: [u8; 64],
    sig: [u8; 132],
}

impl Input {
    fn point<'a>(&self, p: &'a [u8]) -> &'a [u8] {
        &p[..1 + 2 * self.len]
    }
    fn digest(&self) -> &[u8] {
        &self.digest[..self.digest_len]
    }
    fn sig(&self) -> &[u8] {
        &self.sig[..2 * self.len]
    }
}

/// Where a timed call leaves its result.
struct Out {
    len: usize,
    bytes: [u8; 199],
}
impl Out {
    fn put(&mut self, parts: &[&[u8]]) {
        self.len = 0;
        for p in parts {
            self.bytes[self.len..self.len + p.len()].copy_from_slice(p);
            self.len += p.len();
        }
    }
}

/// The timed part of an operation, and the function that parses inputs and makes it.
type Run = Box<dyn FnMut(usize, &mut Out)>;
type Prepare = fn(&'static [Input]) -> Run;

#[repr(C)]
pub struct Op {
    curve: *const c_char,
    name: *const c_char,
    variant: *const c_char,
    note: *const c_char,
    batch: u32,
    chain: u32,
    prepare: unsafe extern "C" fn(*const Op, *const Input, usize) -> *mut c_void,
    run: unsafe extern "C" fn(*mut c_void, usize) -> c_int,
    result: unsafe extern "C" fn(*mut c_void, usize, *mut u8) -> usize,
    release: unsafe extern "C" fn(*mut c_void),
    private: Prepare,
}

#[repr(C)]
pub struct Lib {
    abi: u32,
    name: *const c_char,
    version: *const c_char,
    n_ops: usize,
    ops: *const Op,
}

unsafe extern "C" fn prepare(op: *const Op, pool: *const Input, n: usize) -> *mut c_void {
    let run = ((*op).private)(std::slice::from_raw_parts(pool, n));
    Box::into_raw(Box::new((run, Out { len: 0, bytes: [0; 199] }))).cast()
}
unsafe extern "C" fn run(state: *mut c_void, i: usize) -> c_int {
    let (run, out) = &mut *state.cast::<(Run, Out)>();
    run(i, out); // failures panic
    0
}
unsafe extern "C" fn result(state: *mut c_void, _: usize, to: *mut u8) -> usize {
    let out = &(*state.cast::<(Run, Out)>()).1;
    std::ptr::copy_nonoverlapping(out.bytes.as_ptr(), to, out.len);
    out.len
}
unsafe extern "C" fn release(state: *mut c_void) {
    drop(Box::from_raw(state.cast::<(Run, Out)>()));
}

fn text(s: &str) -> *const c_char {
    CString::new(s).unwrap().into_raw()
}
fn op(curve: &str, name: &str, note: &str, private: Prepare) -> Op {
    let (curve, name, variant, note) = (text(curve), text(name), text(""), text(note));
    Op { curve, name, variant, note, batch: 1, chain: 1, prepare, run, result, release, private }
}
fn each<T>(pool: &'static [Input], f: impl Fn(&'static Input) -> T) -> Vec<T> {
    pool.iter().map(f).collect()
}


unsafe extern "C" { fn getrandom(b: *mut u8, n: usize, f: u32) -> isize; }
macro_rules! vg {
    ($C:ident, $name:expr, $H:ty, $n:literal, $h:literal) => {{
        use verified_garbage::ec::{$C, PrivateKey, PublicKey};
        fn key(s: &[u8]) -> PrivateKey<$C> { PrivateKey::from_bytes(s[..$n].try_into().unwrap()) }
        fn point(s: &[u8]) -> PublicKey<$C> { PublicKey::from_bytes(s[..2 * $n + 1].try_into().unwrap()) }
        vec![
            op($name, "mul_base", "PrivateKey::public_key", |pool| {
                let k = each(pool, |v| key(&v.k));
                Box::new(move |i, out| out.put(&[k[i].public_key().unwrap().as_bytes()]))
            }),
            op($name, "ecdh", "PublicKey::from_bytes, PrivateKey::exchange (validates the point)", |pool| {
                let k = each(pool, |v| key(&v.k));
                Box::new(move |i, out| out.put(&[&k[i].exchange(&point(&pool[i].p)).unwrap()[..]]))
            }),
            op($name, "sign", "PrivateKey::sign_prehashed (nonce by RFC 6979)", |pool| {
                let d = each(pool, |v| key(&v.d));
                Box::new(move |i, out| out.put(&[&d[i].sign_prehashed::<$H>(pool[i].digest[..$h].try_into().unwrap()).unwrap()[..]]))
            }),
            op($name, "verify", "PublicKey::verify_prehashed; the key holds bytes, validated in every call", |pool| {
                let q = each(pool, |v| point(&v.q));
                Box::new(move |i, out| {
                    let v = &pool[i];
                    out.put(&[&[q[i].verify_prehashed::<$H>(v.digest[..$h].try_into().unwrap(), v.sig[..2 * $n].try_into().unwrap()).is_ok() as u8]])
                })
            }),
            op($name, "keygen", "getrandom, PrivateKey::from_bytes, public_key", |_| {
                Box::new(move |_, out| loop {
                    let mut d = [0u8; $n];
                    assert_eq!(unsafe { getrandom(d.as_mut_ptr(), $n, 0) }, $n);
                    if $n == 66 { d[0] &= 1 }
                    if let Ok(q) = key(&d).public_key() { return out.put(&[&d, q.as_bytes()]) }
                })
            }),
        ]
    }};
}

#[no_mangle]
pub unsafe extern "C" fn bench_open(arg: *const c_char) -> *const Lib {
    use verified_garbage::hashes::{sha384::Sha384, sha512::Sha512};
    let name = CStr::from_ptr(arg).to_str().unwrap();
    let ops = vec![vg!(P384, "P-384", Sha384, 48, 48), vg!(P521, "P-521", Sha512, 66, 64)];
    let ops: &[Op] = ops.into_iter().flatten().collect::<Vec<_>>().leak();
    Box::leak(Box::new(Lib { abi: 2, name: text(name), version: text("release, default features"), n_ops: ops.len(), ops: ops.as_ptr() }))
}

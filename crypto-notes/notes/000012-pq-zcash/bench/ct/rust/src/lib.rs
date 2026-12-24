//! The adapter (tools/ct) for the KEMs in Rust: the Gaussian sets of the cell prototype and of the lattice node,
//! and the wrappers and the padding code of the sealed cells.
mod arena;
#[path = "../../../../../../tools/ct/ct.rs"]
mod ct;
// The lattice node's crate is a static library, so its modules are compiled here.
#[path = "../../../../code/systems/lattice-node-design/slot-kem/src/code.rs"]
mod code;
#[path = "../../../../code/systems/lattice-node-design/slot-kem/src/diversified.rs"]
mod diversified;
#[path = "../../../../code/systems/lattice-node-design/slot-kem/src/hash.rs"]
mod hash;
#[path = "../../../../code/systems/lattice-node-design/slot-kem/src/slot.rs"]
mod slot;

use ct::{ct_mark, Lib, Op};
use kem::{hash::*, mlkem::Inner, pad, selftest::untested, Dg, Kem, Ks, Mk, Mks};
use std::{ffi::CStr, slice::from_raw_parts as bytes};

#[global_allocator]
static HEAP: arena::Heap = arena::Heap;

unsafe fn put<T>(p: *mut u8, x: T) { p.cast::<T>().write_unaligned(x) }
unsafe fn get<T>(p: *const u8) -> T { p.cast::<T>().read_unaligned() }
fn verdict(ok: bool, d: [u8; 16], mu: [u8; 32]) -> ([u8; 16], [u8; 32], u8) { (d, mu, ok as u8) }

const CASES: &CStr = c"Case:valid|filler|other|zeros|ones|first-byte|last-byte|first-scope|last-scope,Key:32,coins:32";
const PLAIN_CASES: &CStr = c"Case:valid|filler|other|zeros|ones|first-byte|last-byte,Key:32,coins:32";
/// Changes a payment as the case says, and tells whether it stays valid.
fn alter(case: u8, c: &mut [u8], filler: &[u8]) -> bool {
    match case {
        1 => c.copy_from_slice(filler),
        3 => c.fill(0),
        4 => c.fill(255),
        5 => c[0] ^= 1,
        6 => c[c.len() - 1] ^= 1,
        _ => {}
    }
    case == 0 || case > 6
}

// ---- the Gaussian sets, whose keys hold no pointers
macro_rules! gaussian {
    ($name:ident, $set:path, $K:ident, $Dk:path) => {
        mod $name {
            use super::*;
            use $set::{chi as sampler, $K as K, LC, LS};
            use $Dk as Dk;
            #[repr(C)]
            pub struct Trial { sk: <K as Dk>::Sk, dt: Dg, c: [u8; LC + 16], ad: Dg }
            fn tag(dt: &Dg, d: &[u8; 16]) -> Dg { f(dt, "sg", &[&[0; 32], d]) }
            pub unsafe extern "C" fn payment(_: &Op, work: *mut u8, secret: *mut u8, input: *const u8) {
                let (case, dt, r): (u8, Dg, Dg) = (*input, get(input.add(1)), get(input.add(33)));
                let (d, mu, ad) = (fa(&r, "d", &[]), K::seed(fa(&r, "mu", &[])), f(&r, "ad", &[]));
                let payee = if case == 2 { r } else { dt };
                let sg = tag(&payee, &d);
                let mut c = K::enc(&d, &sg, &K::addr(&K::key(&f(&payee, "kem", &[])), &d, &sg), &mu, &ad);
                let (valid, sk) = (alter(case, &mut c, &K::fill(&r)), K::key(&f(&dt, "kem", &[])));
                assert_eq!(K::dec(&sk, &|d| tag(&dt, d), &c, &ad).0, valid);
                put(work, Trial { sk, dt, c: c.try_into().unwrap(), ad });
                secret.write_bytes(1, std::mem::offset_of!(Trial, ad));
            }
            pub unsafe extern "C" fn dec(_: &Op, out: *mut u8, work: *const u8) -> i32 {
                let w = &*work.cast::<Trial>();
                let (ok, d, mu) = K::dec(&w.sk, &|d| tag(&w.dt, d), &w.c, &w.ad);
                put(out, verdict(ok, d, mu));
                0
            }
            pub unsafe extern "C" fn key(_: &Op, out: *mut u8, work: *const u8) -> i32 { put(out, K::key(&get(work))); 0 }
            pub unsafe extern "C" fn chi(_: &Op, out: *mut u8, work: *const u8) -> i32 { put(out, sampler::<3>(bytes(work, LS))); 0 }
            pub const fn ops(set: &'static CStr) -> [Op; 3] {
                [Op::new(set, c"chi", c"Words:3456", 3072, chi),
                 Op::new(set, c"key", c"Key:32", size_of::<<K as Dk>::Sk>(), key),
                 Op::new(set, c"dec", PLAIN_CASES, 49, dec).prepared(size_of::<Trial>(), payment)]
            }
            pub fn warm() { K::key(&[0; 4]); }
        }
    };
}
gaussian!(l34, delivery::l34, Gauss, delivery::Dk);
gaussian!(l35, delivery::l35, Gauss, delivery::Dk);
gaussian!(node, crate::diversified, Div, crate::slot::Dk);

// ---- the wrappers: work holds the other inputs in its first ROOM bytes, and then the key
const ROOM: usize = 2048;
trait Scoped: Kem {
    const SCOPES: usize;
    const WORK: usize;
    fn scope_of(key: &Self::Key, d: &[u8; 16]) -> usize;
}
macro_rules! scoped {
    ($($K:ident, $g:literal, $kb:literal;)*) => {$(
        impl Scoped for $K {
            const SCOPES: usize = $g;
            const WORK: usize = $kb << 10;
            fn scope_of(key: &Self::Key, d: &[u8; 16]) -> usize { $K::scope(key, d) }
        }
    )*};
}
scoped!(Mk, 8, 177; Mks, 8, 177; Ks, 4, 153;);

unsafe fn keep<K: Scoped>(work: *mut u8, secret: *mut u8, dt: &Dg) {
    arena::store(work.add(ROOM), secret.add(ROOM), K::WORK - ROOM, |other| K::key(&dt.map(|x| x ^ other.wrapping_neg())));
}
unsafe extern "C" fn payment<K: Scoped>(_: &Op, work: *mut u8, secret: *mut u8, input: *const u8) {
    untested(|| {
        let (case, dt, r): (u8, Dg, Dg) = (*input, get(input.add(1)), get(input.add(33)));
        let (key, mu, ad) = (K::key(&dt), K::seed(fa(&r, "mu", &[])), f(&r, "ad", &[]));
        let wanted = |d: &[u8; 16]| case < 7 || K::scope_of(&key, d) == if case == 7 { 0 } else { K::SCOPES - 1 };
        let d = (0u32..).map(|i| fa(&r, "d", &[&i.to_le_bytes()])).find(wanted).unwrap();
        let stranger = K::key(&r);
        let payee = if case == 2 { &stranger } else { &key };
        let mut c = K::enc(&d, &K::tag(payee, &d), &K::addr(payee, &d), &mu, &ad);
        let valid = alter(case, &mut c, &K::fill(&r));
        assert_eq!(K::dec(&key, &c, &ad).ok, valid);
        put(work, ad);
        work.add(32).copy_from(c.as_ptr(), K::CT);
        secret.add(32).write_bytes(1, K::CT);
        keep::<K>(work, secret, &dt);
    })
}
unsafe extern "C" fn dec<K: Scoped>(_: &Op, out: *mut u8, work: *const u8) -> i32 {
    let key = arena::load(work.add(ROOM));
    ct_mark();
    let r = K::dec(key, bytes(work.add(32), K::CT), &*work.cast());
    put(out, verdict(r.ok, r.d, r.n));
    0
}
unsafe extern "C" fn diversifier<K: Scoped>(_: &Op, work: *mut u8, secret: *mut u8, input: *const u8) {
    work.copy_from(input, 16);
    secret.write_bytes(1, 16);
    untested(|| { keep::<K>(work, secret, &get(input.add(16))); K::addr(&K::key(&[0; 4]), &[0; 16]) });
}
unsafe extern "C" fn addr<K: Scoped>(_: &Op, out: *mut u8, work: *const u8) -> i32 {
    let key = arena::load(work.add(ROOM));
    ct_mark();
    out.copy_from(untested(|| K::addr(key, &*work.cast())).as_ptr(), K::EK);
    0
}
const fn wrapper<K: Scoped>(set: &'static CStr) -> [Op; 2] {
    [Op::new(set, c"addr", c"D:16,Key:32", K::EK, addr::<K>).prepared(K::WORK, diversifier::<K>),
     Op::new(set, c"dec", CASES, 49, dec::<K>).prepared(K::WORK, payment::<K>)]
}

// ---- the padding code
unsafe extern "C" fn pad(_: &Op, out: *mut u8, work: *const u8) -> i32 {
    put(out, pad::inverse(&pad::lift(&Inner::from_bytes(bytes(work, 1568)), &*work.add(1568).cast())));
    0
}
unsafe extern "C" fn unpad(_: &Op, out: *mut u8, work: *const u8) -> i32 {
    let (word, bound) = pad::unc(bytes(work, pad::LEN));
    put(out, (bound, word.inner().to_bytes()));
    0
}

const BUILD: usize = cfg!(target_feature = "avx512vl") as usize + cfg!(target_feature = "gfni") as usize;
macro_rules! set {
    ($name:literal) => {
        match CStr::from_bytes_with_nul([concat!($name, "-avx2\0"), concat!($name, "-avx512\0"), concat!($name, "-icelake\0")][BUILD].as_bytes()) {
            Ok(s) => s,
            Err(_) => panic!(),
        }
    };
}
#[repr(C)]
struct All([Op; 2], [[Op; 2]; 3], [[Op; 3]; 3]);
static ALL: All = All(
    [Op::new(set!("padding"), c"pad", c"Ct:1568,Coins:184", pad::LEN, pad), Op::new(set!("padding"), c"unpad", c"X:1688", 1600, unpad)],
    [wrapper::<Mk>(set!("MK")), wrapper::<Mks>(set!("MKs")), wrapper::<Ks>(set!("KS"))],
    [l34::ops(set!("L34")), l35::ops(set!("L35")), node::ops(set!("node"))],
);
static LIB: Lib = Lib::new(c"rust", unsafe { bytes((&raw const ALL).cast(), size_of::<All>() / size_of::<Op>()) });

#[no_mangle]
pub extern "C" fn ct_open(_: *const u8) -> &'static Lib {
    (l34::warm(), l35::warm(), node::warm());
    &LIB
}

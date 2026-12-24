//! Whole operations through the public interface of the crate, as an adapter for tools/ct at the root of the repository.
//! With an argument it gives the operations of taint.rs instead.
use core::slice::{from_raw_parts, from_raw_parts_mut};
use fastfrodo::frodo::*;
use std::ffi::{CStr, CString, c_char};

mod configuration;
#[path = "../../../../tools/ct/ct.rs"]
mod ct;
mod taint;
use ct::{Lib, Op};

const DRAW: usize = 112;
static SETS: [(&CStr, &Algorithm, usize); 6] = [
    (c"640-AES", &FRODO_640_AES, 640),
    (c"976-AES", &FRODO_976_AES, 976),
    (c"1344-AES", &FRODO_1344_AES, 1344),
    (c"640-SHAKE", &FRODO_640_SHAKE, 640),
    (c"976-SHAKE", &FRODO_976_SHAKE, 976),
    (c"1344-SHAKE", &FRODO_1344_SHAKE, 1344),
];

/// What the crate's next draw returns.
static mut NEXT: *const u8 = core::ptr::null();
/// The key of encaps and repeat, the same in all calls of a process.
static mut KEY: Option<(DecapsulationKey, EncapsulationKey)> = None;

fn source(dest: &mut [u8]) -> Result<(), fastfrodo::error::OpaqueError> {
    dest.copy_from_slice(unsafe { from_raw_parts(NEXT, DRAW) });
    Ok(())
}

/// A draw that begins with these bytes. The crate refuses 16 aligned zeros, so these get a one.
fn draw(front: &[u8]) -> [u8; DRAW] {
    let mut d = [0x55; DRAW];
    d[..front.len()].copy_from_slice(front);
    d.chunks_mut(16).filter(|c| c.iter().all(|&b| b == 0)).for_each(|c| c[0] = 1);
    d
}

fn with_draw<T>(front: &[u8], f: impl FnOnce() -> T) -> T {
    let d = draw(front);
    unsafe { NEXT = d.as_ptr() };
    f()
}

fn key_of(alg: &'static Algorithm, seeds: &[u8]) -> DecapsulationKey {
    with_draw(seeds, || DecapsulationKey::generate(alg).unwrap())
}

#[allow(static_mut_refs)]
fn fixed_key(alg: &'static Algorithm) -> &'static (DecapsulationKey, EncapsulationKey) {
    unsafe {
        KEY.get_or_insert_with(|| {
            let key = key_of(alg, &[7; DRAW]);
            let public = key.encapsulation_key();
            (key, public)
        })
    }
}

struct Sizes {
    alg: &'static Algorithm,
    sec: usize,
    wide: usize,
    pk: usize,
    sk: usize,
    ct: usize,
}

fn sizes(op: &Op) -> Sizes {
    let (_, alg, n) = SETS[op.len];
    let (pk, sk, ct) = (alg.encapsulation_key_len(), alg.decapsulation_key_len(), alg.ciphertext_len());
    Sizes { alg, sec: alg.shared_secret_len(), wide: 16 * n, pk, sk, ct }
}

macro_rules! prepare {
    ($name:ident, |$z:ident, $w:ident, $s:ident, $i:ident| $len:expr, $body:block) => {
        unsafe extern "C" fn $name(op: &Op, work: *mut u8, secret: *mut u8, inputs: *const u8) {
            let $z = sizes(op);
            let ($w, $s) = unsafe { (from_raw_parts_mut(work, op.work_len), from_raw_parts_mut(secret, op.work_len)) };
            let $i = unsafe { from_raw_parts(inputs, $len) };
            $body
        }
    };
}
macro_rules! run {
    ($name:ident, |$z:ident, $o:ident, $w:ident| $body:block) => {
        unsafe extern "C" fn $name(op: &Op, out: *mut u8, work: *const u8) -> i32 {
            let $z = sizes(op);
            let ($o, $w) = unsafe { (from_raw_parts_mut(out, op.out_len), from_raw_parts(work, op.work_len)) };
            $body;
            0
        }
    };
}
fn mark() {
    unsafe { ct::ct_mark() }
}

// s, seedSE and z.
prepare!(seeds, |z, w, s, i| 3 * z.sec + 16, {
    w.copy_from_slice(&draw(i));
    s.fill(1)
});
run!(keygen, |z, o, w| {
    unsafe { NEXT = w.as_ptr() };
    let key = DecapsulationKey::generate(z.alg).unwrap();
    o.copy_from_slice(&key.expose_bytes()[z.sk - z.sec..])
});

// The seed form of the key of s, seedSE and z.
prepare!(seed_form, |z, w, s, i| 3 * z.sec + 16, {
    w.copy_from_slice(key_of(z.alg, i).expose_seed().unwrap());
    s.fill(1)
});
run!(expand, |z, o, w| {
    let key = DecapsulationKey::from_seed(z.alg, w).unwrap();
    o.copy_from_slice(&key.expose_bytes()[z.sk - z.sec..])
});

// s and S^T, in a key with the public part of the fixed key: loading does not check that they belong together.
prepare!(stored, |z, w, s, i| z.sec + z.wide, {
    w.copy_from_slice(fixed_key(z.alg).0.expose_bytes());
    w[..z.sec].copy_from_slice(&i[..z.sec]);
    w[z.sec + z.pk..][..z.wide].copy_from_slice(&i[z.sec..]);
    s.fill(1)
});
run!(load, |z, o, w| {
    let key = DecapsulationKey::from_bytes(z.alg, w).unwrap();
    o.copy_from_slice(&key.expose_bytes()[..z.sec])
});

// The message and the salt.
prepare!(coins, |z, w, s, i| 3 * z.sec, {
    fixed_key(z.alg);
    w.copy_from_slice(&draw(i));
    s.fill(1)
});
run!(encaps, |z, o, w| {
    unsafe { NEXT = w.as_ptr() };
    fixed_key(z.alg).1.encapsulate_with(|k| o.copy_from_slice(k)).unwrap();
});

const CASES: &str = "valid|first-bit|last-bit|salt-bit|zero|ones|other-key|s-zero|s-high|s-low";
// The case, the message, the salt, and the seeds of the key.
prepare!(ciphertext, |z, w, s, i| 1 + 6 * z.sec + 16, {
    let (case, coins, seeds) = (i[0], &i[1..1 + 3 * z.sec], &i[1 + 3 * z.sec..]);
    let key = key_of(z.alg, seeds);
    let (c, ()) = with_draw(coins, || key.encapsulation_key().encapsulate_with(|_| ()).unwrap());
    let (sk, ct) = w.split_at_mut(z.sk);
    sk.copy_from_slice(key.expose_bytes());
    ct.copy_from_slice(c.as_ref());
    let d: i16 = [12, 10, 6][z.sec / 8 - 2];
    let mut entries = |v: i16| sk[z.sec + z.pk..][..z.wide].chunks_mut(2).for_each(|e| e.copy_from_slice(&v.to_le_bytes()));
    match case {
        1 => ct[0] ^= 0x80,
        2 => ct[z.ct - 2 * z.sec - 1] ^= 1,
        3 => ct[z.ct - 1] ^= 1,
        4 => ct.fill(0),
        5 => ct.fill(0xff),
        6 => {
            let mut other = seeds.to_vec();
            other[z.sec] ^= 1;
            let public = key_of(z.alg, &other).encapsulation_key();
            ct.copy_from_slice(with_draw(coins, || public.encapsulate_with(|_| ()).unwrap()).0.as_ref())
        }
        7 => entries(0),
        8 => entries(d),
        9 => entries(-d),
        _ => {}
    }
    s.fill(1)
});
run!(decaps, |z, o, w| {
    let key = DecapsulationKey::from_bytes(z.alg, &w[..z.sk]).unwrap();
    mark();
    key.decapsulate_with(&w[z.sk..], |k| o.copy_from_slice(k)).unwrap()
});

// Two ciphertexts with c1 = 0, so that c2 alone gives the message: zeros, and then the input as c2 and salt.
prepare!(after_zero, |z, w, s, i| z.ct - (z.pk - 16), {
    fixed_key(z.alg);
    w[2 * z.ct - i.len()..].copy_from_slice(i);
    s[z.ct..].fill(1)
});
run!(repeat, |z, o, w| {
    let key = &fixed_key(z.alg).0;
    key.decapsulate_with(&w[..z.ct], |k| o.copy_from_slice(k)).unwrap();
    mark();
    key.decapsulate_with(&w[z.ct..], |k| o.copy_from_slice(k)).unwrap()
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ct_open(arg: *const c_char) -> Option<&'static Lib> {
    let arg = unsafe { CStr::from_ptr(arg) }.to_str().ok()?;
    if !arg.is_empty() {
        return taint::open(arg);
    }
    fastfrodo::rng::install_entropy_source(source).ok()?;
    let mut ops = Vec::new();
    for (k, &(set, alg, n)) in SETS.iter().enumerate() {
        let (sec, sk, ct) = (alg.shared_secret_len(), alg.decapsulation_key_len(), alg.ciphertext_len());
        let tail = ct + 16 - alg.encapsulation_key_len();
        let mut add = |name, inputs: String, run, work, prepare| {
            let inputs: &'static CStr = Box::leak(CString::new(inputs).unwrap().into_boxed_c_str());
            ops.push(Op::new(set, name, inputs, sec, run).prepared(work, prepare).len(k))
        };
        let seed = format!("Seeds:{},z=16", 3 * sec);
        add(c"load", format!("S:{sec},St:{}", 16 * n), load, sk, stored);
        add(c"keygen", seed.clone(), keygen, DRAW, seeds);
        add(c"encaps", format!("Mu:{sec},salt:{}", 2 * sec), encaps, DRAW, coins);
        add(c"decaps", format!("Case:{CASES},Mu:{sec},salt:{},seeds:{},z=16", 2 * sec, 3 * sec), decaps, sk + ct, ciphertext);
        add(c"expand", seed, expand, alg.seed_form_len(), seed_form);
        add(c"repeat", format!("Tail:{tail}"), repeat, 2 * ct, after_zero);
    }
    Some(Box::leak(Box::new(Lib::new(c"whole", ops.leak()))))
}

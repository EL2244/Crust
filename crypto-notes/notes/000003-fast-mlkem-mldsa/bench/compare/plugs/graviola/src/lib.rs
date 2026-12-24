// C ABI (pq.h) over graviola: ML-KEM-768.
#![allow(clippy::missing_safety_doc)]
use core::ptr::null_mut;
use graviola::key_agreement::mlkem768 as k;
unsafe fn out(p: *mut u8, b: &[u8]) {
    unsafe { core::ptr::copy_nonoverlapping(b.as_ptr(), p, b.len()) }
}
fn bx<T, E>(t: Result<T, E>) -> *mut T {
    t.map(|t| Box::into_raw(Box::new(t))).unwrap_or(null_mut())
}
macro_rules! c { ($(fn $n:ident($($a:ident:$t:ty),*) $(-> $r:ty)? $b:block)*) => { $(#[unsafe(no_mangle)] pub unsafe extern "C" fn $n($($a:$t),*) $(-> $r)? { #[allow(unused_unsafe)] unsafe { $b } })* } }
type O = *mut u8;
unsafe fn enc(k: k::EncapKey, m: *const [u8; 32], ct: O, ss: O) -> i32 {
    unsafe {
        let (s, c) = k.encaps_internal(k::Message(*m));
        out(ct, c.as_ref());
        out(ss, s.as_ref());
        1
    }
}
c! {
fn plug_ok() -> i32 { #[cfg(target_feature = "fma")] if !(is_x86_feature_detected!("fma") && is_x86_feature_detected!("movbe") && is_x86_feature_detected!("lzcnt") && is_x86_feature_detected!("f16c")) { return 0 }
  graviola::util::is_cpu_supported() as i32 }
fn kem_keygen768(s: *const [u8; 64], ek: O, _dk: O) -> i32 { out(ek, &k::DecapKey::keygen_internal(&*s).encapsulation_key().as_bytes()); 1 }
fn kem_ek768(e: *const [u8; 1184], n: usize) -> *mut k::EncapKey { if n != 1184 { return null_mut() } bx(k::EncapKey::from_bytes(&*e)) }
fn kem_ekfree768(e: *mut k::EncapKey) { drop(Box::from_raw(e)) }
fn kem_enc768(e: *const k::EncapKey, m: *const [u8; 32], ct: O, ss: O) -> i32 { enc((*e).clone(), m, ct, ss) }
fn kem_enc1768(e: *const [u8; 1184], n: usize, m: *const [u8; 32], ct: O, ss: O) -> i32 { if n != 1184 { return 0 } match k::EncapKey::from_bytes(&*e) { Ok(e) => enc(e, m, ct, ss), Err(_) => 0 } }
fn kem_dkseed768(s: *const [u8; 64]) -> *mut k::DecapKey { Box::into_raw(Box::new(k::DecapKey::keygen_internal(&*s))) }
fn kem_dkfree768(d: *mut k::DecapKey) { drop(Box::from_raw(d)) }
fn kem_dec768(d: *const k::DecapKey, c: *const [u8; 1088], n: usize, ss: O) -> i32 { if n != 1088 { return 0 } out(ss, (*d).decaps_internal(&k::Ciphertext::from(*c)).as_ref()); 1 }
fn kem_kgdec768(s: *const [u8; 64], ek: O, c: *const [u8; 1088], n: usize, ss: O) -> i32 { if n != 1088 { return 0 }
  let d = k::DecapKey::keygen_internal(&*s); out(ek, &d.encapsulation_key().as_bytes()); out(ss, d.decaps_internal(&k::Ciphertext::from(*c)).as_ref()); 1 }
}

// pq.h over the public API of aws-lc-rs.
use aws_lc_rs::{
    encoding::AsRawBytes, kem, signature as sg,
    signature::KeyPair,
};
use core::slice::{from_raw_parts as sl, from_raw_parts_mut as slm};
unsafe fn out(p: *mut u8, b: &[u8]) {
    unsafe { core::ptr::copy_nonoverlapping(b.as_ptr(), p, b.len()) }
}
fn bx<T, E>(r: Result<T, E>) -> *mut T {
    r.map_or(core::ptr::null_mut(), |k| Box::into_raw(Box::new(k)))
}
macro_rules! f { ($p:literal $c:literal fn $n:ident($($a:ident: $t:ty),*) $(-> $r:ty)? $b:block) => { #[unsafe(export_name = concat!($p, $c))] pub unsafe extern "C" fn $n($($a: $t),*) $(-> $r)? { unsafe { $b } } } }
macro_rules! flag { ($($n:ident)*) => { $(#[unsafe(no_mangle)] pub extern "C" fn $n() {})* } }
flag!(sign_expands_each_call dsa_sign_random dsa_no_ctx kem_keygen_random kem_enc_random);
type B = *const u8;
type O = *mut u8;
macro_rules! dsa { ($m:ident, $c:literal, $sl:expr, $sa:ident, $va:ident) => { mod $m { #![allow(unused_unsafe)] use super::*; type K = sg::PqdsaKeyPair;
 f!("fromseed" $c fn fromseed(s: B) -> *mut K { bx(K::from_seed(&sg::$sa, sl(s, 32))) });
 f!("import" $c fn import(k: B, n: usize) -> *mut K { bx(K::from_raw_private_key(&sg::$sa, sl(k, n))) });
 f!("free" $c fn free(k: *mut K) { drop(Box::from_raw(k)) });
 f!("pkof" $c fn pkof(k: *const K, o: O) { out(o, (*k).public_key().as_ref()) });
 f!("keygen" $c fn keygen(s: B, pk: O, sk: O) -> i32 { let k = K::from_seed(&sg::$sa, sl(s, 32)).unwrap(); out(pk, k.public_key().as_ref()); out(sk, k.private_key().as_raw_bytes().unwrap().as_ref()); 1 });
 f!("sign" $c fn sign(k: *const K, m: B, ml: usize, _c: B, cl: usize, _r: B, o: O) -> i32 { (cl == 0 && (*k).sign(sl(m, ml), slm(o, $sl)).is_ok()) as i32 });
 f!("verify" $c fn verify(pk: B, pl: usize, m: B, ml: usize, _c: B, cl: usize, s: B, l: usize) -> i32 { (cl == 0 && sg::UnparsedPublicKey::new(&sg::$va, sl(pk, pl)).verify(sl(m, ml), sl(s, l)).is_ok()) as i32 });
 f!("prep" $c fn prep(pk: B, pl: usize) -> *mut sg::ParsedPublicKey { bx(sg::ParsedPublicKey::new(&sg::$va, sl(pk, pl))) });
 f!("prepfree" $c fn pfree(k: *mut sg::ParsedPublicKey) { drop(Box::from_raw(k)) });
 f!("prepverify" $c fn pverify(k: *const sg::ParsedPublicKey, m: B, ml: usize, _c: B, cl: usize, s: B, l: usize) -> i32 { (cl == 0 && (*k).verify_sig(sl(m, ml), sl(s, l)).is_ok()) as i32 });
}}}
dsa!(d44, "44", 2420, ML_DSA_44_SIGNING, ML_DSA_44);
dsa!(d65, "65", 3309, ML_DSA_65_SIGNING, ML_DSA_65);
dsa!(d87, "87", 4627, ML_DSA_87_SIGNING, ML_DSA_87);
macro_rules! kem { ($m:ident, $c:literal, $a:ident) => { mod $m { #![allow(unused_unsafe)] use super::*; type D = kem::DecapsulationKey; type E = kem::EncapsulationKey;
 unsafe fn make(ek: O) -> D { let k = D::generate(&kem::$a).unwrap(); unsafe { out(ek, k.encapsulation_key().unwrap().key_bytes().unwrap().as_ref()) }; k }
 f!("kem_keygen" $c fn keygen(_s: B, ek: O, dk: O) -> i32 { let k = make(ek); out(dk, k.key_bytes().unwrap().as_ref()); 1 });
 f!("kem_ek" $c fn iek(p: B, n: usize) -> *mut E { bx(E::new(&kem::$a, sl(p, n))) });
 f!("kem_ekfree" $c fn ekfree(k: *mut E) { drop(Box::from_raw(k)) });
 f!("kem_enc" $c fn enc(k: *const E, _m: B, ct: O, ss: O) -> i32 { match (*k).encapsulate() { Ok((c, s)) => { out(ct, c.as_ref()); out(ss, s.as_ref()); 1 } Err(_) => 0 } });
 f!("kem_dk" $c fn idk(p: B, n: usize) -> *mut D { bx(D::new(&kem::$a, sl(p, n))) });
 f!("kem_dkfree" $c fn dkfree(k: *mut D) { drop(Box::from_raw(k)) });
 f!("kem_dec" $c fn dec(k: *const D, c: B, n: usize, ss: O) -> i32 { match (*k).decapsulate(sl(c, n).into()) { Ok(s) => { out(ss, s.as_ref()); 1 } Err(_) => 0 } });
 f!("kem_kgdec" $c fn kgdec(_s: B, ek: O, c: B, n: usize, ss: O) -> i32 { dec(&make(ek), c, n, ss) });
}}}
kem!(k512, "512", ML_KEM_512);
kem!(k768, "768", ML_KEM_768);
kem!(k1024, "1024", ML_KEM_1024);

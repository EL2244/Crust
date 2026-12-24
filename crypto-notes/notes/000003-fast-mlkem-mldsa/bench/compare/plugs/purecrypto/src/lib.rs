// C ABI (pq.h) over purecrypto.
#![allow(clippy::missing_safety_doc)]
use core::{ptr::null_mut, slice::from_raw_parts as sl};
unsafe fn out(p: *mut u8, b: &[u8]) {
    unsafe { core::ptr::copy_nonoverlapping(b.as_ptr(), p, b.len()) }
}
fn bx<T, E>(t: Result<T, E>) -> *mut T {
    t.map(|t| Box::into_raw(Box::new(t))).unwrap_or(null_mut())
}
macro_rules! c { ($(fn $n:ident($($a:ident:$t:ty),*) $(-> $r:ty)? $b:block)*) => { $(#[unsafe(no_mangle)] pub unsafe extern "C" fn $n($($a:$t),*) $(-> $r)? { #[allow(unused_unsafe)] unsafe { $b } })* } }
type B = *const u8;
type O = *mut u8;
use purecrypto::rng::RngCore;
struct Given(B); // hands the caller's rnd to sign()
impl RngCore for Given {
    fn fill_bytes(&mut self, d: &mut [u8]) {
        unsafe { d.copy_from_slice(sl(self.0, d.len())) }
    }
}
#[unsafe(no_mangle)]
pub static sign_expands_each_call: i32 = 1;
mod d44 {
    use super::*;
    use purecrypto::mldsa::{MlDsa44PrivateKey as SK, MlDsa44PublicKey as PK};
    unsafe fn sg(k: &SK, m: B, ml: usize, c: B, cl: usize, r: B, o: O) -> i32 {
        unsafe {
            match k.sign(&mut Given(r), sl(m, ml), sl(c, cl)) {
                Ok(s) => {
                    out(o, &s);
                    1
                }
                Err(_) => 0,
            }
        }
    }
    c! {
    fn keygen44(s: *const [u8; 32], pk: O, sk: O) -> i32 { let (k, p) = SK::from_seed(&*s); out(pk, p.to_bytes()); out(sk, k.to_bytes()); 1 }
    fn fromseed44(s: *const [u8; 32]) -> *mut SK { let (k, p) = SK::from_seed(&*s); std::hint::black_box(&p); Box::into_raw(Box::new(k)) }
    fn import44(k: B, l: usize) -> *mut SK { bx(SK::from_bytes(sl(k, l))) }
    fn free44(k: *mut SK) { drop(Box::from_raw(k)) }
    fn pkof44(k: *const SK, o: O) { out(o, (*k).public_key().to_bytes()) }
    fn sign44(k: *const SK, m: B, ml: usize, c: B, cl: usize, r: B, o: O) -> i32 { sg(&*k, m, ml, c, cl, r, o) }
    fn sign144(k: B, l: usize, m: B, ml: usize, c: B, cl: usize, r: B, o: O) -> i32 { match SK::from_bytes(sl(k, l)) { Ok(k) => sg(&k, m, ml, c, cl, r, o), Err(_) => 0 } }
    fn verify44(p: B, pl: usize, m: B, ml: usize, c: B, cl: usize, s: B, l: usize) -> i32 { match PK::from_bytes(sl(p, pl)) { Ok(k) => k.verify(sl(s, l), sl(m, ml), sl(c, cl)) as i32, Err(_) => 0 } }
    fn prep44(p: B, pl: usize) -> *mut PK { bx(PK::from_bytes(sl(p, pl))) }
    fn prepfree44(k: *mut PK) { drop(Box::from_raw(k)) }
    fn prepverify44(k: *const PK, m: B, ml: usize, c: B, cl: usize, s: B, l: usize) -> i32 { (*k).verify(sl(s, l), sl(m, ml), sl(c, cl)) as i32 }
    }
}
mod d65 {
    use super::*;
    use purecrypto::mldsa::{MlDsa65PrivateKey as SK, MlDsa65PublicKey as PK};
    unsafe fn sg(k: &SK, m: B, ml: usize, c: B, cl: usize, r: B, o: O) -> i32 {
        unsafe {
            match k.sign(&mut Given(r), sl(m, ml), sl(c, cl)) {
                Ok(s) => {
                    out(o, &s);
                    1
                }
                Err(_) => 0,
            }
        }
    }
    c! {
    fn keygen65(s: *const [u8; 32], pk: O, sk: O) -> i32 { let (k, p) = SK::from_seed(&*s); out(pk, p.to_bytes()); out(sk, k.to_bytes()); 1 }
    fn fromseed65(s: *const [u8; 32]) -> *mut SK { let (k, p) = SK::from_seed(&*s); std::hint::black_box(&p); Box::into_raw(Box::new(k)) }
    fn import65(k: B, l: usize) -> *mut SK { bx(SK::from_bytes(sl(k, l))) }
    fn free65(k: *mut SK) { drop(Box::from_raw(k)) }
    fn pkof65(k: *const SK, o: O) { out(o, (*k).public_key().to_bytes()) }
    fn sign65(k: *const SK, m: B, ml: usize, c: B, cl: usize, r: B, o: O) -> i32 { sg(&*k, m, ml, c, cl, r, o) }
    fn sign165(k: B, l: usize, m: B, ml: usize, c: B, cl: usize, r: B, o: O) -> i32 { match SK::from_bytes(sl(k, l)) { Ok(k) => sg(&k, m, ml, c, cl, r, o), Err(_) => 0 } }
    fn verify65(p: B, pl: usize, m: B, ml: usize, c: B, cl: usize, s: B, l: usize) -> i32 { match PK::from_bytes(sl(p, pl)) { Ok(k) => k.verify(sl(s, l), sl(m, ml), sl(c, cl)) as i32, Err(_) => 0 } }
    fn prep65(p: B, pl: usize) -> *mut PK { bx(PK::from_bytes(sl(p, pl))) }
    fn prepfree65(k: *mut PK) { drop(Box::from_raw(k)) }
    fn prepverify65(k: *const PK, m: B, ml: usize, c: B, cl: usize, s: B, l: usize) -> i32 { (*k).verify(sl(s, l), sl(m, ml), sl(c, cl)) as i32 }
    }
}
mod d87 {
    use super::*;
    use purecrypto::mldsa::{MlDsa87PrivateKey as SK, MlDsa87PublicKey as PK};
    unsafe fn sg(k: &SK, m: B, ml: usize, c: B, cl: usize, r: B, o: O) -> i32 {
        unsafe {
            match k.sign(&mut Given(r), sl(m, ml), sl(c, cl)) {
                Ok(s) => {
                    out(o, &s);
                    1
                }
                Err(_) => 0,
            }
        }
    }
    c! {
    fn keygen87(s: *const [u8; 32], pk: O, sk: O) -> i32 { let (k, p) = SK::from_seed(&*s); out(pk, p.to_bytes()); out(sk, k.to_bytes()); 1 }
    fn fromseed87(s: *const [u8; 32]) -> *mut SK { let (k, p) = SK::from_seed(&*s); std::hint::black_box(&p); Box::into_raw(Box::new(k)) }
    fn import87(k: B, l: usize) -> *mut SK { bx(SK::from_bytes(sl(k, l))) }
    fn free87(k: *mut SK) { drop(Box::from_raw(k)) }
    fn pkof87(k: *const SK, o: O) { out(o, (*k).public_key().to_bytes()) }
    fn sign87(k: *const SK, m: B, ml: usize, c: B, cl: usize, r: B, o: O) -> i32 { sg(&*k, m, ml, c, cl, r, o) }
    fn sign187(k: B, l: usize, m: B, ml: usize, c: B, cl: usize, r: B, o: O) -> i32 { match SK::from_bytes(sl(k, l)) { Ok(k) => sg(&k, m, ml, c, cl, r, o), Err(_) => 0 } }
    fn verify87(p: B, pl: usize, m: B, ml: usize, c: B, cl: usize, s: B, l: usize) -> i32 { match PK::from_bytes(sl(p, pl)) { Ok(k) => k.verify(sl(s, l), sl(m, ml), sl(c, cl)) as i32, Err(_) => 0 } }
    fn prep87(p: B, pl: usize) -> *mut PK { bx(PK::from_bytes(sl(p, pl))) }
    fn prepfree87(k: *mut PK) { drop(Box::from_raw(k)) }
    fn prepverify87(k: *const PK, m: B, ml: usize, c: B, cl: usize, s: B, l: usize) -> i32 { (*k).verify(sl(s, l), sl(m, ml), sl(c, cl)) as i32 }
    }
}
mod k512 {
    use super::*;
    use purecrypto::mlkem::{
        MlKem512Ciphertext as CT, MlKem512DecapsKey as DK, MlKem512EncapsKey as EK,
    };
    c! {
    fn kem_keygen512(s: *const [[u8; 32]; 2], ek: O, dk: O) -> i32 { let (d, e) = DK::from_seeds(&(*s)[0], &(*s)[1]); out(ek, &e.to_bytes()); out(dk, &d.to_bytes()); 1 }
    fn kem_ek512(e: *const [u8; 800], n: usize) -> *mut EK { if n != 800 { return null_mut() } bx(EK::from_bytes_validated(*e)) }
    fn kem_ekfree512(e: *mut EK) { drop(Box::from_raw(e)) }
    fn kem_enc512(e: *const EK, m: *const [u8; 32], ct: O, ss: O) -> i32 { let (c, s) = (*e).encapsulate_deterministic(&*m); out(ct, &c.to_bytes()); out(ss, &s); 1 }
    fn kem_enc1512(e: *const [u8; 800], n: usize, m: *const [u8; 32], ct: O, ss: O) -> i32 { if n != 800 { return 0 } kem_enc512(&EK::from_bytes(*e), m, ct, ss) }
    fn kem_dk512(d: *const [u8; 1632], n: usize) -> *mut DK { if n != 1632 { return null_mut() } bx(DK::from_bytes_validated(*d)) }
    fn kem_dkfree512(d: *mut DK) { drop(Box::from_raw(d)) }
    fn kem_dec512(d: *const DK, c: *const [u8; 768], n: usize, ss: O) -> i32 { if n != 768 { return 0 } out(ss, &(*d).decapsulate(&CT::from_bytes(*c))); 1 }
    fn kem_dec1512(d: *const [u8; 1632], l: usize, c: *const [u8; 768], n: usize, ss: O) -> i32 { if l != 1632 { return 0 } kem_dec512(&DK::from_bytes(*d), c, n, ss) }
    fn kem_kgdec512(s: *const [[u8; 32]; 2], ek: O, c: *const [u8; 768], n: usize, ss: O) -> i32 { let (d, e) = DK::from_seeds(&(*s)[0], &(*s)[1]); out(ek, &e.to_bytes()); kem_dec512(&d, c, n, ss) }
    }
}
mod k768 {
    use super::*;
    use purecrypto::mlkem::{
        MlKem768Ciphertext as CT, MlKem768DecapsKey as DK, MlKem768EncapsKey as EK,
    };
    c! {
    fn kem_keygen768(s: *const [[u8; 32]; 2], ek: O, dk: O) -> i32 { let (d, e) = DK::from_seeds(&(*s)[0], &(*s)[1]); out(ek, &e.to_bytes()); out(dk, &d.to_bytes()); 1 }
    fn kem_ek768(e: *const [u8; 1184], n: usize) -> *mut EK { if n != 1184 { return null_mut() } bx(EK::from_bytes_validated(*e)) }
    fn kem_ekfree768(e: *mut EK) { drop(Box::from_raw(e)) }
    fn kem_enc768(e: *const EK, m: *const [u8; 32], ct: O, ss: O) -> i32 { let (c, s) = (*e).encapsulate_deterministic(&*m); out(ct, &c.to_bytes()); out(ss, &s); 1 }
    fn kem_enc1768(e: *const [u8; 1184], n: usize, m: *const [u8; 32], ct: O, ss: O) -> i32 { if n != 1184 { return 0 } kem_enc768(&EK::from_bytes(*e), m, ct, ss) }
    fn kem_dk768(d: *const [u8; 2400], n: usize) -> *mut DK { if n != 2400 { return null_mut() } bx(DK::from_bytes_validated(*d)) }
    fn kem_dkfree768(d: *mut DK) { drop(Box::from_raw(d)) }
    fn kem_dec768(d: *const DK, c: *const [u8; 1088], n: usize, ss: O) -> i32 { if n != 1088 { return 0 } out(ss, &(*d).decapsulate(&CT::from_bytes(*c))); 1 }
    fn kem_dec1768(d: *const [u8; 2400], l: usize, c: *const [u8; 1088], n: usize, ss: O) -> i32 { if l != 2400 { return 0 } kem_dec768(&DK::from_bytes(*d), c, n, ss) }
    fn kem_kgdec768(s: *const [[u8; 32]; 2], ek: O, c: *const [u8; 1088], n: usize, ss: O) -> i32 { let (d, e) = DK::from_seeds(&(*s)[0], &(*s)[1]); out(ek, &e.to_bytes()); kem_dec768(&d, c, n, ss) }
    }
}
mod k1024 {
    use super::*;
    use purecrypto::mlkem::{
        MlKem1024Ciphertext as CT, MlKem1024DecapsKey as DK, MlKem1024EncapsKey as EK,
    };
    c! {
    fn kem_keygen1024(s: *const [[u8; 32]; 2], ek: O, dk: O) -> i32 { let (d, e) = DK::from_seeds(&(*s)[0], &(*s)[1]); out(ek, &e.to_bytes()); out(dk, &d.to_bytes()); 1 }
    fn kem_ek1024(e: *const [u8; 1568], n: usize) -> *mut EK { if n != 1568 { return null_mut() } bx(EK::from_bytes_validated(*e)) }
    fn kem_ekfree1024(e: *mut EK) { drop(Box::from_raw(e)) }
    fn kem_enc1024(e: *const EK, m: *const [u8; 32], ct: O, ss: O) -> i32 { let (c, s) = (*e).encapsulate_deterministic(&*m); out(ct, &c.to_bytes()); out(ss, &s); 1 }
    fn kem_enc11024(e: *const [u8; 1568], n: usize, m: *const [u8; 32], ct: O, ss: O) -> i32 { if n != 1568 { return 0 } kem_enc1024(&EK::from_bytes(*e), m, ct, ss) }
    fn kem_dk1024(d: *const [u8; 3168], n: usize) -> *mut DK { if n != 3168 { return null_mut() } bx(DK::from_bytes_validated(*d)) }
    fn kem_dkfree1024(d: *mut DK) { drop(Box::from_raw(d)) }
    fn kem_dec1024(d: *const DK, c: *const [u8; 1568], n: usize, ss: O) -> i32 { if n != 1568 { return 0 } out(ss, &(*d).decapsulate(&CT::from_bytes(*c))); 1 }
    fn kem_dec11024(d: *const [u8; 3168], l: usize, c: *const [u8; 1568], n: usize, ss: O) -> i32 { if l != 3168 { return 0 } kem_dec1024(&DK::from_bytes(*d), c, n, ss) }
    fn kem_kgdec1024(s: *const [[u8; 32]; 2], ek: O, c: *const [u8; 1568], n: usize, ss: O) -> i32 { let (d, e) = DK::from_seeds(&(*s)[0], &(*s)[1]); out(ek, &e.to_bytes()); kem_dec1024(&d, c, n, ss) }
    }
}

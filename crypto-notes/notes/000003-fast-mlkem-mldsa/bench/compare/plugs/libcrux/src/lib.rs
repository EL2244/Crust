// C ABI (pq.h) over libcrux: ML-KEM and ML-DSA by the AVX2 or Neon modules, unpacked ML-KEM keys as precomputed keys.
#![allow(unsafe_op_in_unsafe_fn, clippy::missing_safety_doc)]
use core::{ptr::null_mut, slice::from_raw_parts as sl};
unsafe fn out(p: *mut u8, b: &[u8]) { core::ptr::copy_nonoverlapping(b.as_ptr(), p, b.len()) }
fn bx<T>(t: T) -> *mut T { Box::into_raw(Box::new(t)) }
#[cfg(target_arch = "x86_64")]
#[unsafe(no_mangle)] pub extern "C" fn plug_ok() -> i32 { std::is_x86_feature_detected!("avx2") as i32 }
#[unsafe(no_mangle)] pub static sign_expands_each_call: i32 = 1;
macro_rules! kem { ($m:ident,$md:ident,$EK:ident,$DK:ident,$CT:ident,$UE:ident,$UD:ident,$ek:expr,$dk:expr,$ct:expr,$keygen:ident,$iek:ident,$ekfree:ident,$enc:ident,$idk:ident,$dkfree:ident,$dec:ident,$prep:ident,$pfree:ident,$penc:ident,$enc1:ident,$dec1:ident,$kgdec:ident) => { mod $m { use super::*;
 use libcrux_ml_kem::$md::{$EK,$DK,$CT};
 #[cfg(target_arch = "x86_64")] use libcrux_ml_kem::$md::avx2 as f;
 #[cfg(target_arch = "aarch64")] use libcrux_ml_kem::$md::neon as f;
 use f::unpacked as u; use u::{$UE,$UD};
 #[unsafe(no_mangle)] pub unsafe extern "C" fn $keygen(s:*const [u8;64],ek:*mut u8,dk:*mut u8)->i32{ let k=f::generate_key_pair(*s); out(ek,k.pk()); out(dk,k.sk()); 1 }
 #[unsafe(no_mangle)] pub unsafe extern "C" fn $iek(p:*const u8,n:usize)->*mut $EK{ if n!=$ek {return null_mut()} let k=$EK::from(&*(p as *const [u8;$ek])); if f::validate_public_key(&k) {bx(k)} else {null_mut()} }
 #[unsafe(no_mangle)] pub unsafe extern "C" fn $ekfree(k:*mut $EK){ drop(Box::from_raw(k)) }
 #[unsafe(no_mangle)] pub unsafe extern "C" fn $enc(k:*const $EK,m:*const [u8;32],ct:*mut u8,ss:*mut u8)->i32{ let (c,s)=f::encapsulate(&*k,*m); out(ct,c.as_slice()); out(ss,&s); 1 }
 #[unsafe(no_mangle)] pub unsafe extern "C" fn $idk(p:*const u8,n:usize)->*mut $UD{ if n!=$dk {return null_mut()} let k=$DK::from(&*(p as *const [u8;$dk])); if !f::validate_private_key_only(&k) {return null_mut()} let mut h=Box::new(u::init_key_pair()); u::key_pair_from_private_mut(&k,&mut h); Box::into_raw(h) }
 #[unsafe(no_mangle)] pub unsafe extern "C" fn $dkfree(k:*mut $UD){ drop(Box::from_raw(k)) }
 #[unsafe(no_mangle)] pub unsafe extern "C" fn $dec(k:*const $UD,c:*const u8,n:usize,ss:*mut u8)->i32{ if n!=$ct {return 0} out(ss,&u::decapsulate(&*k,&$CT::from(&*(c as *const [u8;$ct])))); 1 }
 #[unsafe(no_mangle)] pub unsafe extern "C" fn $prep(p:*const u8,n:usize)->*mut $UE{ if n!=$ek {return null_mut()} let k=$EK::from(&*(p as *const [u8;$ek])); if !f::validate_public_key(&k) {return null_mut()} let mut h=Box::new(u::init_public_key()); u::unpacked_public_key(&k,&mut h); Box::into_raw(h) }
 #[unsafe(no_mangle)] pub unsafe extern "C" fn $pfree(k:*mut $UE){ drop(Box::from_raw(k)) }
 #[unsafe(no_mangle)] pub unsafe extern "C" fn $penc(k:*const $UE,m:*const [u8;32],ct:*mut u8,ss:*mut u8)->i32{ let (c,s)=u::encapsulate(&*k,*m); out(ct,c.as_slice()); out(ss,&s); 1 }
 #[unsafe(no_mangle)] pub unsafe extern "C" fn $enc1(p:*const u8,n:usize,m:*const [u8;32],ct:*mut u8,ss:*mut u8)->i32{ if n!=$ek {return 0} let (c,s)=f::encapsulate(&$EK::from(&*(p as *const [u8;$ek])),*m); out(ct,c.as_slice()); out(ss,&s); 1 }
 #[unsafe(no_mangle)] pub unsafe extern "C" fn $dec1(p:*const u8,n:usize,c:*const u8,cl:usize,ss:*mut u8)->i32{ if n!=$dk||cl!=$ct {return 0} out(ss,&f::decapsulate(&$DK::from(&*(p as *const [u8;$dk])),&$CT::from(&*(c as *const [u8;$ct])))); 1 }
 #[unsafe(no_mangle)] pub unsafe extern "C" fn $kgdec(s:*const [u8;64],ek:*mut u8,c:*const u8,cl:usize,ss:*mut u8)->i32{ if cl!=$ct {return 0} let k=u::generate_key_pair(*s); out(ek,u::key_pair_serialized_public_key(&k).as_slice()); out(ss,&u::decapsulate(&k,&$CT::from(&*(c as *const [u8;$ct])))); 1 }
}}}
kem!(k512,mlkem512,MlKem512PublicKey,MlKem512PrivateKey,MlKem512Ciphertext,MlKem512PublicKeyUnpacked,MlKem512KeyPairUnpacked,800,1632,768,kem_keygen512,kem_ek512,kem_ekfree512,kem_enc512,kem_dk512,kem_dkfree512,kem_dec512,kem_prep512,kem_pfree512,kem_penc512,kem_enc1512,kem_dec1512,kem_kgdec512);
kem!(k768,mlkem768,MlKem768PublicKey,MlKem768PrivateKey,MlKem768Ciphertext,MlKem768PublicKeyUnpacked,MlKem768KeyPairUnpacked,1184,2400,1088,kem_keygen768,kem_ek768,kem_ekfree768,kem_enc768,kem_dk768,kem_dkfree768,kem_dec768,kem_prep768,kem_pfree768,kem_penc768,kem_enc1768,kem_dec1768,kem_kgdec768);
kem!(k1024,mlkem1024,MlKem1024PublicKey,MlKem1024PrivateKey,MlKem1024Ciphertext,MlKem1024PublicKeyUnpacked,MlKem1024KeyPairUnpacked,1568,3168,1568,kem_keygen1024,kem_ek1024,kem_ekfree1024,kem_enc1024,kem_dk1024,kem_dkfree1024,kem_dec1024,kem_prep1024,kem_pfree1024,kem_penc1024,kem_enc11024,kem_dec11024,kem_kgdec1024);
macro_rules! dsa { ($m:ident,$md:ident,$VK:ident,$SG:ident,$pk:expr,$sk:expr,$sg:expr,$keygen:ident,$fromseed:ident,$import:ident,$free:ident,$pkof:ident,$sign:ident,$sign1:ident,$verify:ident) => { mod $m { use super::*;
 use libcrux_ml_dsa::$md::{$VK,$SG};
 #[cfg(target_arch = "x86_64")] use libcrux_ml_dsa::$md::avx2 as f;
 #[cfg(target_arch = "aarch64")] use libcrux_ml_dsa::$md::neon as f;
 type SK=libcrux_ml_dsa::MLDSASigningKey<$sk>; pub struct K{sk:SK,pk:$VK}
 #[unsafe(no_mangle)] pub unsafe extern "C" fn $keygen(s:*const [u8;32],pk:*mut u8,sk:*mut u8)->i32{ let k=f::generate_key_pair(*s); out(pk,k.verification_key.as_slice()); out(sk,k.signing_key.as_slice()); 1 }
 #[unsafe(no_mangle)] pub unsafe extern "C" fn $fromseed(s:*const [u8;32])->*mut K{ let k=f::generate_key_pair(*s); bx(K{sk:k.signing_key,pk:k.verification_key}) }
 #[unsafe(no_mangle)] pub unsafe extern "C" fn $import(p:*const u8,n:usize)->*mut K{ if n!=$sk {return null_mut()} bx(K{sk:SK::new(*(p as *const [u8;$sk])),pk:$VK::zero()}) }
 #[unsafe(no_mangle)] pub unsafe extern "C" fn $free(k:*mut K){ drop(Box::from_raw(k)) }
 #[unsafe(no_mangle)] pub unsafe extern "C" fn $pkof(k:*const K,p:*mut u8){ out(p,(*k).pk.as_slice()) }
 #[unsafe(no_mangle)] pub unsafe extern "C" fn $sign(k:*const K,m:*const u8,ml:usize,c:*const u8,cl:usize,r:*const [u8;32],o:*mut u8)->i32{ match f::sign(&(*k).sk,sl(m,ml),sl(c,cl),*r) {Ok(s)=>{out(o,s.as_slice());1},Err(_)=>0} }
 #[unsafe(no_mangle)] pub unsafe extern "C" fn $sign1(k:*const u8,n:usize,m:*const u8,ml:usize,c:*const u8,cl:usize,r:*const [u8;32],o:*mut u8)->i32{ if n!=$sk {return 0} match f::sign(&SK::new(*(k as *const [u8;$sk])),sl(m,ml),sl(c,cl),*r) {Ok(s)=>{out(o,s.as_slice());1},Err(_)=>0} }
 #[unsafe(no_mangle)] pub unsafe extern "C" fn $verify(pk:*const u8,pl:usize,m:*const u8,ml:usize,c:*const u8,cl:usize,s:*const u8,l:usize)->i32{ if pl!=$pk||l!=$sg {return 0} f::verify(&$VK::new(*(pk as *const [u8;$pk])),sl(m,ml),sl(c,cl),&$SG::new(*(s as *const [u8;$sg]))).is_ok() as i32 }
}}}
dsa!(d44,ml_dsa_44,MLDSA44VerificationKey,MLDSA44Signature,1312,2560,2420,keygen44,fromseed44,import44,free44,pkof44,sign44,sign144,verify44);
dsa!(d65,ml_dsa_65,MLDSA65VerificationKey,MLDSA65Signature,1952,4032,3309,keygen65,fromseed65,import65,free65,pkof65,sign65,sign165,verify65);
dsa!(d87,ml_dsa_87,MLDSA87VerificationKey,MLDSA87Signature,2592,4896,4627,keygen87,fromseed87,import87,free87,pkof87,sign87,sign187,verify87);

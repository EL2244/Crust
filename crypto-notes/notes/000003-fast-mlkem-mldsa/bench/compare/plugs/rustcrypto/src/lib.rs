// C ABI (pq.h) over the RustCrypto crates ml-kem and ml-dsa.
#![allow(deprecated, unsafe_op_in_unsafe_fn, clippy::missing_safety_doc)]
use core::{ptr::null_mut, slice::from_raw_parts as sl};
unsafe fn out(p: *mut u8, b: &[u8]) {
    core::ptr::copy_nonoverlapping(b.as_ptr(), p, b.len())
}
fn bx<T>(t: T) -> *mut T {
    Box::into_raw(Box::new(t))
}
fn obx<T>(t: Option<T>) -> *mut T {
    t.map_or(null_mut(), bx)
}
unsafe fn fr<T>(p: *mut T) {
    drop(Box::from_raw(p))
}
type B = *const u8;
type O = *mut u8;

macro_rules! dsa {
    ($m:ident,$P:ident,$pk:expr,$sk:expr,$sig:expr,$keygen:ident,$fromseed:ident,$import:ident,$free:ident,$pkof:ident,$sign:ident,$sign1:ident,$verify:ident,$prep:ident,$pfree:ident,$pver:ident) => {
        mod $m {
            use super::*;
            use ml_dsa::*;
            type E = ExpandedSigningKey<$P>;
            type V = VerifyingKey<$P>;
            pub enum K {
                S(SigningKey<$P>),
                E(Box<E>),
            }
            unsafe fn sg(k: &E, m: B, ml: usize, c: B, cl: usize, r: B, o: O) -> i32 {
                let (m, c, r) = (sl(m, ml), sl(c, cl), &*(r as *const B32));
                if r.iter().all(|x| *x == 0) {
                    match k.sign_deterministic(m, c) {
                        Ok(s) => {
                            out(o, &s.encode());
                            1
                        }
                        Err(_) => 0,
                    }
                } else if cl > 255 {
                    0
                } else {
                    out(o, &k.sign_internal(&[&[0, cl as u8], c, m], r).encode());
                    1
                }
            }
            unsafe fn vf(k: &V, m: B, ml: usize, c: B, cl: usize, s: B, l: usize) -> i32 {
                if l != $sig {
                    return 0;
                }
                match Signature::<$P>::decode(&*(s as *const EncodedSignature<$P>)) {
                    Some(s) => k.verify_with_context(sl(m, ml), sl(c, cl), &s) as i32,
                    None => 0,
                }
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $keygen(s: B, pk: O, sk: O) -> i32 {
                let k = SigningKey::<$P>::from_seed(&*(s as *const Seed));
                out(pk, &k.as_ref().encode());
                out(sk, &k.expanded_key().to_expanded());
                1
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $fromseed(s: B) -> *mut K {
                bx(K::S(SigningKey::from_seed(&*(s as *const Seed))))
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $import(p: B, n: usize) -> *mut K {
                if n != $sk {
                    return null_mut();
                }
                bx(K::E(Box::new(E::from_expanded(
                    &*(p as *const ExpandedSigningKeyBytes<$P>),
                ))))
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $free(k: *mut K) {
                fr(k)
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $pkof(k: *const K, o: O) {
                match &*k {
                    K::S(k) => out(o, &k.as_ref().encode()),
                    K::E(k) => out(o, &k.verifying_key().encode()),
                }
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $sign(
                k: *const K,
                m: B,
                ml: usize,
                c: B,
                cl: usize,
                r: B,
                o: O,
            ) -> i32 {
                sg(
                    match &*k {
                        K::S(k) => k.expanded_key(),
                        K::E(k) => k,
                    },
                    m,
                    ml,
                    c,
                    cl,
                    r,
                    o,
                )
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $sign1(
                p: B,
                n: usize,
                m: B,
                ml: usize,
                c: B,
                cl: usize,
                r: B,
                o: O,
            ) -> i32 {
                if n != $sk {
                    return 0;
                }
                sg(
                    &E::from_expanded(&*(p as *const ExpandedSigningKeyBytes<$P>)),
                    m,
                    ml,
                    c,
                    cl,
                    r,
                    o,
                )
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $verify(
                p: B,
                pl: usize,
                m: B,
                ml: usize,
                c: B,
                cl: usize,
                s: B,
                l: usize,
            ) -> i32 {
                if pl != $pk {
                    return 0;
                }
                vf(
                    &V::decode(&*(p as *const EncodedVerifyingKey<$P>)),
                    m,
                    ml,
                    c,
                    cl,
                    s,
                    l,
                )
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $prep(p: B, pl: usize) -> *mut V {
                if pl != $pk {
                    return null_mut();
                }
                bx(V::decode(&*(p as *const EncodedVerifyingKey<$P>)))
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $pfree(k: *mut V) {
                fr(k)
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $pver(
                k: *const V,
                m: B,
                ml: usize,
                c: B,
                cl: usize,
                s: B,
                l: usize,
            ) -> i32 {
                vf(&*k, m, ml, c, cl, s, l)
            }
        }
    };
}
dsa!(
    d44,
    MlDsa44,
    1312,
    2560,
    2420,
    keygen44,
    fromseed44,
    import44,
    free44,
    pkof44,
    sign44,
    sign144,
    verify44,
    prep44,
    prepfree44,
    prepverify44
);
dsa!(
    d65,
    MlDsa65,
    1952,
    4032,
    3309,
    keygen65,
    fromseed65,
    import65,
    free65,
    pkof65,
    sign65,
    sign165,
    verify65,
    prep65,
    prepfree65,
    prepverify65
);
dsa!(
    d87,
    MlDsa87,
    2592,
    4896,
    4627,
    keygen87,
    fromseed87,
    import87,
    free87,
    pkof87,
    sign87,
    sign187,
    verify87,
    prep87,
    prepfree87,
    prepverify87
);

macro_rules! kem {
    ($m:ident,$P:ident,$ek:expr,$dk:expr,$ct:expr,$keygen:ident,$iek:ident,$ekfree:ident,$enc:ident,$enc1:ident,$idk:ident,$dkfree:ident,$dec:ident,$dec1:ident,$kgdec:ident,$prep:ident,$pfree:ident,$penc:ident) => {
        mod $m {
            use super::*;
            use ml_kem::{
                kem::{Decapsulate, Key, KeyExport},
                *,
            };
            type E = EncapsulationKey<$P>;
            type D = DecapsulationKey<$P>;
            unsafe fn ek(p: B, n: usize) -> Option<E> {
                if n != $ek {
                    return None;
                }
                E::new(&*(p as *const Key<E>)).ok()
            }
            unsafe fn dk(p: B, n: usize) -> Option<D> {
                if n != $dk {
                    return None;
                }
                D::from_expanded(&*(p as *const ExpandedDecapsulationKey<$P>)).ok()
            }
            unsafe fn en(k: &E, m: B, ct: O, ss: O) -> i32 {
                let (c, s) = k.encapsulate_deterministic(&*(m as *const B32));
                out(ct, &c);
                out(ss, &s);
                1
            }
            unsafe fn de(k: &D, c: B, n: usize, ss: O) -> i32 {
                if n != $ct {
                    return 0;
                }
                out(ss, &k.decapsulate(&*(c as *const Ciphertext<$P>)));
                1
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $keygen(s: B, e: O, d: O) -> i32 {
                let x = D::from_seed(*(s as *const Seed)).to_expanded_bytes();
                out(d, &x);
                out(e, &x[$ek - 32..2 * $ek - 32]);
                1
            } // the expanded key holds ek
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $iek(p: B, n: usize) -> *mut E {
                obx(ek(p, n))
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $ekfree(k: *mut E) {
                fr(k)
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $enc(k: *const E, m: B, ct: O, ss: O) -> i32 {
                en(&*k, m, ct, ss)
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $enc1(p: B, n: usize, m: B, ct: O, ss: O) -> i32 {
                match ek(p, n) {
                    Some(k) => en(&k, m, ct, ss),
                    None => 0,
                }
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $idk(p: B, n: usize) -> *mut D {
                obx(dk(p, n))
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $dkfree(k: *mut D) {
                fr(k)
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $dec(k: *const D, c: B, n: usize, ss: O) -> i32 {
                de(&*k, c, n, ss)
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $dec1(p: B, l: usize, c: B, n: usize, ss: O) -> i32 {
                match dk(p, l) {
                    Some(k) => de(&k, c, n, ss),
                    None => 0,
                }
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $kgdec(s: B, e: O, c: B, n: usize, ss: O) -> i32 {
                let k = D::from_seed(*(s as *const Seed));
                out(e, &k.encapsulation_key().to_bytes());
                de(&k, c, n, ss)
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $prep(p: B, n: usize) -> *mut E {
                obx(ek(p, n))
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $pfree(k: *mut E) {
                fr(k)
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $penc(k: *const E, m: B, ct: O, ss: O) -> i32 {
                en(&*k, m, ct, ss)
            }
        }
    };
}
kem!(
    k512,
    MlKem512,
    800,
    1632,
    768,
    kem_keygen512,
    kem_ek512,
    kem_ekfree512,
    kem_enc512,
    kem_enc1512,
    kem_dk512,
    kem_dkfree512,
    kem_dec512,
    kem_dec1512,
    kem_kgdec512,
    kem_prep512,
    kem_pfree512,
    kem_penc512
);
kem!(
    k768,
    MlKem768,
    1184,
    2400,
    1088,
    kem_keygen768,
    kem_ek768,
    kem_ekfree768,
    kem_enc768,
    kem_enc1768,
    kem_dk768,
    kem_dkfree768,
    kem_dec768,
    kem_dec1768,
    kem_kgdec768,
    kem_prep768,
    kem_pfree768,
    kem_penc768
);
kem!(
    k1024,
    MlKem1024,
    1568,
    3168,
    1568,
    kem_keygen1024,
    kem_ek1024,
    kem_ekfree1024,
    kem_enc1024,
    kem_enc11024,
    kem_dk1024,
    kem_dkfree1024,
    kem_dec1024,
    kem_dec11024,
    kem_kgdec1024,
    kem_prep1024,
    kem_pfree1024,
    kem_penc1024
);

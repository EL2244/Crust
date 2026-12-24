// C ABI (pq.h) over the crates fips203 and fips204.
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
    ($m:ident,$md:ident,$keygen:ident,$fromseed:ident,$import:ident,$free:ident,$pkof:ident,$sign:ident,$sign1:ident,$verify:ident,$prep:ident,$pfree:ident,$pver:ident) => {
        mod $m {
            use super::*;
            use fips204::{traits::*, $md::*};
            pub enum K {
                S(Box<(PublicKey, PrivateKey)>),
                E(Box<PrivateKey>),
            }
            unsafe fn sk(p: B, n: usize) -> Option<PrivateKey> {
                if n != SK_LEN {
                    return None;
                }
                PrivateKey::try_from_bytes(*(p as *const [u8; SK_LEN])).ok()
            }
            unsafe fn pk(p: B, n: usize) -> Option<PublicKey> {
                if n != PK_LEN {
                    return None;
                }
                PublicKey::try_from_bytes(*(p as *const [u8; PK_LEN])).ok()
            }
            unsafe fn sg(k: &PrivateKey, m: B, ml: usize, c: B, cl: usize, r: B, o: O) -> i32 {
                match k.try_sign_with_seed(&*(r as *const [u8; 32]), sl(m, ml), sl(c, cl)) {
                    Ok(s) => {
                        out(o, &s);
                        1
                    }
                    Err(_) => 0,
                }
            }
            unsafe fn vf(k: &PublicKey, m: B, ml: usize, c: B, cl: usize, s: B, l: usize) -> i32 {
                if l != SIG_LEN {
                    return 0;
                }
                k.verify(sl(m, ml), &*(s as *const [u8; SIG_LEN]), sl(c, cl)) as i32
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $keygen(s: B, p: O, k: O) -> i32 {
                let (a, b) = KG::keygen_from_seed(&*(s as *const [u8; 32]));
                out(p, &a.into_bytes());
                out(k, &b.into_bytes());
                1
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $fromseed(s: B) -> *mut K {
                bx(K::S(Box::new(KG::keygen_from_seed(
                    &*(s as *const [u8; 32]),
                ))))
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $import(p: B, n: usize) -> *mut K {
                obx(sk(p, n).map(|k| K::E(Box::new(k))))
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $free(k: *mut K) {
                fr(k)
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $pkof(k: *const K, o: O) {
                match &*k {
                    K::S(k) => out(o, &k.0.clone().into_bytes()),
                    K::E(k) => out(o, &k.get_public_key().into_bytes()),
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
                        K::S(k) => &k.1,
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
                match sk(p, n) {
                    Some(k) => sg(&k, m, ml, c, cl, r, o),
                    None => 0,
                }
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
                match pk(p, pl) {
                    Some(k) => vf(&k, m, ml, c, cl, s, l),
                    None => 0,
                }
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $prep(p: B, pl: usize) -> *mut PublicKey {
                obx(pk(p, pl))
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $pfree(k: *mut PublicKey) {
                fr(k)
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $pver(
                k: *const PublicKey,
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
    ml_dsa_44,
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
    ml_dsa_65,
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
    ml_dsa_87,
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
    ($m:ident,$md:ident,$keygen:ident,$iek:ident,$ekfree:ident,$enc:ident,$enc1:ident,$idk:ident,$dkfree:ident,$dec:ident,$dec1:ident,$kgdec:ident,$prep:ident,$pfree:ident,$penc:ident) => {
        mod $m {
            use super::*;
            use fips203::{traits::*, $md::*};
            type E = EncapsKey;
            type D = DecapsKey;
            unsafe fn kg(s: B) -> (E, D) {
                KG::keygen_from_seed(*(s as *const [u8; 32]), *(s.add(32) as *const [u8; 32]))
            }
            unsafe fn ek(p: B, n: usize) -> Option<E> {
                if n != EK_LEN {
                    return None;
                }
                E::try_from_bytes(*(p as *const [u8; EK_LEN])).ok()
            }
            unsafe fn dk(p: B, n: usize) -> Option<D> {
                if n != DK_LEN {
                    return None;
                }
                D::try_from_bytes(*(p as *const [u8; DK_LEN])).ok()
            }
            unsafe fn en(k: &E, m: B, ct: O, ss: O) -> i32 {
                let (s, c) = k.encaps_from_seed(&*(m as *const [u8; 32]));
                out(ct, &c.into_bytes());
                out(ss, &s.into_bytes());
                1
            }
            unsafe fn de(k: &D, c: B, n: usize, ss: O) -> i32 {
                if n != CT_LEN {
                    return 0;
                }
                match CipherText::try_from_bytes(*(c as *const [u8; CT_LEN]))
                    .and_then(|c| k.try_decaps(&c))
                {
                    Ok(s) => {
                        out(ss, &s.into_bytes());
                        1
                    }
                    Err(_) => 0,
                }
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $keygen(s: B, e: O, d: O) -> i32 {
                let (a, b) = kg(s);
                out(e, &a.into_bytes());
                out(d, &b.into_bytes());
                1
            }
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
                let (a, b) = kg(s);
                out(e, &a.into_bytes());
                de(&b, c, n, ss)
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
    ml_kem_512,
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
    ml_kem_768,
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
    ml_kem_1024,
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

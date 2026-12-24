// C ABI (pq.h) over pyca/verified-garbage. Private keys are seed-only there, so: no importS, no kem_dkK (kem_dkseedK instead); expandS = prepare().
use core::slice::from_raw_parts as sl;
use verified_garbage as vg;
unsafe fn out(p: *mut u8, b: &[u8]) {
    unsafe { core::ptr::copy_nonoverlapping(b.as_ptr(), p, b.len()) }
}
fn bx<T>(t: T) -> *mut T {
    Box::into_raw(Box::new(t))
}
macro_rules! dsa {
    ($m:ident,$md:ident,$SK:ident,$VK:ident,$PS:ident,$PV:ident,$pk:expr,$sig:expr,$fromseed:ident,$free:ident,$pkof:ident,$sign:ident,$verify:ident,$prep:ident,$pfree:ident,$pver:ident,$expand:ident,$xfree:ident,$signx:ident) => {
        mod $m {
            use super::*;
            use vg::$md::*;
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $fromseed(s: *const [u8; 32]) -> *mut $SK {
                unsafe {
                    match $SK::from_seed(&*s) {
                        Ok(k) => bx(k),
                        Err(_) => core::ptr::null_mut(),
                    }
                }
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $free(k: *mut $SK) {
                unsafe { drop(Box::from_raw(k)) }
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $pkof(k: *const $SK, p: *mut u8) {
                unsafe { out(p, (*k).verifying_key().as_bytes()) }
            }
            // rnd must be zero (the public API has no caller-given rnd with a message); otherwise -1
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $sign(
                k: *const $SK,
                m: *const u8,
                ml: usize,
                c: *const u8,
                cl: usize,
                r: *const [u8; 32],
                o: *mut u8,
            ) -> i32 {
                unsafe {
                    if *r != [0; 32] {
                        return -1;
                    }
                    match (*k).sign_deterministic(sl(m, ml), sl(c, cl)) {
                        Ok(s) => {
                            out(o, &s);
                            1
                        }
                        Err(_) => 0,
                    }
                }
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $expand(k: *mut $SK) -> *mut $PS {
                unsafe { bx(Box::from_raw(k).prepare()) }
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $xfree(k: *mut $PS) {
                unsafe { drop(Box::from_raw(k)) }
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $signx(
                k: *const $PS,
                m: *const u8,
                ml: usize,
                c: *const u8,
                cl: usize,
                r: *const [u8; 32],
                o: *mut u8,
            ) -> i32 {
                unsafe {
                    if *r != [0; 32] {
                        return -1;
                    }
                    match (*k).sign_deterministic(sl(m, ml), sl(c, cl)) {
                        Ok(s) => {
                            out(o, &s);
                            1
                        }
                        Err(_) => 0,
                    }
                }
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $verify(
                pk: *const u8,
                pl: usize,
                m: *const u8,
                ml: usize,
                c: *const u8,
                cl: usize,
                s: *const u8,
                l: usize,
            ) -> i32 {
                unsafe {
                    if pl != $pk || l != $sig {
                        return 0;
                    }
                    $VK::from_bytes(&*(pk as *const [u8; $pk]))
                        .verify(sl(m, ml), sl(c, cl), &*(s as *const [u8; $sig]))
                        .is_ok() as i32
                }
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $prep(pk: *const u8, pl: usize) -> *mut $PV {
                unsafe {
                    if pl != $pk {
                        return core::ptr::null_mut();
                    }
                    bx($VK::from_bytes(&*(pk as *const [u8; $pk])).prepare())
                }
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $pfree(k: *mut $PV) {
                unsafe { drop(Box::from_raw(k)) }
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $pver(
                k: *const $PV,
                m: *const u8,
                ml: usize,
                c: *const u8,
                cl: usize,
                s: *const u8,
                l: usize,
            ) -> i32 {
                unsafe {
                    if l != $sig {
                        return 0;
                    }
                    (*k).verify(sl(m, ml), sl(c, cl), &*(s as *const [u8; $sig]))
                        .is_ok() as i32
                }
            }
        }
    };
}
dsa!(
    d44,
    mldsa44,
    SigningKey44,
    VerifyingKey44,
    PreparedSigningKey44,
    PreparedVerifyingKey44,
    1312,
    2420,
    fromseed44,
    free44,
    pkof44,
    sign44,
    verify44,
    prep44,
    prepfree44,
    prepverify44,
    expand44,
    xfree44,
    signx44
);
dsa!(
    d65,
    mldsa65,
    SigningKey65,
    VerifyingKey65,
    PreparedSigningKey65,
    PreparedVerifyingKey65,
    1952,
    3309,
    fromseed65,
    free65,
    pkof65,
    sign65,
    verify65,
    prep65,
    prepfree65,
    prepverify65,
    expand65,
    xfree65,
    signx65
);
dsa!(
    d87,
    mldsa87,
    SigningKey87,
    VerifyingKey87,
    PreparedSigningKey87,
    PreparedVerifyingKey87,
    2592,
    4627,
    fromseed87,
    free87,
    pkof87,
    sign87,
    verify87,
    prep87,
    prepfree87,
    prepverify87,
    expand87,
    xfree87,
    signx87
);
macro_rules! kem { ($(#[$at:meta])* $m:ident,$md:ident,$EK:ident,$DK:ident,$ek:expr,$ct:expr,$keygen:ident,$iek:ident,$ekfree:ident,$enc:ident,$dks:ident,$dkfree:ident,$dec:ident) => { $(#[$at])* mod $m { use super::*; use vg::$md::*;
 #[unsafe(no_mangle)] pub unsafe extern "C" fn $keygen(s:*const [u8;64],ek:*mut u8,_dk:*mut u8)->i32{ unsafe{ match $DK::from_seed(&*s){Ok(k)=>{out(ek,k.encapsulation_key().as_bytes());1},Err(_)=>0} } }
 #[unsafe(no_mangle)] pub unsafe extern "C" fn $iek(p:*const u8,n:usize)->*mut $EK{ unsafe{ if n!=$ek {return core::ptr::null_mut()} match $EK::from_bytes(&*(p as *const [u8;$ek])){Ok(k)=>bx(k),Err(_)=>core::ptr::null_mut()} } }
 #[unsafe(no_mangle)] pub unsafe extern "C" fn $ekfree(k:*mut $EK){ unsafe{drop(Box::from_raw(k))} }
 #[unsafe(no_mangle)] pub unsafe extern "C" fn $enc(k:*const $EK,m:*const [u8;32],ct:*mut u8,ss:*mut u8)->i32{ unsafe{ match (*k).encapsulate_internal(&*m){Ok((s,c))=>{out(ct,&c);out(ss,&s);1},Err(_)=>0} } }
 #[unsafe(no_mangle)] pub unsafe extern "C" fn $dks(s:*const [u8;64])->*mut $DK{ unsafe{ match $DK::from_seed(&*s){Ok(k)=>bx(k),Err(_)=>core::ptr::null_mut()} } }
 #[unsafe(no_mangle)] pub unsafe extern "C" fn $dkfree(k:*mut $DK){ unsafe{drop(Box::from_raw(k))} }
 #[unsafe(no_mangle)] pub unsafe extern "C" fn $dec(k:*const $DK,c:*const u8,n:usize,ss:*mut u8)->i32{ unsafe{ if n!=$ct {return 0} match (*k).decapsulate(&*(c as *const [u8;$ct])){Ok(s)=>{out(ss,&s);1},Err(_)=>0} } }
}}}
kem!(
    k768,
    mlkem768,
    EncapsulationKey768,
    DecapsulationKey768,
    1184,
    1088,
    kem_keygen768,
    kem_ek768,
    kem_ekfree768,
    kem_enc768,
    kem_dkseed768,
    kem_dkfree768,
    kem_dec768
);
kem!(
    k1024,
    mlkem1024,
    EncapsulationKey1024,
    DecapsulationKey1024,
    1568,
    1568,
    kem_keygen1024,
    kem_ek1024,
    kem_ekfree1024,
    kem_enc1024,
    kem_dkseed1024,
    kem_dkfree1024,
    kem_dec1024
);
#[unsafe(no_mangle)]
pub unsafe extern "C" fn kem_enc1768(
    p: *const u8,
    n: usize,
    m: *const [u8; 32],
    ct: *mut u8,
    ss: *mut u8,
) -> i32 {
    unsafe {
        if n != 1184 {
            return 0;
        }
        let Ok(k) = vg::mlkem768::EncapsulationKey768::from_bytes(&*(p as *const [u8; 1184]))
        else {
            return 0;
        };
        match k.encapsulate_internal(&*m) {
            Ok((s, c)) => {
                out(ct, &c);
                out(ss, &s);
                1
            }
            Err(_) => 0,
        }
    }
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn kem_enc11024(
    p: *const u8,
    n: usize,
    m: *const [u8; 32],
    ct: *mut u8,
    ss: *mut u8,
) -> i32 {
    unsafe {
        if n != 1568 {
            return 0;
        }
        let Ok(k) = vg::mlkem1024::EncapsulationKey1024::from_bytes(&*(p as *const [u8; 1568]))
        else {
            return 0;
        };
        match k.encapsulate_internal(&*m) {
            Ok((s, c)) => {
                out(ct, &c);
                out(ss, &s);
                1
            }
            Err(_) => 0,
        }
    }
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn kem_kgdec768(
    s: *const [u8; 64],
    ek: *mut u8,
    c: *const u8,
    cl: usize,
    ss: *mut u8,
) -> i32 {
    unsafe {
        if cl != 1088 {
            return 0;
        }
        let Ok(k) = vg::mlkem768::DecapsulationKey768::from_seed(&*s) else {
            return 0;
        };
        out(ek, k.encapsulation_key().as_bytes());
        match k.decapsulate(&*(c as *const [u8; 1088])) {
            Ok(x) => {
                out(ss, &x);
                1
            }
            Err(_) => 0,
        }
    }
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn kem_kgdec1024(
    s: *const [u8; 64],
    ek: *mut u8,
    c: *const u8,
    cl: usize,
    ss: *mut u8,
) -> i32 {
    unsafe {
        if cl != 1568 {
            return 0;
        }
        let Ok(k) = vg::mlkem1024::DecapsulationKey1024::from_seed(&*s) else {
            return 0;
        };
        out(ek, k.encapsulation_key().as_bytes());
        match k.decapsulate(&*(c as *const [u8; 1568])) {
            Ok(x) => {
                out(ss, &x);
                1
            }
            Err(_) => 0,
        }
    }
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fromseedx44(s: *const [u8; 32]) -> *mut vg::mldsa44::PreparedSigningKey44 {
    unsafe {
        match vg::mldsa44::SigningKey44::from_seed(&*s) {
            Ok(k) => bx(k.prepare()),
            Err(_) => core::ptr::null_mut(),
        }
    }
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fromseedx65(s: *const [u8; 32]) -> *mut vg::mldsa65::PreparedSigningKey65 {
    unsafe {
        match vg::mldsa65::SigningKey65::from_seed(&*s) {
            Ok(k) => bx(k.prepare()),
            Err(_) => core::ptr::null_mut(),
        }
    }
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fromseedx87(s: *const [u8; 32]) -> *mut vg::mldsa87::PreparedSigningKey87 {
    unsafe {
        match vg::mldsa87::SigningKey87::from_seed(&*s) {
            Ok(k) => bx(k.prepare()),
            Err(_) => core::ptr::null_mut(),
        }
    }
}

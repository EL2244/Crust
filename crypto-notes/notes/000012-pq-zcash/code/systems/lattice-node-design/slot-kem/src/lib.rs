//! C ABI over the KEM slot. id 1 = ML-KEM-1024 with 8 scopes, 2 = diversified KEM, 3 = toy (for fuzzing, NOT secure).
mod code; mod diversified; mod hash; mod slot;
use {diversified::Div, hash::dg, slot::{Dk, Stock, Toy}}; use std::{ffi::c_void, slice::{from_raw_parts as r, from_raw_parts_mut as w}};
macro_rules! by { ($id:expr, $K:ident, $e:expr) => { match $id { 1 => { type $K = Stock; $e } 2 => { type $K = Div; $e } 3 => { type $K = Toy; $e } _ => std::process::abort() } } }
unsafe fn a<const L: usize>(p: *const u8) -> [u8; L] { r(p, L).try_into().unwrap() }
#[no_mangle] pub extern "C" fn dk_ct(id: i32) -> usize { by!(id, K, K::CT) }
#[no_mangle] pub extern "C" fn dk_ek(id: i32) -> usize { by!(id, K, K::EK) }
#[no_mangle] pub unsafe extern "C" fn dk_addr(id: i32, sd: *const u8, d: *const u8, sg: *const u8, ek: *mut u8) { let v = if id == 1 { Stock::addr1(&dg(r(sd, 32)), &a(d)) } else { by!(id, K, K::addr(&K::key(&dg(r(sd, 32))), &a(d), &dg(r(sg, 32)))) }; w(ek, v.len()).copy_from_slice(&v) }
#[no_mangle] pub unsafe extern "C" fn dk_canon(id: i32, mu: *mut u8) { by!(id, K, { let m = K::seed(a(mu)); w(mu, 32).copy_from_slice(&m) }) }
#[no_mangle] pub unsafe extern "C" fn dk_iscanon(id: i32, mu: *const u8) -> i32 { by!(id, K, K::canon(&a(mu)) as i32) }
#[no_mangle] pub unsafe extern "C" fn dk_payable(id: i32, ek: *const u8) -> i32 { by!(id, K, K::valid(r(ek, K::EK)) as i32) }
#[no_mangle] pub unsafe extern "C" fn dk_enc(id: i32, d: *const u8, sg: *const u8, ek: *const u8, mu: *const u8, ad: *const u8, c: *mut u8) -> i32 { by!(id, K, { let o = w(c, K::CT); if !K::valid(r(ek, K::EK)) || !K::canon(&a(mu)) { o.fill(0); return 0 } o.copy_from_slice(&K::enc(&a(d), &dg(r(sg, 32)), r(ek, K::EK), &a(mu), &dg(r(ad, 32)))); 1 }) }
#[no_mangle] pub unsafe extern "C" fn dk_key(id: i32, sd: *const u8) -> *mut c_void { by!(id, K, Box::into_raw(Box::new(K::key(&dg(r(sd, 32))))) as *mut c_void) }
#[no_mangle] pub unsafe extern "C" fn dk_free(id: i32, k: *mut c_void) { by!(id, K, drop(Box::from_raw(k as *mut <K as Dk>::Sk))) }
#[no_mangle] pub unsafe extern "C" fn dk_dec(id: i32, k: *const c_void, sgf: extern "C" fn(*mut c_void, *const u8, *mut u8), ctx: *mut c_void, c: *const u8, ad: *const u8, d: *mut u8, mu: *mut u8) -> i32 { by!(id, K, {
    let (ok, x, m) = K::dec(&*(k as *const <K as Dk>::Sk), &|d| { let mut s = [0u8; 32]; sgf(ctx, d.as_ptr(), s.as_mut_ptr()); dg(&s) }, r(c, K::CT), &dg(r(ad, 32)));
    let b = (ok as u8).wrapping_neg(); for i in 0..16 { *d.add(i) = x[i] & b } for i in 0..32 { *mu.add(i) = m[i] & b } ok as i32 }) }
#[no_mangle] pub unsafe extern "C" fn dk_lab(id: i32, mu: *const u8, c: *const u8, ad: *const u8, d: *mut u8) { by!(id, K, w(d, 16).copy_from_slice(&K::lab(&a(mu), r(c, K::CT), &dg(r(ad, 32))))) }
#[no_mangle] pub unsafe extern "C" fn dk_fill(id: i32, z: *const u8, c: *mut u8) { by!(id, K, w(c, K::CT).copy_from_slice(&K::fill(&dg(r(z, 32))))) }

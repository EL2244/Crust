//! ML-KEM-1024 from the library of note 000003, for the instruction set of this build, with prepared decapsulation keys.
use crate::mlkem::*;
use std::sync::OnceLock;

pub struct Note3;
#[repr(C, align(64))]
pub struct Prepared([u8; 576 * 20 + 4096 + 128]);

extern "C" {
    fn fastpq_cpu() -> u32;
    fn fastpq_mlkem1024_keygen_prepared(cpu: u32, ek: *mut u8, p: *mut Prepared, seed: *const u8);
    fn fastpq_mlkem1024_encaps(cpu: u32, ct: *mut u8, key: *mut u8, ek: *const u8, m: *const u8) -> i32;
    fn fastpq_mlkem1024_decaps_prepared(key: *mut u8, ct: *const u8, p: *const Prepared) -> i32;
}
fn cpu() -> u32 {
    static CPU: OnceLock<u32> = OnceLock::new();
    if cfg!(target_feature = "avx512vl") { *CPU.get_or_init(|| unsafe { fastpq_cpu() }) } else { cfg!(target_feature = "avx2") as u32 }
}

impl MlKem for Note3 {
    const NAME: &'static str = "note 000003";
    type Dk = Box<Prepared>;
    fn keygen(seed: &[u8; 64]) -> (Box<Prepared>, Vec<u8>) {
        let (mut p, mut ek) = (Box::new(Prepared([0; 576 * 20 + 4096 + 128])), vec![0; EK]);
        unsafe { fastpq_mlkem1024_keygen_prepared(cpu(), ek.as_mut_ptr(), &mut *p, seed.as_ptr()) };
        (p, ek)
    }
    fn encaps(ek: &[u8], m: &B32) -> (B32, [u8; CT]) {
        let (mut k, mut ct) = ([0; 32], [0; CT]);
        assert!(ek.len() == EK && unsafe { fastpq_mlkem1024_encaps(cpu(), ct.as_mut_ptr(), k.as_mut_ptr(), ek.as_ptr(), m.as_ptr()) } == 1);
        (k, ct)
    }
    fn decaps(dk: &Box<Prepared>, ct: &[u8; CT]) -> B32 {
        let mut k = [0; 32];
        assert_eq!(unsafe { fastpq_mlkem1024_decaps_prepared(k.as_mut_ptr(), ct.as_ptr(), &**dk) }, 1);
        k
    }
}

//! ML-KEM-1024 from AWS-LC, a vectorized public implementation.
use kem::mlkem::*;
use aws_lc_sys::*;
use std::ptr::null_mut;

pub struct Aws;
pub struct AwsDk(*mut EVP_PKEY);
unsafe impl Send for AwsDk {}
unsafe impl Sync for AwsDk {}
impl Drop for AwsDk { fn drop(&mut self) { unsafe { EVP_PKEY_free(self.0) } } }

impl MlKem for Aws {
    const NAME: &'static str = "AWS-LC";
    type Dk = AwsDk;
    fn keygen(seed: &[u8; 64]) -> (AwsDk, Vec<u8>) {
        unsafe {
            let (ctx, mut key, mut ek) = (EVP_PKEY_CTX_new_id(EVP_PKEY_KEM, null_mut()), null_mut(), vec![0; EK]);
            assert!(EVP_PKEY_CTX_kem_set_params(ctx, NID_MLKEM1024) == 1 && EVP_PKEY_keygen_init(ctx) == 1);
            assert_eq!(EVP_PKEY_keygen_deterministic(ctx, &mut key, seed.as_ptr(), &mut 64), 1);
            assert_eq!(EVP_PKEY_get_raw_public_key(key, ek.as_mut_ptr(), &mut { EK }), 1);
            EVP_PKEY_CTX_free(ctx);
            (AwsDk(key), ek)
        }
    }
    fn encaps(ek: &[u8], m: &B32) -> (B32, [u8; CT]) {
        unsafe {
            let key = AwsDk(EVP_PKEY_kem_new_raw_public_key(NID_MLKEM1024, ek.as_ptr(), ek.len()));
            let (ctx, mut k, mut ct) = (EVP_PKEY_CTX_new(key.0, null_mut()), [0; 32], [0; CT]);
            let ok = EVP_PKEY_encapsulate_deterministic(ctx, ct.as_mut_ptr(), &mut { CT }, k.as_mut_ptr(), &mut 32, m.as_ptr(), &mut 32);
            assert_eq!(ok, 1);
            EVP_PKEY_CTX_free(ctx);
            (k, ct)
        }
    }
    fn decaps(dk: &AwsDk, ct: &[u8; CT]) -> B32 {
        unsafe {
            let (ctx, mut k) = (EVP_PKEY_CTX_new(dk.0, null_mut()), [0; 32]);
            assert_eq!(EVP_PKEY_decapsulate(ctx, k.as_mut_ptr(), &mut 32, ct.as_ptr(), CT), 1);
            EVP_PKEY_CTX_free(ctx);
            k
        }
    }
}

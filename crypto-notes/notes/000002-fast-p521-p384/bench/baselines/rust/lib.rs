//! Adapter for RustCrypto, ring, graviola and fiat-crypto (see ../../adapter.h).
//! The argument of bench_open names the library.
use std::ffi::{c_char, c_int, c_void, CStr, CString};

#[repr(C)]
pub struct Input {
    len: usize,
    digest_len: usize,
    d: [u8; 66],
    k: [u8; 66],
    a: [u8; 66],
    b: [u8; 66],
    x: [u8; 66],
    y: [u8; 66],
    q: [u8; 133],
    p: [u8; 133],
    msg: [u8; 32],
    digest: [u8; 64],
    sig: [u8; 132],
}

impl Input {
    fn point<'a>(&self, p: &'a [u8]) -> &'a [u8] {
        &p[..1 + 2 * self.len]
    }
    fn digest(&self) -> &[u8] {
        &self.digest[..self.digest_len]
    }
    fn sig(&self) -> &[u8] {
        &self.sig[..2 * self.len]
    }
}

/// Where a timed call leaves its result.
struct Out {
    len: usize,
    bytes: [u8; 199],
}
impl Out {
    fn put(&mut self, parts: &[&[u8]]) {
        self.len = 0;
        for p in parts {
            self.bytes[self.len..self.len + p.len()].copy_from_slice(p);
            self.len += p.len();
        }
    }
}

/// The timed part of an operation, and the function that parses inputs and makes it.
type Run = Box<dyn FnMut(usize, &mut Out)>;
type Prepare = fn(&'static [Input]) -> Run;

#[repr(C)]
pub struct Op {
    curve: *const c_char,
    name: *const c_char,
    variant: *const c_char,
    note: *const c_char,
    batch: u32,
    chain: u32,
    prepare: unsafe extern "C" fn(*const Op, *const Input, usize) -> *mut c_void,
    run: unsafe extern "C" fn(*mut c_void, usize) -> c_int,
    result: unsafe extern "C" fn(*mut c_void, usize, *mut u8) -> usize,
    release: unsafe extern "C" fn(*mut c_void),
    private: Prepare,
}

#[repr(C)]
pub struct Lib {
    abi: u32,
    name: *const c_char,
    version: *const c_char,
    n_ops: usize,
    ops: *const Op,
}

unsafe extern "C" fn prepare(op: *const Op, pool: *const Input, n: usize) -> *mut c_void {
    let run = ((*op).private)(std::slice::from_raw_parts(pool, n));
    Box::into_raw(Box::new((run, Out { len: 0, bytes: [0; 199] }))).cast()
}
unsafe extern "C" fn run(state: *mut c_void, i: usize) -> c_int {
    let (run, out) = &mut *state.cast::<(Run, Out)>();
    run(i, out); // failures panic
    0
}
unsafe extern "C" fn result(state: *mut c_void, _: usize, to: *mut u8) -> usize {
    let out = &(*state.cast::<(Run, Out)>()).1;
    std::ptr::copy_nonoverlapping(out.bytes.as_ptr(), to, out.len);
    out.len
}
unsafe extern "C" fn release(state: *mut c_void) {
    drop(Box::from_raw(state.cast::<(Run, Out)>()));
}

fn text(s: &str) -> *const c_char {
    CString::new(s).unwrap().into_raw()
}
fn op(curve: &str, name: &str, note: &str, private: Prepare) -> Op {
    let (curve, name, variant, note) = (text(curve), text(name), text(""), text(note));
    Op { curve, name, variant, note, batch: 1, chain: 1, prepare, run, result, release, private }
}
fn each<T>(pool: &'static [Input], f: impl Fn(&'static Input) -> T) -> Vec<T> {
    pool.iter().map(f).collect()
}

macro_rules! rustcrypto {
    ($c:ident, $name:expr) => {{
        use $c::ecdsa::signature::hazmat::{PrehashSigner, PrehashVerifier};
        use $c::ecdsa::{Signature, SigningKey, VerifyingKey};
        use $c::elliptic_curve::{ops::MulByGeneratorVartime, sec1::ToSec1Point, Generate, Group};
        use $c::{NonZeroScalar, ProjectivePoint, PublicKey, SecretKey};
        fn scalar(v: &Input, s: &[u8]) -> NonZeroScalar {
            SecretKey::from_slice(&s[..v.len]).unwrap().to_nonzero_scalar()
        }
        fn point(v: &Input) -> ProjectivePoint {
            PublicKey::from_sec1_bytes(v.point(&v.p)).unwrap().to_projective()
        }
        fn put(out: &mut Out, r: ProjectivePoint) {
            out.put(&[r.to_affine().to_sec1_point(false).as_bytes()])
        }
        vec![
            op($name, "mul_base", "ProjectivePoint::mul_by_generator, to_affine (feature precomputed-tables)", |pool| {
                let k = each(pool, |v| scalar(v, &v.k));
                Box::new(move |i, out| put(out, ProjectivePoint::mul_by_generator(&k[i])))
            }),
            op($name, "mul", "ProjectivePoint * Scalar, to_affine", |pool| {
                let (k, p) = (each(pool, |v| scalar(v, &v.k)), each(pool, point));
                Box::new(move |i, out| put(out, p[i] * *k[i]))
            }),
            op($name, "ecdh", "PublicKey::from_sec1_bytes, ecdh::diffie_hellman", |pool| {
                let k = each(pool, |v| scalar(v, &v.k));
                Box::new(move |i, out| {
                    let p = PublicKey::from_sec1_bytes(pool[i].point(&pool[i].p)).unwrap();
                    out.put(&[$c::ecdh::diffie_hellman(&k[i], p.as_affine()).raw_secret_bytes()])
                })
            }),
            op($name, "mul2_vt", "mul_by_generator_and_mul_add_vartime, to_affine", |pool| {
                let (a, b, p) = (each(pool, |v| scalar(v, &v.a)), each(pool, |v| scalar(v, &v.b)), each(pool, point));
                Box::new(move |i, out| put(out, ProjectivePoint::mul_by_generator_and_mul_add_vartime(&a[i], &b[i], &p[i])))
            }),
            op($name, "sign", "SigningKey::sign_prehash (nonce by RFC 6979)", |pool| {
                let d = each(pool, |v| SigningKey::from_slice(&v.d[..v.len]).unwrap());
                Box::new(move |i, out| {
                    let sig: Signature = d[i].sign_prehash(pool[i].digest()).unwrap();
                    out.put(&[&sig.to_bytes()])
                })
            }),
            op($name, "verify", "VerifyingKey::verify_prehash; the key holds the point, no table", |pool| {
                let q = each(pool, |v| VerifyingKey::from_sec1_bytes(v.point(&v.q)).unwrap());
                let s = each(pool, |v| Signature::from_slice(v.sig()).unwrap());
                Box::new(move |i, out| out.put(&[&[q[i].verify_prehash(pool[i].digest(), &s[i]).is_ok() as u8]]))
            }),
            op($name, "keygen", "SecretKey::generate (getrandom), public_key", |_| {
                Box::new(|_, out| {
                    let d = SecretKey::generate();
                    out.put(&[&d.to_bytes(), d.public_key().to_sec1_point(false).as_bytes()])
                })
            }),
            op($name, "ecdhe", "EphemeralSecret::generate, public_key, from_sec1_bytes, diffie_hellman", |pool| {
                Box::new(move |i, out| {
                    let k = $c::ecdh::EphemeralSecret::generate();
                    let p = PublicKey::from_sec1_bytes(pool[i].point(&pool[i].p)).unwrap();
                    out.put(&[k.diffie_hellman(&p).raw_secret_bytes(), k.public_key().to_sec1_point(false).as_bytes()])
                })
            }),
        ]
    }};
}

/// ring exposes neither bare multiplications nor the secret of an ECDH key.
/// Its key agreement consumes a freshly generated key, so "ecdh" is not offered
/// on its own; "ecdhe" is key generation and agreement together.
macro_rules! ring {
    ($name:expr, $sign:ident, $verify:ident, $ecdh:ident) => {{
        use ring::{agreement as ka, rand::SystemRandom, signature as sig, signature::EcdsaKeyPair};
        vec![
            op($name, "sign", "EcdsaKeyPair::sign; hashes the 32-byte message; nonce from getrandom and a hash", |pool| {
                let rng = SystemRandom::new();
                let d = each(pool, |v| {
                    EcdsaKeyPair::from_private_key_and_public_key(&sig::$sign, &v.d[..v.len], v.point(&v.q), &rng).unwrap()
                });
                Box::new(move |i, out| out.put(&[d[i].sign(&rng, &pool[i].msg).unwrap().as_ref()]))
            }),
            op($name, "verify", "UnparsedPublicKey::verify; decodes the key and hashes the 32-byte message", |pool| {
                Box::new(move |i, out| {
                    let q = sig::UnparsedPublicKey::new(&sig::$verify, pool[i].point(&pool[i].q));
                    out.put(&[&[q.verify(&pool[i].msg, pool[i].sig()).is_ok() as u8]])
                })
            }),
            op($name, "ecdhe", "EphemeralPrivateKey::generate, compute_public_key, agree_ephemeral", |pool| {
                let rng = SystemRandom::new();
                Box::new(move |i, out| {
                    let k = ka::EphemeralPrivateKey::generate(&ka::$ecdh, &rng).unwrap();
                    let public = k.compute_public_key().unwrap();
                    let p = ka::UnparsedPublicKey::new(&ka::$ecdh, pool[i].point(&pool[i].p));
                    ka::agree_ephemeral(k, &p, |x| out.put(&[x, public.as_ref()])).unwrap()
                })
            }),
        ]
    }};
}

macro_rules! graviola {
    ($c:ident, $name:expr, $curve:ident, $hash:ident) => {{
        use graviola::key_agreement::$c::{PrivateKey, PublicKey, StaticPrivateKey};
        use graviola::signing::ecdsa::{$curve, SigningKey, VerifyingKey};
        vec![
            op($name, "mul_base", "StaticPrivateKey::public_key_uncompressed", |pool| {
                let k = each(pool, |v| StaticPrivateKey::from_bytes(&v.k[..v.len]).unwrap());
                Box::new(move |i, out| out.put(&[&k[i].public_key_uncompressed()]))
            }),
            op($name, "ecdh", "PublicKey::from_x962_uncompressed, diffie_hellman", |pool| {
                let k = each(pool, |v| StaticPrivateKey::from_bytes(&v.k[..v.len]).unwrap());
                Box::new(move |i, out| {
                    let p = PublicKey::from_x962_uncompressed(pool[i].point(&pool[i].p)).unwrap();
                    out.put(&[&k[i].diffie_hellman(&p).unwrap().0])
                })
            }),
            op($name, "sign", "SigningKey::sign; hashes the 32-byte message; nonce by RFC 6979 with randomness", |pool| {
                let d = each(pool, |v| {
                    // ECPrivateKey ::= SEQUENCE { 1, OCTET STRING d }
                    let der = [&[0x30, v.len as u8 + 5, 2, 1, 1, 4, v.len as u8], &v.d[..v.len]].concat();
                    SigningKey::<$curve>::from_sec1_der(&der).unwrap()
                });
                Box::new(move |i, out| {
                    out.len = d[i].sign::<graviola::hashing::$hash>(&[&pool[i].msg], &mut out.bytes).unwrap().len()
                })
            }),
            op($name, "verify", "VerifyingKey::verify; hashes the 32-byte message", |pool| {
                let q = each(pool, |v| VerifyingKey::<$curve>::from_x962_uncompressed(v.point(&v.q)).unwrap());
                Box::new(move |i, out| {
                    out.put(&[&[q[i].verify::<graviola::hashing::$hash>(&[&pool[i].msg], pool[i].sig()).is_ok() as u8]])
                })
            }),
            op($name, "keygen", "StaticPrivateKey::new_random (getrandom), public_key_uncompressed", |_| {
                Box::new(|_, out| {
                    let d = StaticPrivateKey::new_random().unwrap();
                    out.put(&[&d.as_bytes(), &d.public_key_uncompressed()])
                })
            }),
            op($name, "ecdhe", "PrivateKey::new_random, public_key_uncompressed, diffie_hellman", |pool| {
                Box::new(move |i, out| {
                    let k = PrivateKey::new_random().unwrap();
                    let public = k.public_key_uncompressed();
                    let p = PublicKey::from_x962_uncompressed(pool[i].point(&pool[i].p)).unwrap();
                    out.put(&[&k.diffie_hellman(&p).unwrap().0, &public])
                })
            }),
        ]
    }};
}

/// Field multiplication and squaring of fiat-crypto, in chains of 1000.
fn fiat() -> Vec<Op> {
    use fiat_crypto::{p384_64::*, p521_64::*};
    fn le<const N: usize>(be: &[u8]) -> [u8; N] {
        std::array::from_fn(|i| be[N - 1 - i])
    }
    fn p384(pool: &'static [Input], square: bool) -> Run {
        let parse = |be: &[u8]| {
            let mut plain = fiat_p384_non_montgomery_domain_field_element([0; 6]);
            let mut x = fiat_p384_montgomery_domain_field_element([0; 6]);
            fiat_p384_from_bytes(&mut plain.0, &le(be));
            fiat_p384_to_montgomery(&mut x, &plain);
            x
        };
        let xy = each(pool, |v| (parse(&v.x), parse(&v.y)));
        Box::new(move |i, out| {
            let (mut x, y) = xy[i];
            for _ in 0..1000 {
                let t = x;
                if square { fiat_p384_square(&mut x, &t) } else { fiat_p384_mul(&mut x, &t, &y) }
            }
            let (mut plain, mut bytes) = (fiat_p384_non_montgomery_domain_field_element([0; 6]), [0; 48]);
            fiat_p384_from_montgomery(&mut plain, &x);
            fiat_p384_to_bytes(&mut bytes, &plain.0);
            out.put(&[&le::<48>(&bytes)])
        })
    }
    fn p521(pool: &'static [Input], square: bool) -> Run {
        let parse = |be: &[u8]| {
            let mut x = fiat_p521_tight_field_element([0; 9]);
            fiat_p521_from_bytes(&mut x, &le(be));
            x
        };
        let xy = each(pool, |v| (parse(&v.x), fiat_p521_loose_field_element(parse(&v.y).0)));
        Box::new(move |i, out| {
            let (mut x, y) = xy[i];
            for _ in 0..1000 {
                let t = fiat_p521_loose_field_element(x.0);
                if square { fiat_p521_carry_square(&mut x, &t) } else { fiat_p521_carry_mul(&mut x, &t, &y) }
            }
            let mut bytes = [0; 66];
            fiat_p521_to_bytes(&mut bytes, &x);
            out.put(&[&le::<66>(&bytes)])
        })
    }
    let mut ops = vec![
        op("P-384", "fe_mul", "fiat_p384_mul, inlined in the loop", |pool| p384(pool, false)),
        op("P-384", "fe_sqr", "fiat_p384_square, inlined in the loop", |pool| p384(pool, true)),
        op("P-521", "fe_mul", "fiat_p521_carry_mul, inlined in the loop", |pool| p521(pool, false)),
        op("P-521", "fe_sqr", "fiat_p521_carry_square, inlined in the loop", |pool| p521(pool, true)),
    ];
    ops.iter_mut().for_each(|op| op.chain = 1000);
    ops
}

/// # Safety
/// arg is a C string.
#[no_mangle]
pub unsafe extern "C" fn bench_open(arg: *const c_char) -> *const Lib {
    let (name, version, ops) = match CStr::from_ptr(arg).to_bytes() {
        _ if cfg!(p384_backend = "fiat") => {
            ("rustcrypto-fiat", "p384 0.14.0 with p384_backend=fiat", vec![rustcrypto!(p384, "P-384")])
        }
        b"rustcrypto" => (
            "rustcrypto",
            "p256, p384, p521 0.14.0",
            vec![rustcrypto!(p256, "P-256"), rustcrypto!(p384, "P-384"), rustcrypto!(p521, "P-521")],
        ),
        b"ring" => (
            "ring",
            "0.17.14",
            vec![
                ring!("P-256", ECDSA_P256_SHA256_FIXED_SIGNING, ECDSA_P256_SHA256_FIXED, ECDH_P256),
                ring!("P-384", ECDSA_P384_SHA384_FIXED_SIGNING, ECDSA_P384_SHA384_FIXED, ECDH_P384),
            ],
        ),
        b"graviola" => (
            "graviola",
            "0.4.4",
            vec![graviola!(p256, "P-256", P256, Sha256), graviola!(p384, "P-384", P384, Sha384)],
        ),
        b"fiat" => ("fiat-crypto", "0.3.0", vec![fiat()]),
        _ => return std::ptr::null(),
    };
    let ops: &[Op] = ops.into_iter().flatten().collect::<Vec<_>>().leak();
    let version = text(&format!("{version}; release, fat LTO, no target-cpu"));
    Box::leak(Box::new(Lib { abi: 2, name: text(name), version, n_ops: ops.len(), ops: ops.as_ptr() }))
}

//! Looks for secrets on the stack after the calls that clear it.
#![allow(unsafe_code)]
mod common;
use common::SETS;
use mldsa::{PublicKey, Set, SigningKey, Xof, encode, hash, keccak, ring, sample};
use std::hint::black_box;

const DEPTH: usize = 1200 * 1024;

/// The dead part of the stack below this call.
#[inline(never)]
fn dead() -> Vec<u8> {
    let here = 0u8;
    let top = black_box(&here as *const u8 as usize);
    // SAFETY: the thread's stack is larger than DEPTH and was touched by prepare, so each read is of mapped memory.
    (1..DEPTH).rev().map(|i| unsafe { ((top - i) as *const u8).read_volatile() }).collect()
}

/// Whether the bytes occur in the dead part of the stack.
fn left_behind(secret: &[u8]) -> bool {
    dead().windows(secret.len()).any(|w| w == secret)
}

#[inline(never)]
fn prepare() {
    black_box(&mut [0u8; DEPTH + 4096]);
}

fn words(w: &[u32]) -> Vec<u8> {
    w.iter().flat_map(|x| x.to_le_bytes()).collect()
}

#[inline(never)]
fn leaves_a_copy(secret: &[u8]) {
    let mut frame = [0u8; 4096];
    frame[..secret.len()].copy_from_slice(secret);
    black_box(&mut frame);
}

/// Expands a key, keeps it in place and drops it, so that only the copies inside expand can stay.
#[inline(never)]
fn expand_and_drop(set: Set, sk: &[u8]) {
    let key = SigningKey::expand(set, sk);
    assert!(black_box(&key).is_some());
}

/// The bytes of a value before and after it is dropped in place. The kernel reads them, since they include padding.
#[cfg(target_os = "linux")]
fn around_drop<T>(value: T) -> (Vec<u8>, Vec<u8>) {
    use std::os::unix::fs::FileExt;
    let mut place = Box::new(std::mem::MaybeUninit::<T>::zeroed());
    place.write(value);
    let read = |start: *const T| {
        let mut bytes = vec![0; size_of::<T>()];
        let memory = std::fs::File::open("/proc/self/mem").unwrap();
        memory.read_exact_at(&mut bytes, black_box(start) as u64).unwrap();
        bytes
    };
    let before = read(place.as_ptr());
    // SAFETY: the value was written above, and it is dropped once.
    unsafe { place.assume_init_drop() };
    (before, read(place.as_ptr()))
}

#[cfg(target_os = "linux")]
#[test]
fn dropped_values_are_cleared() {
    let work = || {
        let (_, sk) = common::keys(Set::MlDsa87, &[4; 32]);
        let holds = |bytes: &[u8], secret: &[u8]| bytes.windows(secret.len()).any(|w| w == secret);
        let (before, after) = around_drop(SigningKey::expand(Set::MlDsa87, &sk).unwrap());
        assert!(holds(&before, &sk[32..64]) && !holds(&after, &sk[32..64]));
        let parts = encode::sk_decode(Set::MlDsa87, &sk);
        let secrets = [words(&parts.s1[6][..16]), words(&parts.s2[7][..16]), words(&parts.t0[7][..16])];
        let (before, after) = around_drop(parts);
        assert!(secrets.iter().all(|s| holds(&before, s) && !holds(&after, s)));
        let (before, after) = around_drop(Xof::shake256().with(&sk[32..64]));
        assert!(holds(&before, &sk[32..64]) && !holds(&after, &sk[32..64]));
        let first = Xof::shake256().digest32();
        let (before, after) = around_drop(Xof::shake256().finish());
        assert!(holds(&before, &first) && !holds(&after, &first));
    };
    std::thread::Builder::new().stack_size(8 << 20).spawn(work).unwrap().join().unwrap();
}

#[test]
fn no_secret_stays_on_the_stack() {
    let work = || {
        for set in SETS {
            let (pk, sk) = common::keys(set, &[3; 32]);
            let parts = Box::new(encode::sk_decode(set, &sk));
            let (s1, s2, key) = (words(&parts.s1[1][..16]), words(&parts.s2[1][..16]), parts.key.to_vec());
            let mu = hash::mu(&hash::tr(&pk), b"", b"m").unwrap();
            let nonce_seed = Xof::shake256().with(&key).with(&[0; 32]).with(&mu).digest64().to_vec();
            let (mut hat1, mut hat2) = (Box::new(parts.s1[1]), Box::new(parts.s2[1]));
            ring::ntt(&mut hat1);
            ring::ntt(&mut hat2);
            let forms = [words(&hat1[..16]), words(&hat2[..16])];
            let (shape, mut seeds) = ([set.params().k as u8, set.params().l as u8], vec![0; 128]);
            Xof::shake256().with(&[3; 32]).with(&shape).finish().squeeze(&mut seeds);
            assert_eq!(seeds[96..], key);
            let signer = Box::new(SigningKey::expand(set, &sk).unwrap());
            let (mut pk2, mut sk2, mut sig) = (pk.clone(), sk.clone(), vec![0; set.sig_len()]);
            prepare();
            assert!(mldsa::keygen(set, &[3; 32], &mut pk2, &mut sk2));
            assert!(!left_behind(&s1) && !left_behind(&s2) && !left_behind(&key));
            assert!(!left_behind(&seeds[32..96]), "seed of the secret vectors");
            assert!(mldsa::sign(set, &sk, b"", b"m", &[0; 32], &mut sig));
            assert!(!left_behind(&s1), "s1");
            assert!(!left_behind(&key), "key");
            assert!(!left_behind(&nonce_seed), "nonce seed");
            assert!(forms.iter().all(|form| !left_behind(form)), "transforms");
            prepare();
            expand_and_drop(set, &sk);
            assert!(!left_behind(&key) && forms.iter().all(|form| !left_behind(form)), "expand");
            prepare();
            assert!(signer.sign(b"", b"m", &[0; 32], &mut sig));
            assert!(!left_behind(&key) && !left_behind(&nonce_seed));
            assert!(forms.iter().all(|form| !left_behind(form)), "sign under a key");
            // The control: the search finds a copy that a call leaves.
            leaves_a_copy(&nonce_seed);
            assert!(left_behind(&nonce_seed));
        }
    };
    std::thread::Builder::new().stack_size(8 << 20).spawn(work).unwrap().join().unwrap();
}

/// Runs the call below this frame on a cleared stack, and says whether it leaves the bytes behind.
#[inline(never)]
fn leaves(secret: &[u8], call: &mut dyn FnMut()) -> bool {
    prepare();
    call();
    left_behind(secret)
}

/// The calls of ring have no guard of the stack, so they clear their own scratch arrays.
#[test]
fn the_ring_leaves_no_scratch_array() {
    let work = || {
        let set = Set::MlDsa65;
        let (k, l) = (set.params().k, set.params().l);
        let (_, sk) = common::keys(set, &[5; 32]);
        let parts = Box::new(encode::sk_decode(set, &sk));
        let a = Box::new(sample::expand_a(set, &parts.rho));
        let mut hat = Box::new(parts.s1);
        ring::vector_ntt(&mut hat[..], l);
        let mut out = Box::new([[0; 256]; mldsa::MAX_K]);
        let (half, root) = (4190209, 4808194);
        // Before the last layer of ntt, the scratch array holds x and y where the result holds x + z y and x - z y.
        // On an input whose result has equal pairs, y is 0.
        let mut w = Box::new(hat[0]);
        for j in 0..128 {
            w[2 * j + 1] = w[2 * j];
        }
        let pairs: Vec<u32> = (100..116).map(|j| if j % 2 == 0 { w[j] } else { 0 }).collect();
        ring::intt(&mut w);
        assert!(!leaves(&words(&pairs), &mut || ring::ntt(&mut w)), "ntt");
        // Before the last layer of intt, it holds (u + root v) / 2, where 256 times the result holds u and v.
        let s = &parts.s1[0];
        let sums: Vec<u32> = (40..56)
            .map(|j| ring::mul(ring::mul(256, half), ring::add(s[j], ring::mul(root, s[j + 128]))))
            .collect();
        let mut w = Box::new(hat[0]);
        assert!(!leaves(&words(&sums), &mut || ring::intt(&mut w)), "intt");
        let first = words(&hat[0][100..116]);
        assert!(!leaves(&first, &mut || a.times(&parts.s1, &mut out[..])), "times");
        let wide: Vec<u8> = (100..108)
            .flat_map(|j| {
                (0..l).map(|s| a.rows[k - 1][s][j] as u64 * hat[s][j] as u64).sum::<u64>().to_le_bytes()
            })
            .collect();
        assert!(!leaves(&wide, &mut || a.times_ntt(&hat[..], &mut out[..])), "times_ntt");
        assert!(!leaves(&first, &mut || out[0] = ring::multiply(&parts.s1[0], &parts.s2[0])), "left factor");
        assert!(!leaves(&first, &mut || out[0] = ring::multiply(&parts.s2[0], &parts.s1[0])), "right factor");
        // The control: the search finds a copy that a call leaves.
        assert!(leaves(&first, &mut || leaves_a_copy(&first)));
    };
    std::thread::Builder::new().stack_size(8 << 20).spawn(work).unwrap().join().unwrap();
}

/// A threshold signer calls the samplers of secrets with no guard around them.
#[test]
fn the_samplers_leave_no_secret() {
    let work = || {
        for set in SETS {
            let (k, l, rho) = (set.params().k, set.params().l, Box::new([7u8; 64]));
            let mut y = Box::new([[0; 256]; mldsa::MAX_L]);
            let mut s = Box::new(([[0; 256]; mldsa::MAX_L], [[0; 256]; mldsa::MAX_K]));
            sample::expand_mask(set, &rho, 0, &mut y[..]);
            assert!(sample::expand_s(set, &rho, &mut s.0, &mut s.1));
            let (mask, short) = (words(&y[l - 1][100..116]), words(&s.1[k - 1][100..132]));
            let mut call = || deeper(&mut || sample::expand_mask(set, &rho, 0, &mut y[..]));
            assert!(!leaves(&mask, &mut call), "mask");
            let mut call = || deeper(&mut || assert!(sample::expand_s(set, &rho, &mut s.0, &mut s.1)));
            assert!(!leaves(&short, &mut call), "short vectors");
            // The control: the search finds a copy that a call leaves at that depth.
            assert!(leaves(&mask, &mut || deeper(&mut || leaves_a_copy(&mask))));
        }
    };
    std::thread::Builder::new().stack_size(8 << 20).spawn(work).unwrap().join().unwrap();
}

/// One round of Keccak-f[1600], written apart from the crate. It gives the words that the round forms on its way.
fn round(s: &mut [u64; 25], rc: u64) -> Vec<u64> {
    const RHO: [u32; 25] =
        [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];
    let c: Vec<u64> = (0..5).map(|x| s[x] ^ s[x + 5] ^ s[x + 10] ^ s[x + 15] ^ s[x + 20]).collect();
    let d: Vec<u64> = (0..5).map(|x| c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1)).collect();
    let mut words = [&s[..], &c, &d].concat();
    let mut b = [0u64; 25];
    for i in 0..25 {
        words.push(s[i] ^ d[i % 5]);
        b[i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)] = (s[i] ^ d[i % 5]).rotate_left(RHO[i]);
    }
    for i in 0..25 {
        s[i] = b[i] ^ (!b[i / 5 * 5 + (i + 1) % 5] & b[i / 5 * 5 + (i + 2) % 5]);
    }
    s[0] ^= rc;
    words.extend(b);
    words
}

/// The constants of iota, from the shift register of FIPS 202, Algorithm 5.
fn round_constants() -> [u64; 24] {
    let mut register = 1u8;
    [(); 24].map(|_| {
        let mut rc = 0;
        for j in 0..7 {
            rc ^= ((register & 1) as u64) << ((1 << j) - 1);
            register = (register << 1) ^ if register >= 0x80 { 0x71 } else { 0 };
        }
        rc
    })
}

/// Runs the call below a frame of 8 KiB, so that the frame of the search does not overwrite what the call leaves.
#[inline(never)]
fn deeper(call: &mut dyn FnMut()) {
    let pad = [0u8; 8192];
    black_box(&pad);
    call();
    black_box(&pad);
}

/// The rounds spill single words, and a few of them give the input back. So each word of the last two rounds is sought.
#[test]
fn the_permutation_leaves_no_word() {
    let work = || {
        let start: [u64; 25] = std::array::from_fn(|i| 0x0123_4567_89ab_cdef_u64.rotate_left(i as u32));
        let (mut s, mut lanes) = (start, Box::new(start));
        let words: Vec<Vec<u64>> = round_constants().iter().map(|&rc| round(&mut s, rc)).collect();
        keccak::keccak_p(&mut lanes, 24);
        assert_eq!(*lanes, s);
        for word in words[22..].concat() {
            *lanes = start;
            let mut call = || deeper(&mut || keccak::keccak_p(&mut lanes, 24));
            assert!(!leaves(&word.to_le_bytes(), &mut call));
        }
        // The control: the search finds a word that a call leaves at that depth.
        let word = words[23][7].to_le_bytes();
        assert!(leaves(&word, &mut || deeper(&mut || leaves_a_copy(&word))));
    };
    std::thread::Builder::new().stack_size(8 << 20).spawn(work).unwrap().join().unwrap();
}

/// The number of dead bytes, below the first frames, that differ between calls on two messages with their signatures.
/// Both calls read the same buffers, so that no address differs.
fn differing(signed: &[(Vec<u8>, Vec<u8>); 2], call: &dyn Fn(&[u8], &[u8]) -> bool) -> usize {
    let (mut message, mut sig) = signed[0].clone();
    let after = [0, 1].map(|i| {
        message.copy_from_slice(&signed[i].0);
        sig.copy_from_slice(&signed[i].1);
        prepare();
        deeper(&mut || assert!(call(&message, &sig)));
        dead()
    });
    (0..DEPTH - 8192).filter(|&i| after[0][i] != after[1][i]).count()
}

#[test]
fn verifiers_leave_nothing_of_message_and_signature() {
    let work = || {
        for set in SETS {
            let (pk, sk) = common::keys(set, &[6; 32]);
            let signer = Box::new(SigningKey::expand(set, &sk).unwrap());
            let key = Box::new(PublicKey::expand(set, &pk).unwrap());
            let oid = [6, 9, 0x60, 0x86, 0x48, 1, 0x65, 3, 4, 2, 3];
            let signed = |sign: &dyn Fn(&[u8; 64], &mut [u8]) -> bool| {
                [1, 2].map(|n| {
                    let (message, mut sig) = (Xof::shake256().with(&[n]).digest64(), vec![0; set.sig_len()]);
                    assert!(sign(&message, &mut sig));
                    (message.to_vec(), sig)
                })
            };
            let plain = signed(&|m, sig| signer.sign(b"c", m, &[0; 32], sig));
            let hashed = signed(&|m, sig| signer.sign_hashed(b"c", &oid, m, &[0; 32], sig));
            let internal = signed(&|m, sig| signer.sign_mu(&hash::mu_internal(&key.tr, m), &[0; 32], sig));
            let on_mu = signed(&|m, sig| signer.sign_mu(m, &[0; 32], sig));
            let left = [
                differing(&plain, &|m, sig| mldsa::verify(set, &pk, b"c", m, sig)),
                differing(&hashed, &|m, sig| mldsa::verify_hashed(set, &pk, b"c", &oid, m, sig)),
                differing(&internal, &|m, sig| mldsa::verify_internal(set, &pk, m, sig)),
                differing(&plain, &|m, sig| key.verify(b"c", m, sig)),
                differing(&on_mu, &|m, sig| key.verify_mu(m.try_into().unwrap(), sig)),
            ];
            assert_eq!(left, [0; 5]);
            // The control: the comparison sees a copy that a call leaves.
            assert!(differing(&plain, &|m, _| (leaves_a_copy(m), true).1) > 32);
        }
    };
    std::thread::Builder::new().stack_size(8 << 20).spawn(work).unwrap().join().unwrap();
}

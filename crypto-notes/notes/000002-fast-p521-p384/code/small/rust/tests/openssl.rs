//! All operations against OpenSSL's libcrypto, on inputs near the edges. FASTP_ROUNDS and FASTP_SEED make longer runs.
#![cfg(all(target_os = "linux", not(miri)))]
use fastp::*;
use std::ffi::{c_char, c_int, c_void};
use std::ptr::null_mut;

type P = *mut c_void;
extern "C" {
    fn dlopen(name: *const c_char, flags: c_int) -> P;
    fn dlsym(library: P, name: *const c_char) -> P;
}

/// Calls a function of libcrypto, whose arguments are all pointers or integers.
macro_rules! ssl {
    ($name:ident($($a:expr),*) -> $t:ty) => {unsafe {
        let library = dlopen(c"libcrypto.so.3".as_ptr(), 1);
        assert!(!library.is_null(), "no libcrypto.so.3");
        let symbol = dlsym(library, concat!(stringify!($name), "\0").as_ptr().cast());
        assert!(!symbol.is_null(), concat!("no ", stringify!($name)));
        let f: unsafe extern "C" fn($(ssl!(@ $a)),*) -> $t = std::mem::transmute(symbol);
        f($($a as usize),*)
    }};
    (@ $a:expr) => { usize };
}

struct Number(P);
impl Drop for Number {
    fn drop(&mut self) {
        ssl!(BN_free(self.0) -> ())
    }
}

fn number(b: &[u8]) -> Number {
    Number(ssl!(BN_bin2bn(b.as_ptr(), b.len(), 0) -> P))
}

fn bytes<const L: usize>(x: P) -> [u8; L] {
    let mut b = [0; L];
    assert_eq!(ssl!(BN_bn2binpad(x, b.as_mut_ptr(), L) -> c_int), L as c_int);
    b
}

struct Reference<const L: usize> {
    key: P,
    group: P,
    order: P,
    context: P,
}

impl<const L: usize> Reference<L> {
    fn new() -> Self {
        let key = ssl!(EC_KEY_new_by_curve_name(if L == 48 { 715 } else { 716 }) -> P);
        let group = ssl!(EC_KEY_get0_group(key) -> P);
        Reference { key, group, order: ssl!(EC_GROUP_get0_order(group) -> P), context: ssl!(BN_CTX_new() -> P) }
    }

    fn scalar(&self, d: &[u8]) -> Option<Number> {
        Some(number(d)).filter(|d| ssl!(BN_is_zero(d.0) -> c_int) == 0 && ssl!(BN_cmp(d.0, self.order) -> c_int) < 0)
    }

    /// Calls f with the point, if its form and place are right.
    fn with_point<T>(&self, q: &Point<L>, f: impl FnOnce(P) -> T) -> Option<T> {
        let (p, b) = (ssl!(EC_POINT_new(self.group) -> P), [&[4], q.as_ref()].concat());
        let r = (ssl!(EC_POINT_oct2point(self.group, p, b.as_ptr(), b.len(), self.context) -> c_int) == 1).then(|| f(p));
        ssl!(EC_POINT_free(p) -> ());
        r
    }

    /// Returns d·q, or d·G if q is null.
    fn times(&self, d: &[u8], q: P) -> Option<Point<L>> {
        let (d, r, mut b) = (self.scalar(d)?, ssl!(EC_POINT_new(self.group) -> P), [0; 133]);
        let [g, m] = if q.is_null() { [d.0, null_mut()] } else { [null_mut(), d.0] };
        ssl!(EC_POINT_mul(self.group, r, g, q, m, self.context) -> c_int);
        ssl!(EC_POINT_point2oct(self.group, r, 4, b.as_mut_ptr(), 133, self.context) -> usize);
        ssl!(EC_POINT_free(r) -> ());
        b[1..1 + 2 * L].try_into().ok()
    }

    fn sign(&self, d: &[u8], k: &[u8], digest: &[u8]) -> Option<Signature<L>> {
        let (d, r, k) = (self.scalar(d)?, number(&self.times(k, null_mut())?.0[0]), number(k));
        ssl!(BN_nnmod(r.0, r.0, self.order, self.context) -> c_int);
        ssl!(BN_mod_inverse(k.0, k.0, self.order, self.context) -> P);
        ssl!(EC_KEY_set_private_key(self.key, d.0) -> c_int);
        let rs = ssl!(ECDSA_do_sign_ex(digest.as_ptr(), digest.len(), k.0, r.0, self.key) -> P);
        let pair = (!rs.is_null()).then(|| Signature([bytes(r.0), bytes(ssl!(ECDSA_SIG_get0_s(rs) -> P))]));
        ssl!(ECDSA_SIG_free(rs) -> ());
        pair
    }

    fn verify(&self, q: &Point<L>, digest: &[u8], rs: &Signature<L>) -> bool {
        let (pair, [r, s]) = (ssl!(ECDSA_SIG_new() -> P), rs.0.map(|x| std::mem::ManuallyDrop::new(number(&x))));
        ssl!(ECDSA_SIG_set0(pair, r.0, s.0) -> c_int);
        let ok = self.with_point(q, |p| {
            ssl!(EC_KEY_set_public_key(self.key, p) -> c_int);
            ssl!(ECDSA_do_verify(digest.as_ptr(), digest.len(), pair, self.key) -> c_int) == 1
        });
        ssl!(ECDSA_SIG_free(pair) -> ());
        ok == Some(true)
    }
}

fn random(state: &mut u64) -> u64 {
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    (*state ^ *state >> 29).wrapping_mul(0x9e3779b97f4a7c15) >> 32
}

/// Returns random bytes, or runs of zeros and ones, or near with one byte changed.
fn edgy<const L: usize>(state: &mut u64, near: &[u8; L]) -> [u8; L] {
    let (kind, mut run) = (random(state) % 4, 0);
    let mut x = std::array::from_fn(|i| {
        run = if random(state) % 9 == 0 { [0, 255, random(state) as u8][random(state) as usize % 3] } else { run };
        [random(state) as u8, random(state) as u8, run, near[i]][kind as usize]
    });
    if kind == 3 {
        let i = if random(state) % 2 == 0 { L - 1 } else { random(state) as usize % L };
        x[i] = x[i].wrapping_add((random(state) % 5) as u8).wrapping_sub(2);
    }
    x[0] &= if L == 66 && random(state) % 16 != 0 { 1 } else { 255 };
    x
}

fn against<const L: usize>() {
    let setting = |name, default| std::env::var(name).map_or(default, |x| x.parse().unwrap());
    let (o, w, all) = (Reference::<L>::new(), &mut Work::new(), Cpu::detect());
    let (n, mut state) = (bytes::<L>(o.order), setting("FASTP_SEED", 1));
    let cpus = [
        all.only(0),
        all.only(!(Cpu::IFMA | Cpu::AVX2 | Cpu::SVE2)),
        all.only(!Cpu::IFMA).prefer(Cpu::AVX2),
        all.only(!Cpu::TUNED),
        all.only(!Cpu::LANES),
        all.only(31), // no preferences
        all.prefer(!0),
        all,
    ];
    let curves = cpus.map(|cpu| Curve::<L>::new(vec![0; CURVE_WORDS].leak(), w, cpu).unwrap());
    let extras = curves.each_ref().map(|c| c.extend(vec![0; EXTRA_WORDS].leak(), w).unwrap());
    let (mut words, mut more, mut seen) = (vec![0; KEY_WORDS], vec![0; PEER_WORDS], [[0; 2]; 4]);
    for round in 0..setting("FASTP_ROUNDS", 141) as usize {
        let s = &mut state;
        let (d, k, e) = (Secret(edgy(s, &n)), Secret(edgy(s, &n)), [edgy(s, &n), edgy(s, &n), edgy(s, &n)]);
        let (digest, seed) = (&e.as_flattened()[..round % 141], Secret(edgy(s, &[0; 32])));
        let (public, signature) = (o.times(&d.0, null_mut()), o.sign(&d.0, &k.0, digest));
        let (mut q, mut rs) = (public.unwrap_or(Point([n; 2])), signature.unwrap_or(Signature([n; 2])));
        match random(s) % 8 {
            0 => q.0[1] = edgy(s, &q.0[1]),
            1 => rs.0[0] = edgy(s, &rs.0[0]),
            2 => rs.0[1] = edgy(s, &rs.0[1]),
            3 => rs.0.swap(0, 1),
            _ => {}
        }
        let (valid, shared) = (o.verify(&q, digest, &rs), o.with_point(&q, |p| o.times(&k.0, p)).flatten().map(|p| p.0[0]));
        for (count, ok) in seen.iter_mut().zip([public.is_some(), signature.is_some(), valid, shared.is_some()]) {
            count[ok as usize] += 1;
        }
        let product = o.with_point(&q, |p| o.times(&k.0, p)).flatten();
        for (c, e) in curves.iter().zip(&extras) {
            let case = format!("d {:02x?} k {:02x?} digest {digest:02x?} {q:02x?} {rs:02x?}", d.0, k.0);
            assert_eq!(c.public_key(w, &d).ok(), public, "{case}");
            assert_eq!(c.sign(w, &d, &k, digest).ok(), signature, "{case}");
            assert_eq!(c.verify(w, &q, digest, &rs).is_ok(), valid, "{case}");
            assert_eq!(e.verify_even(w, &q, digest, &rs).is_ok(), valid, "{case}");
            let (mut both, mut six) = (Secrets([[1; L]; 2]), [q; 6]);
            assert_eq!(e.multiply(w, &mut both, &k, &q, &seed).ok().map(|_| Point(both.0)), product, "{case}");
            let multiples = &mut six[..[2, 3, 6][round % 3]];
            assert_eq!(
                e.multiples(w, multiples, &q).and_then(|_| e.verify_multiples(w, multiples, digest, &rs)).is_ok(),
                valid,
                "{case}"
            );
            let (ds, ks) = (Secrets([d.0; 8]), Secrets([k.0; 8]));
            let (mut out, fits) = ([[[1; L]; 2]; 8], digest.len() <= 65);
            assert_eq!(e.public_keys8(w, &mut out, &ds).is_ok(), public.is_some(), "{case}");
            assert_eq!(out, [public.map_or([[0; L]; 2], |q| q.0); 8], "{case}");
            let want = signature.filter(|_| fits);
            assert_eq!(e.sign8(w, &mut out, &ds, &ks, &digest.repeat(8)).is_ok(), want.is_some(), "{case}");
            assert_eq!(out, [want.map_or([[0; L]; 2], |rs| rs.0); 8], "{case}");
            let key = c.prepare_key(w, &mut words, &q);
            assert_eq!(key.is_ok_and(|key| c.verify_prepared(w, &key, digest, &rs).is_ok()), valid, "{case}");
            let [mut x, mut y] = [Secret([1; L]), Secret::zero()];
            assert_eq!(c.ecdh(w, &mut x, &k, &q, &seed).ok().map(|_| x.0), shared, "{case}");
            let r = c.prepare_peer(w, &mut more, &q, &seed).and_then(|peer| c.ecdh_prepared(w, &mut y, &k, &peer));
            assert!(r.is_ok() == shared.is_some() && x.0 == y.0 && x.0 == shared.unwrap_or([0; L]), "{case}");
        }
    }
    assert!(seen.as_flattened().iter().all(|&n| n > 5), "refused and taken: {seen:?}");
}

#[test]
#[ignore = "needs libcrypto.so.3: make check-rust"]
fn p384() {
    against::<48>()
}

#[test]
#[ignore = "needs libcrypto.so.3: make check-rust"]
fn p521() {
    against::<66>()
}

//! One lasting flip in a constant of the program, after loading. With ext::K1 = 0 inverses in the extension field are 0, the
//! opened values are tied to no committed row, and a zero witness proves any ciphertext. The attacker has the public key only.
//! The tests need a build that keeps K1 in memory. For the key: cargo test --release -p sylvanite --test flip_in_constant -- --ignored
#![cfg(target_os = "linux")]
mod common;
use common::Rng;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use sylvanite::{B192, P192T, Server, Suite, V192, V192T};
use sylvanite_core::params::FP_BYTES;
use sylvanite_core::{api, ext::K, keygen, linalg::*, nizk::*, nizk_a::*, nizk_decs::*, nizk_vec::*, ntt::roots, pack::*};
use sylvanite_core::{params_ctx::Ctx, phash::*, server, wire::*, xof::Digest};

unsafe extern "C" {
    fn mprotect(at: usize, len: usize, prot: i32) -> i32;
    fn fork() -> i32;
    fn waitpid(pid: i32, status: *mut i32, options: i32) -> i32;
    fn alarm(seconds: u32) -> u32;
    fn _exit(code: i32) -> !;
}

fn element(v: &[u64]) -> K {
    let mut k = [0; 8];
    k[..v.len()].copy_from_slice(v);
    k
}

/// Power and inverse that do not read K1, since the attacker's machine has no fault.
fn power(cx: &Ctx, a: &K, mut n: u64) -> K {
    let (z, x, mut b) = (&cx.rg.zq, &cx.pa.ext, *a);
    let mut r = element(&[std::hint::black_box(1)]);
    while n > 0 {
        if n & 1 == 1 {
            r = x.kmul(z, &r, &b);
        }
        (b, n) = (x.kmul(z, &b, &b), n >> 1);
    }
    r
}

fn inverse(cx: &Ctx, a: &K) -> K {
    let (z, x) = (&cx.rg.zq, &cx.pa.ext);
    let u = power(cx, a, z.q - 1);
    let s = (1..x.e).fold(power(cx, a, 0), |s, _| power(cx, &x.kmul(z, &s, &u), z.q));
    x.kmul(z, &s, &power(cx, a, z.q - 2))
}

struct Forger {
    cx: Ctx,
    key: keygen::Key,
    rows: Vec<Vec<u64>>,
    tree: Vec<Digest>,
}

impl Forger {
    fn new(id: u8, pk: &[u8]) -> Self {
        let cx = *api::context(id).unwrap();
        let (key, p) = (keygen::validate(&cx, pk).ok().unwrap(), &cx.pa);
        let rows = vec![vec![0; p.decs.d1]; p.m + 2 * p.e + p.decs.eta];
        let tree = commit(&cx.rg.zq, &p.decs, &roots(&cx.rg.zq, p.decs.logn as usize, p.decs.psi), &rows);
        Forger { cx, key, rows, tree }
    }

    /// A request for the compressed ciphertext (cu, cv): a zero witness, and one entry of V that meets the last round of the sumcheck.
    fn request(&self, cu: &[u64], cv: &[u64]) -> Vec<u8> {
        let (cx, key) = (&self.cx, &self.key);
        let (z, p, t, d) = (&cx.rg.zq, &cx.pa, &cx.rg.ntt, &cx.pa.decs);
        let ct = put_ct(cx, cu, cv);
        let (u, v) = (decompress_vec(z, cu, cx.s.du as u32), decompress_vec(z, cv, cx.s.dv as u32));
        let tw = tweak(cx, &key.kid, b"").ok().unwrap();
        let st = Stmt { x0: pointwise(z, &tw.hh, &cx.tinv), x1: vscale(z, &cx.tinv, z.q - 1), ct: offsets(z, t, p, &cx.th, &u, &v) };
        let mut out = self.tree[1].to_vec();
        let mut h = absorb_root(d, &statement(cx, &key.kid, b"", &tw, &ct), &out);
        let mut send = |round, h: &Digest, words: Vec<u64>| {
            out.extend(&words);
            absorb(d, round, h, &words)
        };
        let h2 = send(0, &h, packed(z.bits, &vec![0; d.eta * d.d1]));
        let mut zw = packed(p.p1.zb, &vec![1 << (p.p1.zb - 1); p.p1.rows]);
        pack(p.p2.zb, &vec![1 << (p.p2.zb - 1); p.p2.rows], &mut zw);
        h = send(1, &h2, zw);
        let gam = batching(z, p, &h).unwrap();
        let g = pull_back(z, p, &expand_r(d, &h2, 0, &p.p1), &expand_r(d, &h2, 1, &p.p2), &gam);
        let a = form(z, t, p, &key.mx, &st, &g, &gam);
        let mut c = element(&target(z, p, &st.ct, &g, &gam, &vec![0; p.p1.rows + p.p2.rows]));
        let mut rs = vec![];
        for j in 0..p.mu as usize {
            h = send(2 + j, &h, packed(z.bits, &vec![0; 2 * p.e]));
            let r = challenge(z, p, 3 + j, &h).unwrap();
            c = p.ext.kmul(z, &c, &element(&r));
            rs.push(r);
        }
        let (es, j) = (picks(&eq_table(z, p, &rs), &slots(p.mu, p.m)), p.k - 1);
        let mut m = [0; 8];
        for i in 0..p.m {
            let x = p.ext.kmul(z, &element(&column(&es, i)), &element(&column(&a, i * p.k + j)));
            (0..p.e).for_each(|l| m[l] = z.add(m[l], x[l]));
        }
        let w = p.ext.kmul(z, &c, &inverse(cx, &m));
        let mut vv = vec![0; p.e * d.d1];
        (0..p.e).for_each(|l| vv[l * d.d1 + j] = w[l]);
        h = send(2 + p.mu as usize, &h, packed(z.bits, &vv));
        let mut request = ct;
        words_to_bytes(&finish(z, d, &h, &self.rows, &self.tree, out).unwrap(), &mut request);
        request
    }

    fn lengths(&self) -> (usize, usize) {
        (self.cx.s.cts * self.cx.len_n(), self.cx.s.cts * self.cx.len_m())
    }
}

unsafe fn flip(at: usize) {
    unsafe {
        mprotect(at & !4095, 4096, 7);
        (at as *mut u8).write_volatile((at as *const u8).read_volatile() ^ 1);
        mprotect(at & !4095, 4096, 5);
    }
}

/// The address of a read-only word 1 whose flip makes `passes` true. Each candidate is tried in a child process.
fn find(passes: impl Fn() -> bool) -> Option<usize> {
    let (maps, exe) = (std::fs::read_to_string("/proc/self/maps").unwrap(), std::env::current_exe().unwrap());
    let parts = maps.lines().filter(|l| (l.contains(" r--p ") || l.contains(" r-xp ")) && l.ends_with(exe.to_str().unwrap())).map(|l| {
        let (a, b) = l.split(' ').next().unwrap().split_once('-').unwrap();
        (usize::from_str_radix(a, 16).unwrap(), usize::from_str_radix(b, 16).unwrap())
    });
    let word = |at: usize| unsafe { (at as *const u64).read_volatile() };
    parts.flat_map(|(a, b)| (a..b - 8).step_by(8)).filter(|&at| word(at) == 1 && word(at + 8) == 0).find(|&at| unsafe {
        let child = fork();
        if child == 0 {
            alarm(5);
            flip(at);
            _exit(!passes() as i32);
        }
        let mut status = 1;
        waitpid(child, &mut status, 0);
        status == 0
    })
}

/// The server after the flip, and the address for undoing it.
fn faulty<S: Suite>() -> (Server<S>, Forger, usize) {
    let (srv, pk) = Server::<S>::generate(&mut Rng::new(1)).unwrap();
    let forger = Forger::new(S::ID, &pk);
    let (nu, nv) = forger.lengths();
    let junk = forger.request(&(0..nu as u64).map(|i| i * 7919 % 4096).collect::<Vec<_>>(), &vec![5; nv]);
    assert!(srv.blind_evaluate(&junk, b"").is_err());
    let at = find(|| srv.blind_evaluate(&junk, b"").is_ok()).expect("this build does not keep the constant in memory");
    unsafe { flip(at) };
    assert!(srv.blind_evaluate(&junk, b"").is_ok() && !srv.faulted());
    (srv, forger, at)
}

#[test]
fn forged_requests_pass() {
    unsafe {
        flip(faulty::<P192T>().2);
        flip(faulty::<V192>().2);
        flip(faulty::<V192T>().2);
        flip(faulty::<B192>().2);
    }
}

/// With one entry in u and one in v, a reply shows whether the first slot rounds to zero. A binary search on v gives t S, coefficient by coefficient.
#[test]
#[ignore = "about 24,000 requests"]
fn the_replies_give_the_key() {
    let (srv, forger, at) = faulty::<V192>();
    let (cx, (nu, nv)) = (&forger.cx, forger.lengths());
    let (z, s, ku, range) = (&cx.rg.zq, &cx.s, 1u64 << (cx.s.du - cx.s.dv + 1), 110);
    let value = |x: u64, bits: usize| decompress_vec(z, &[x], bits as u32)[0] as f64;
    let t: Vec<f64> = s.t[..s.d].iter().map(|&x| x as f64).collect();
    let middle = ((1u64 << s.dv) as f64 / (2.0 * t[0])) as u64;
    let (requests, next, secret) = (AtomicUsize::new(0), AtomicUsize::new(0), Mutex::new(vec![0i64; s.n * s.deg]));
    let work = || while let Some(job) = Some(next.fetch_add(1, SeqCst)).filter(|&j| j < s.n * s.s) {
        let (i, c) = (job / s.s, job % s.s);
        let edge = |j: usize| {
            let (mut lo, mut hi) = (middle - range, middle + range);
            while hi - lo > 1 {
                let (mut cu, mut cv) = (vec![0; nu], vec![0; nv]);
                (cu[i * s.deg + c], cv[s.s * j]) = (ku, (lo + hi) / 2);
                let y = srv.blind_evaluate(&forger.request(&cu, &cv), b"").unwrap();
                requests.fetch_add(1, SeqCst);
                if y[..FP_BYTES].iter().any(|&x| x != 0) { hi = (lo + hi) / 2 } else { lo = (lo + hi) / 2 }
            }
            (t[0] * (value(lo, s.dv) + value(hi, s.dv)) / 2.0 - z.q as f64 / 2.0) / value(ku, s.du)
        };
        let b: Vec<f64> = (0..s.d).map(edge).collect();
        // Divide by t, whose constant term dominates.
        let mut x = vec![0.0; s.d];
        for j in (0..60).flat_map(|_| 0..s.d) {
            x[j] = (b[j] - (1..s.d).map(|k| if k <= j { t[k] * x[j - k] } else { -t[k] * x[j + s.d - k] }).sum::<f64>()) / t[0];
        }
        for (j, v) in x.iter().map(|v| v.round() as i64).enumerate() {
            let (place, sign) = if s.s * j >= c { (s.s * j - c, 1) } else { (s.deg - c, -1) };
            secret.lock().unwrap()[i * s.deg + place] = sign * v;
        }
    };
    std::thread::scope(|sc| (0..std::thread::available_parallelism().unwrap().get()).for_each(|_| _ = sc.spawn(work)));
    assert!(!srv.faulted());
    unsafe { flip(at) };
    // The first column of S decrypts the first column of the public key.
    let mut st = to_ntt(&cx.rg, &secret.into_inner().unwrap());
    st.resize(s.m * s.n * s.deg, 0);
    let first = |x: &[u64], rows, len| {
        let mut x: Vec<u64> = (0..rows).flat_map(|i| x[i * s.tau * s.m * s.deg..][..s.deg].to_vec()).collect();
        cx.rg.intt_vec(&mut x);
        x.resize(len, 0);
        x
    };
    let k = server::decrypt(cx, &st, &first(&forger.key.body.u, s.n, nu), &first(&forger.key.body.v, s.m, nv))[0];
    println!("{} requests", requests.into_inner());
    assert_eq!(cx.fc.eq(&k, &server::load_ek(cx, &srv.evaluation_key()).ok().unwrap().k[0]), 1);
}

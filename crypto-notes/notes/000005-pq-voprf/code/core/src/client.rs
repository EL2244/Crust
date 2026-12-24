//! The client: Blind and Finalize (SPEC.md 9.4, 9.6).

use crate::erase;
use crate::params_ctx::{Ctx, Error, F};
use crate::keygen::Key;
use crate::linalg::{from_slots, to_ntt};
use crate::nizk::client_prove;
use crate::pack::{bytes_to_words, compress_vec, decompress_vec, words_to_bytes};
use crate::params::{Ladder, FP_BYTES, MAX_BLIND_ATTEMPTS, MAX_INPUT_LEN, MODE_BATCH};
use crate::phash::{check, coins, gaussians, output, point, statement, tweak, Tweak};
use crate::sample::{bits, coset, coset_words, shuffle};
use crate::tags::{tag, BLIND_HEDGE, BLIND_SEED, X_BETA, X_E, X_R, X_SLOTS, X_W, X_Y};
use crate::transcript::Transcript;
use crate::wire::{digest_at, digest_eq, get_fps, put_ct, put_fps, response_len};
use crate::xof::{hash, Digest};
use alloc::vec::Vec;
use sylvanite_ct::{barrier64, public64, public_slice};

/// What the client keeps between Blind and Finalize. src[j] = n_main marks a dummy slot.
pub struct State {
    pub kid: Digest,
    pub info: Vec<u8>,
    pub inputs: Vec<Vec<u8>>,
    pub src: Vec<u32>,
    pub blind: Vec<F>,
    pub ct: Vec<u8>,
}

/// 0, 1, .., n - 1.
fn main_sources(n: usize) -> Vec<u32> {
    let mut out = Vec::new();
    let mut j = 0;
    while j < n {
        out.push(j as u32);
        j += 1;
    }
    out
}

/// Entry i is i / reps, or n if that is larger.
fn copies(n: usize, reps: usize, len: usize) -> Vec<u32> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < len {
        let c = i / reps;
        out.push(if c < n { c } else { n } as u32);
        i += 1;
    }
    out
}

/// Appends 1 - b for each bit b.
fn push_flipped(b: &[u64], out: &mut Vec<u32>) {
    let mut i = 0;
    while i < b.len() {
        out.push((1 - b[i]) as u32);
        i += 1;
    }
}

/// Step 1: which input each slot evaluates.
pub fn sources(cx: &Ctx, sigma: &Digest) -> Vec<u32> {
    let n = cx.s.slots - cx.s.n_main;
    let mut src = main_sources(cx.s.n_main);
    if cx.s.mode == MODE_BATCH {
        let mut v = copies(cx.s.n_main, cx.s.reps, n);
        shuffle(&coins(cx, X_SLOTS, sigma, 0, n), &mut v);
        src.extend_from_slice(&v);
    } else {
        let mut b = alloc::vec![0u64; n];
        bits(&coins(cx, X_SLOTS, sigma, 0, (n + 63) / 64), &mut b);
        push_flipped(&b, &mut src);
    }
    src
}

/// 1 if a = b, else 0.
fn same(a: u32, b: u32) -> u64 {
    barrier64(((a ^ b) as u64).wrapping_sub(1) >> 63)
}

/// x[i] if i < x.len(), else other; i is secret.
fn pick(cx: &Ctx, x: &[F], i: u32, other: &F) -> F {
    let mut r = *other;
    let mut j = 0;
    while j < x.len() {
        r = cx.fc.select(same(i, j as u32), &x[j], &r);
        j += 1;
    }
    r
}

/// n Gaussian samples for each ciphertext, each from its own stream.
pub fn gaussian_blocks(cx: &Ctx, lad: &Ladder, kind: u8, sigma: &Digest, n: usize) -> Vec<i64> {
    let mut out = Vec::new();
    let mut g = 0;
    while g < cx.s.cts {
        out.extend_from_slice(&gaussians(cx, lad, kind, sigma, g as u64, n));
        g += 1;
    }
    out
}

/// 1 if some entry is zero, else 0.
fn any_zero(cx: &Ctx, x: &[F]) -> u64 {
    let mut r = 0;
    let mut j = 0;
    while j < x.len() {
        r |= cx.fc.is_zero(&x[j]);
        j += 1;
    }
    r
}

/// Step 2: mu and blind, from the inverses of the points.
fn multipliers(cx: &Ctx, xinv: &[F], src: &[u32], gamma: &[F]) -> (Vec<F>, Vec<F>) {
    let mut mu = Vec::new();
    let mut bl = Vec::new();
    let mut j = 0;
    while j < src.len() {
        let x = cx.fc.mul(&gamma[j], &pick(cx, xinv, src[j], &cx.fc.zero()));
        mu.push(x);
        bl.push(cx.fc.select(same(src[j], xinv.len() as u32), &gamma[j], &x));
        j += 1;
    }
    (mu, bl)
}

fn scaled(cx: &Ctx, h: &F, x: &[F]) -> Vec<F> {
    let mut out = Vec::new();
    let mut j = 0;
    while j < x.len() {
        out.push(cx.fc.mul(h, &x[j]));
        j += 1;
    }
    out
}

/// Frac of every entry, one after another.
fn fractions(cx: &Ctx, mu: &[F]) -> Vec<u128> {
    let mut c = Vec::new();
    let mut j = 0;
    while j < mu.len() {
        c.extend_from_slice(&cx.sl.centre(&cx.fc, &mu[j]));
        j += 1;
    }
    c
}

/// t k_j + Lift(mu_j) for each of the n slots, one after another; c = fractions(mu).
fn coset_points(cx: &Ctx, c: &[u128], k: &[i64], n: usize) -> Vec<i64> {
    let d = cx.s.d;
    let mut out = Vec::new();
    let mut j = 0;
    while j < n {
        out.extend_from_slice(&cx.sl.lift_with(&c[j * d..(j + 1) * d], &k[j * d..(j + 1) * d]));
        j += 1;
    }
    out
}

/// Step 3 for one block: m ring elements whose slots hold mu.
fn beta_block(cx: &Ctx, sigma: &Digest, sid: u64, mu: &[F]) -> Vec<i64> {
    let s = &cx.s;
    let c = fractions(cx, mu);
    let steps = &s.lad_beta.steps[0..s.lad_beta.len];
    let w = coins(cx, X_BETA, sigma, sid, coset_words(steps, c.len()));
    let mut k = alloc::vec![0i64; c.len()];
    coset(steps, s.kappa_beta, &c, &w, &mut k);
    from_slots(s.deg, s.s, s.d, &coset_points(cx, &c, &k, mu.len()))
}

/// Step 3: beta_0, .., beta_(G-1).
fn betas(cx: &Ctx, sigma: &Digest, h: &F, mu: &[F]) -> Vec<i64> {
    let per = cx.slots_per_ct();
    let mut out = Vec::new();
    let mut g = 0;
    while g < cx.s.cts {
        let x = &mu[g * per..(g + 1) * per];
        let sid = (g * cx.s.tau) as u64;
        out.extend_from_slice(&beta_block(cx, sigma, sid, x));
        if cx.s.tau == 2 {
            out.extend_from_slice(&beta_block(cx, sigma, sid + 1, &scaled(cx, h, x)));
        }
        g += 1;
    }
    out
}

/// Compress(A^T r + U beta + e) for one ciphertext; r and beta on values.
fn encrypt_u(cx: &Ctx, key: &Key, r: &[u64], beta: &[u64], e: &[i64]) -> Vec<u64> {
    let rg = &cx.rg;
    let n = cx.s.n;
    let mut x = rg.matvec_t(&key.a, n, n, r);
    rg.zq.vadd(&mut x, &rg.matvec(&key.body.u, n, cx.s.tau * cx.s.m, beta));
    rg.intt_vec(&mut x);
    rg.zq.vadd(&mut x, &rg.zq.vfrom_i64(e));
    compress_vec(&rg.zq, &x, cx.s.du as u32)
}

/// Compress(B^T r + V beta + t^-1 w) for one ciphertext; r and beta on values.
fn encrypt_v(cx: &Ctx, key: &Key, r: &[u64], beta: &[u64], w: &[i64]) -> Vec<u64> {
    let rg = &cx.rg;
    let m = cx.s.m;
    let mut x = rg.matvec_t(&key.body.b, cx.s.n, m, r);
    rg.zq.vadd(&mut x, &rg.matvec(&key.body.v, m, cx.s.tau * m, beta));
    rg.zq.vadd(&mut x, &rg.scale(&cx.tinv, &to_ntt(rg, w)));
    rg.intt_vec(&mut x);
    compress_vec(&rg.zq, &x, cx.s.dv as u32)
}

/// Step 4: cu and cv before packing.
fn encrypt(cx: &Ctx, key: &Key, r: &[u64], beta: &[u64], e: &[i64], w: &[i64]) -> (Vec<u64>, Vec<u64>) {
    let ln = cx.len_n();
    let lm = cx.len_m();
    let lb = cx.len_beta();
    let mut cu = Vec::new();
    let mut cv = Vec::new();
    let mut g = 0;
    while g < cx.s.cts {
        let rr = &r[g * ln..(g + 1) * ln];
        let bb = &beta[g * lb..(g + 1) * lb];
        cu.extend_from_slice(&encrypt_u(cx, key, rr, bb, &e[g * ln..(g + 1) * ln]));
        cv.extend_from_slice(&encrypt_v(cx, key, rr, bb, &w[g * lm..(g + 1) * lm]));
        g += 1;
    }
    (cu, cv)
}

/// The result of one attempt.
pub struct Attempt {
    pub src: Vec<u32>,
    pub blind: Vec<F>,
    pub ct: Vec<u8>,
    pub proof: Vec<u64>,
}

pub fn attempt(cx: &Ctx, key: &Key, info: &[u8], tw: &Tweak, xinv: &[F], sigma: &Digest) -> Option<Attempt> {
    let s = &cx.s;
    let rg = &cx.rg;
    let src = sources(cx, sigma);
    let w = gaussian_blocks(cx, &s.lad_w, X_W, sigma, cx.len_m());
    let gamma = cx.slots(&w);
    // A restart decision.
    if public64(any_zero(cx, &gamma)) == 1 {
        return None;
    }
    let (mu, bl) = multipliers(cx, xinv, &src, &gamma);
    let beta = betas(cx, sigma, &tw.h, &mu);
    let r = gaussian_blocks(cx, &s.lad_r, X_R, sigma, cx.len_n());
    let e = gaussian_blocks(cx, &s.lad_r, X_E, sigma, cx.len_n());
    let (cu, cv) = encrypt(cx, key, &to_ntt(rg, &r), &to_ntt(rg, &beta), &e, &w);
    // The ciphertext is sent, or discarded with the attempt.
    public_slice(&cu);
    public_slice(&cv);
    let ct = put_ct(cx, &cu, &cv);
    let u = decompress_vec(&rg.zq, &cu, s.du as u32);
    let v = decompress_vec(&rg.zq, &cv, s.dv as u32);
    let mut wit = rg.zq.vfrom_i64(&r);
    wit.extend_from_slice(&rg.zq.vfrom_i64(&beta));
    let mut y = rg.zq.vfrom_i64(&gaussians(cx, &s.lad_y1, X_Y, sigma, 0, s.j1));
    y.extend_from_slice(&rg.zq.vfrom_i64(&gaussians(cx, &s.lad_y2, X_Y, sigma, 1, s.j2)));
    let h0 = statement(cx, &key.kid, info, tw, &ct);
    let pf = client_prove(
        &rg.zq, &rg.ntt, &cx.pa, &key.mx, &cx.th, &cx.tinv, &tw.hh, &h0, &u, &v, &wit, &y, s.b_sq, s.w_sq, sigma,
    );
    let Some(proof) = pf else { return None };
    Some(Attempt { src, blind: bl, ct, proof })
}

/// The inverses of the points x(input).
pub fn inverse_points(cx: &Ctx, kid: &Digest, info: &[u8], inputs: &[Vec<u8>]) -> Option<Vec<F>> {
    let mut out = Vec::new();
    let mut ok = true;
    let mut i = 0;
    while i < inputs.len() {
        match point(cx, kid, info, &inputs[i]) {
            Ok(x) => {
                out.push(cx.fc.inv(&x));
                i += 1;
            }
            Err(_) => {
                ok = false;
                i = inputs.len();
            }
        }
    }
    if ok { Some(out) } else { None }
}

pub fn hedge(cx: &Ctx, rnd: &Digest, kid: &Digest, info: &[u8], inputs: &[Vec<u8>]) -> Digest {
    let mut t = Transcript::new(tag(cx.s.id, BLIND_HEDGE, 0));
    t.field_digest(rnd);
    t.field_digest(kid);
    t.field(info);
    let mut i = 0;
    while i < inputs.len() {
        t.field(&inputs[i]);
        i += 1;
    }
    t.digest()
}

fn attempts(cx: &Ctx, key: &Key, info: &[u8], tw: &Tweak, xinv: &[F], seed: &Digest) -> Option<Attempt> {
    let mut r = None;
    let mut a = 0;
    while a < MAX_BLIND_ATTEMPTS {
        match attempt(cx, key, info, tw, xinv, &hash(tag(cx.s.id, BLIND_SEED, a), seed)) {
            Some(x) => {
                r = Some(x);
                a = MAX_BLIND_ATTEMPTS;
            }
            None => a += 1,
        }
    }
    r
}

/// Erases the inputs and returns the error.
fn refuse(mut inputs: Vec<Vec<u8>>, e: Error) -> Result<(Vec<u8>, State), Error> {
    erase::strings(&mut inputs);
    Err(e)
}

/// Whether no input is too long.
pub fn all_short(inputs: &[Vec<u8>]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < inputs.len() {
        ok &= inputs[i].len() < MAX_INPUT_LEN;
        i += 1;
    }
    ok
}

/// Blind: the request and the state. rnd must be fresh and uniform.
pub fn blind(cx: &Ctx, key: &Key, info: &[u8], inputs: Vec<Vec<u8>>, rnd: &Digest) -> Result<(Vec<u8>, State), Error> {
    if inputs.len() != cx.s.n_main || !all_short(&inputs) {
        return refuse(inputs, Error::InvalidInput);
    }
    let Ok(tw) = tweak(cx, &key.kid, info) else { return refuse(inputs, Error::InvalidInput) };
    let Some(xinv) = inverse_points(cx, &key.kid, info, &inputs) else { return refuse(inputs, Error::InvalidInput) };
    let seed = hedge(cx, rnd, &key.kid, info, &inputs);
    let Some(x) = attempts(cx, key, info, &tw, &xinv, &seed) else { return refuse(inputs, Error::Blind) };
    let mut req = x.ct.clone();
    words_to_bytes(&x.proof, &mut req);
    Ok((req, State { kid: key.kid, info: info.to_vec(), inputs, src: x.src, blind: x.blind, ct: x.ct }))
}

/// 1 if y^l = 1 for every entry, else 0.
fn all_in_image(cx: &Ctx, y: &[F]) -> u64 {
    let w = cx.order_all(y);
    let mut ok = 1;
    let mut i = 0;
    while i < w.len() {
        ok &= cx.fc.eq(&w[i], &cx.fc.one);
        i += 1;
    }
    ok
}

/// a_i b_i for i < a.len().
fn products(cx: &Ctx, a: &[F], b: &[F]) -> Vec<F> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < a.len() {
        out.push(cx.fc.mul(&a[i], &b[i]));
        i += 1;
    }
    out
}

/// y_i / chi(bl_i).
fn unblind(cx: &Ctx, y: &[F], bl: &[F]) -> Vec<F> {
    products(cx, y, &cx.inv_image_all(&cx.chi_all(&bl[0..y.len()])))
}

/// F_(src[j]), or 1 in a dummy slot.
fn selected(cx: &Ctx, f: &[F], src: &[u32]) -> Vec<F> {
    let mut out = Vec::new();
    let mut j = 0;
    while j < src.len() {
        out.push(pick(cx, f, src[j], &cx.fc.one));
        j += 1;
    }
    out
}

/// Appends the chunk values that an honest server hashes.
fn expected(cx: &Ctx, bl: &[F], sel: &[F], out: &mut Vec<u8>) {
    put_fps(cx, &products(cx, &cx.chi_all(&cx.folds(bl)), &cx.folds(sel)), out);
}

/// Whether the check hash at the end of resp is right.
fn check_ok(cx: &Ctx, st: &State, f: &[F], resp: &[u8]) -> bool {
    let ny = cx.s.n_main * FP_BYTES;
    let mut yz = resp[0..ny].to_vec();
    expected(cx, &st.blind, &selected(cx, f, &st.src), &mut yz);
    let Some(hc) = bytes_to_words(&resp[ny..resp.len()]) else { return false };
    digest_eq(&check(cx, &st.kid, &st.info, &st.ct, &yz), &digest_at(&hc))
}

fn outputs(cx: &Ctx, st: &State, f: &[F]) -> Vec<Digest> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < f.len() {
        out.push(output(cx, &st.kid, &st.info, &st.inputs[i], &f[i]));
        i += 1;
    }
    out
}

/// Finalize: one output per input.
pub fn finalize(cx: &Ctx, st: &State, resp: &[u8]) -> Result<Vec<Digest>, Error> {
    if resp.len() != response_len(cx) {
        return Err(Error::Verify);
    }
    let Some(y) = get_fps(cx, resp, cx.s.n_main) else { return Err(Error::Verify) };
    if all_in_image(cx, &y) == 0 {
        return Err(Error::Verify);
    }
    let f = unblind(cx, &y, &st.blind);
    if cx.s.slots > cx.s.n_main && !check_ok(cx, st, &f, resp) {
        return Err(Error::Verify);
    }
    Ok(outputs(cx, st, &f))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::params::HW;
    use crate::suites::{B192, P192T};

    /// P192T or B192 with small proofs; a key without its proof.
    fn setting(mut s: crate::params::Suite) -> (Ctx, Key) {
        (s.client.log_d, s.client.grind) = (10, 2);
        let cx = Ctx::new(&s);
        let d = crate::keygen::draw(&cx, &[1; HW]).unwrap();
        let key = crate::keygen::expand_key(&cx, &[2; HW], d.a, d.body);
        (cx, key)
    }

    #[test]
    fn indices_are_not_truncated() {
        assert_eq!(main_sources(300), (0..300).collect::<Vec<u32>>());
        assert_eq!(copies(300, 2, 604)[596..], [298, 298, 299, 299, 300, 300, 300, 300]);
        assert_eq!([same(5, 5), same(5, 4), same(0, 256), same(0, u32::MAX)], [1, 0, 0, 0]);
        let cx = Ctx::new(&P192T);
        let x: Vec<F> = (0..300).map(|i| cx.fc.from_wide(&[i])).collect();
        assert_eq!(cx.fc.eq(&pick(&cx, &x, 3, &cx.fc.zero()), &x[3]), 1);
        // Source 44 is an input; 300 marks a dummy.
        let (_, blind) = multipliers(&cx, &x, &[44, 300], &[x[2], x[2]]);
        assert_eq!([cx.fc.eq(&blind[0], &x[88]), cx.fc.eq(&blind[1], &x[2])], [1, 1]);
    }

    #[test]
    fn tests_on_lists_read_every_entry() {
        let cx = Ctx::new(&P192T);
        let (one, two) = (cx.fc.one, cx.fc.from_wide(&[2]));
        assert_eq!((any_zero(&cx, &[two; 4]), all_in_image(&cx, &[one; 4])), (0, 1));
        for i in 0..4 {
            let (mut x, mut y) = ([two; 4], [one; 4]);
            (x[i], y[i]) = (cx.fc.zero(), two);
            assert_eq!((any_zero(&cx, &x), all_in_image(&cx, &y)), (1, 0));
            x[(i + 1) % 4] = cx.fc.zero();
            assert_eq!(any_zero(&cx, &x), 1);
            let mut inputs = alloc::vec![alloc::vec![0; MAX_INPUT_LEN - 1]; 4];
            assert!(all_short(&inputs));
            inputs[i].push(0);
            assert!(!all_short(&inputs));
        }
    }

    #[test]
    fn each_input_has_its_output() {
        let cx = Ctx::new(&B192);
        let f: Vec<F> = (1..5).map(|i| cx.fc.from_wide(&[i])).collect();
        let inputs: Vec<Vec<u8>> = (1..5).map(|i| alloc::vec![i]).collect();
        let want: Vec<Digest> = (0..4).map(|i| output(&cx, &[1; HW], b"", &inputs[i], &f[i])).collect();
        let st = State { kid: [1; HW], info: Vec::new(), inputs, src: Vec::new(), blind: Vec::new(), ct: Vec::new() };
        assert_eq!(outputs(&cx, &st, &f), want);
    }

    #[test]
    fn blocks_of_beta_have_streams_of_their_own() {
        let mut cx = Ctx::new(&crate::suites::V192T);
        cx.s.cts = 2;
        let mu: Vec<F> = (0..2 * cx.slots_per_ct()).map(|i| cx.fc.from_wide(&[i as u64])).collect();
        let (h, second) = (cx.fc.from_wide(&[7]), &mu[cx.slots_per_ct()..]);
        let want = [beta_block(&cx, &[1; HW], 2, second), beta_block(&cx, &[1; HW], 3, &scaled(&cx, &h, second))].concat();
        assert_eq!(betas(&cx, &[1; HW], &h, &mu)[cx.len_beta()..], want);
    }

    /// An attempt passes exactly from some value of each bound on.
    #[test]
    fn the_norm_bounds_are_sharp() {
        let (mut cx, key) = setting(P192T);
        let tw = tweak(&cx, &key.kid, b"").unwrap();
        let xinv = [cx.fc.one];
        for sigma in (0..).map(|i| [i; HW]).filter(|s| attempt(&setting(P192T).0, &key, b"", &tw, &xinv, s).is_some()).take(2) {
            for second in [false, true] {
                let mut passes = |bound: u128| {
                    (cx.s.b_sq, cx.s.w_sq) = if second { (P192T.b_sq, bound) } else { (bound, P192T.w_sq) };
                    attempt(&cx, &key, b"", &tw, &xinv, &sigma).is_some()
                };
                let (mut lo, mut hi) = (0, P192T.w_sq);
                while hi - lo > 1 {
                    let mid = (lo + hi) / 2;
                    if passes(mid) { hi = mid } else { lo = mid }
                }
                assert_eq!([hi - 2, hi - 1, hi, hi + 1].map(passes), [false, false, true, true]);
            }
        }
    }

    /// Under a lowered bound, the first attempt that passes is number 31 for one seed and number 32 for another.
    #[test]
    fn thirty_two_attempts() {
        let (mut cx, key) = setting(P192T);
        cx.s.b_sq = 57_179_000_000;
        let tw = tweak(&cx, &key.kid, b"").unwrap();
        let xinv = [cx.fc.one];
        let one = |seed: u64, a: u32| attempt(&cx, &key, b"", &tw, &xinv, &hash(tag(cx.s.id, BLIND_SEED, a), &[seed; HW])).map(|x| x.ct);
        for (seed, first) in [(0, 31), (34, 32)] {
            assert_eq!((0..40).find(|&a| one(seed, a).is_some()), Some(first));
            let want = if first < 32 { one(seed, first) } else { None };
            assert_eq!(attempts(&cx, &key, b"", &tw, &xinv, &[seed; HW]).map(|x| x.ct), want);
        }
    }

    #[test]
    fn check_slots_follow_the_bits_of_the_stream() {
        let mut cx = Ctx::new(&crate::suites::V192);
        let words = coins(&cx, X_SLOTS, &[1; HW], 0, 3);
        for n in [0, 1, 39, 64, 65, 129] {
            cx.s.slots = 1 + n;
            let want = core::iter::once(0).chain((0..n).map(|i| 1 - (words[i / 64] >> (i % 64) & 1) as u32));
            assert_eq!(sources(&cx, &[1; HW]), want.collect::<Vec<u32>>());
        }
    }

    #[test]
    fn streams_are_numbered_in_full() {
        let mut cx = Ctx::new(&P192T);
        cx.s.cts = 257;
        let w = gaussian_blocks(&cx, &cx.s.lad_w, X_W, &[1; HW], 4);
        assert_eq!(w[4 * 256..], gaussians(&cx, &cx.s.lad_w, X_W, &[1; HW], 256, 4));
        cx.s.cts = 129;
        let mu = alloc::vec![cx.fc.one; 129];
        assert_eq!(betas(&cx, &[1; HW], &mu[0], &mu)[256 * cx.len_m()..257 * cx.len_m()], beta_block(&cx, &[1; HW], 256, &mu[..1]));
    }
}

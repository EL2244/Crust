//! Bounds, limits and refusals of the protocol's steps, each tested on both sides.
use sylvanite_core::keygen::{self, Draw};
use sylvanite_core::linalg::{matmul, norm_sq, norm_sq_q, to_ntt, transpose};
use sylvanite_core::params::{DIGEST_BYTES, HW, MAX_INPUT_LEN, Suite};
use sylvanite_core::params_ctx::{Ctx, Error, F};
use sylvanite_core::scheme::{Plain, Scheme};
use sylvanite_core::server::{EvalKey, evaluate, put_ek};
use sylvanite_core::suites::{B192, P192T, V192, V192T};
use sylvanite_core::transcript::{Transcript, digest_to_bytes};
use sylvanite_core::wire::{Body, differ, get_body, header_ok, put_body};
use sylvanite_core::{erase, phash, server_check, tags};

#[test]
fn norms() {
    assert_eq!(norm_sq(&[]), 0);
    assert_eq!(norm_sq(&[-300, 1 << 46, 7]), 90_000 + (1 << 92) + 49);
    let z = Ctx::new(&P192T).rg.zq;
    assert_eq!(norm_sq_q(&z, &[9, z.q - 3, 4, 9], 1, 3), 25);
}

#[test]
fn erasure() {
    let (mut a, mut b, mut c) = ([1u32; 3], [[1u64; HW]; 3], [[1u8; DIGEST_BYTES]; 3]);
    let mut d = vec![vec![1u8; 2]; 3];
    erase::words32(&mut a);
    erase::digests(&mut b);
    erase::outputs(&mut c);
    erase::strings(&mut d);
    assert_eq!((a, b, c, d), ([0; 3], [[0; HW]; 3], [[0; DIGEST_BYTES]; 3], vec![vec![0; 2]; 3]));
}

#[test]
fn digests_differ_in_any_word() {
    assert_eq!(differ(&[5; HW], &[5; HW]), 0);
    for i in 0..HW {
        for x in [1, 1 << 62, 1 << 63, u64::MAX] {
            let mut b = [5; HW];
            b[i] ^= x;
            assert_eq!(differ(&[5; HW], &b), 1);
            b[(i + 1) % HW] ^= x;
            assert_eq!(differ(&[5; HW], &b), 1);
        }
    }
}

#[test]
fn headers() {
    let cx = Ctx::new(&V192);
    assert!(header_ok(&cx, &[1, 3]) && header_ok(&cx, &[1, 3, 0]));
    for b in [&[][..], &[1], &[0, 3], &[1, 2], &[0, 2], &[3, 1]] {
        assert!(!header_ok(&cx, b), "{b:?}");
    }
}

#[test]
fn entries_of_a_body_are_below_q() {
    for s in [P192T, V192T] {
        let cx = Ctx::new(&s);
        let lengths = [s.n * s.m, s.n * s.tau * s.m, s.m * s.tau * s.m].map(|n| n * s.deg);
        for part in 0..3 {
            for (x, ok) in [(s.q - 1, true), (s.q, false)] {
                let [mut b, mut u, mut v] = lengths.map(|n| vec![0; n]);
                *[&mut b, &mut u, &mut v][part].last_mut().unwrap() = x;
                assert_eq!(get_body(&cx, &put_body(&cx, &Body { rho: [0; HW], b, u, v })).is_some(), ok);
            }
        }
    }
}

#[test]
fn the_matrices_of_a_key() {
    let cx = Ctx::new(&V192);
    let (n, m, deg) = (cx.s.n, cx.s.m, cx.s.deg);
    let d = keygen::draw(&cx, &[1; HW]).unwrap();
    assert_eq!((cx.a_entries(), d.a.len()), (n * n, n * n * deg));
    let mut b = matmul(&cx.rg, &d.a, n, n, &transpose(deg, &d.st, m, n), m);
    cx.rg.zq.vadd(&mut b, &transpose(deg, &d.et, m, n));
    assert_eq!(b, d.body.b, "B = A S + E");
}

#[test]
fn entries_of_a_take_every_value_below_q() {
    let mut cx = Ctx::new(&P192T);
    (cx.s.q, cx.rg.zq.bits) = (3, 2);
    assert_eq!(keygen::expand_a(&cx, &[1; HW]).unwrap().iter().max(), Some(&2));
}

#[test]
fn gaussians_are_a_prefix_of_longer_draws() {
    let cx = Ctx::new(&P192T);
    let draw = |n| phash::gaussians(&cx, &cx.s.lad_r, tags::X_R, &[1; HW], 0, n);
    for n in 0..8 {
        assert_eq!(draw(n), draw(8)[..n]);
    }
}

/// A draw with U = 0 in which t E^T, t S^T and G' = t V have these coefficients.
fn draw_with(cx: &Ctx, te: &[i64], ts: &[i64], g: &[i64]) -> Draw {
    let over_t = |x: &[i64]| cx.rg.scale(&cx.tinv, &to_ntt(&cx.rg, x));
    let u = vec![0; cx.s.n * cx.len_beta()];
    Draw { a: vec![], body: Body { rho: [0; HW], b: vec![], u, v: over_t(g) }, st: over_t(ts), et: over_t(te), wit: vec![], k: vec![] }
}

#[test]
fn condition_k2() {
    let mut cx = Ctx::new(&V192T);
    cx.s.weight = 301;
    let (m, ln, lg) = (cx.s.m, cx.len_n(), cx.len_beta());
    for rows in [vec![0], vec![1], vec![m - 1], vec![1, 2]] {
        for c in [6, 7] {
            let (mut te, mut ts, mut g) = (vec![0; m * ln], vec![0; m * ln], vec![0; m * lg]);
            for &i in &rows {
                (te[i * ln], te[(i + 1) * ln - 1], ts[i * ln], ts[(i + 1) * ln - 1], g[i * lg], g[(i + 1) * lg - 1]) = (1, -2, 3, -4, 5, c);
            }
            let d = draw_with(&cx, &te, &ts, &g);
            let norm = 301 * 301 * (1 + 4 + 9 + 16) + 25 + (c * c) as u128;
            for (bound, ok) in [(norm - 1, false), (norm, true)] {
                cx.s.lc_sq = bound;
                assert_eq!(keygen::k2(&cx, &d), ok, "{rows:?} {c}");
            }
        }
    }
}

/// Under lowered bounds, the first attempt that passes is number 255 for one seed and number 256 for another.
#[test]
fn keys_have_256_attempts() {
    let mut s = P192T;
    (s.pk.log_d, s.pk.grind) = (10, 2);
    let mut cx = Ctx::new(&s);
    for (seed, bound, first) in [(134, 1047190906, 255), (268, 1035136489, 256)] {
        cx.s.lc_sq = bound;
        assert_eq!((0..300).find(|&a| keygen::attempt(&cx, &[seed; HW], a).is_some()), Some(first));
        let want = if first < 256 { keygen::attempt(&cx, &[seed; HW], first) } else { None };
        assert_eq!(keygen::generate(&cx, &[seed; HW]).ok(), want);
    }
}

/// The tag value of try c and the squared norm of its lift (SPEC.md 9.3).
fn tag_try(cx: &Ctx, info: &[u8], c: u32) -> (Vec<u8>, u128) {
    let mut t = Transcript::new(tags::tag(cx.s.id, tags::TAG_HASH, c));
    t.field_digest(&[1; HW]);
    t.field(info);
    let h = cx.fc.from_wide(&t.block()[..12]);
    (cx.fc.to_bytes(&h), norm_sq(&cx.sl.round_lift(&cx.fc, &h)))
}

#[test]
fn tags_have_64_tries() {
    let mut cx = Ctx::new(&V192T);
    for first in [63, 64] {
        // A tag whose lift at this try is shorter than at all tries before.
        let shortest = |i: &u32| (0..first).all(|c| tag_try(&cx, &i.to_le_bytes(), c).1 > tag_try(&cx, &i.to_le_bytes(), first).1);
        let info = (0..).find(shortest).unwrap().to_le_bytes();
        let (h, norm) = tag_try(&cx, &info, first);
        cx.s.fh_sq = norm as u64;
        assert_eq!(phash::tweak(&cx, &[1; HW], &info).map(|t| t.enc), if first < 64 { Ok(h) } else { Err(Error::InvalidInput) });
        cx.s.fh_sq -= 1;
        assert_eq!(phash::tweak(&cx, &[1; HW], &info).err(), Some(Error::InvalidInput));
    }
}

#[test]
fn lengths_of_tags() {
    let cx = Ctx::new(&V192T);
    assert!(phash::tweak(&cx, &[1; HW], &[0; MAX_INPUT_LEN - 1]).is_ok());
    assert_eq!(phash::tweak(&cx, &[1; HW], &[0; MAX_INPUT_LEN]).err(), Some(Error::InvalidInput));
    let cx = Ctx::new(&B192);
    let t = phash::tweak(&cx, &[1; HW], b"").unwrap();
    assert_eq!((t.enc, t.hh), (vec![], vec![0; cx.s.deg]));
}

/// The output that the formula of Evaluate gives, without its refusals.
fn formula(cx: &Ctx, k: &F, input: &[u8]) -> ([u8; DIGEST_BYTES], F) {
    let mut t = Transcript::new(tags::tag(cx.s.id, tags::H1, 0));
    t.field_digest(&[1; HW]);
    t.field(b"");
    t.field(input);
    let x = cx.fc.from_wide(&t.block()[..12]);
    (digest_to_bytes(&phash::output(cx, &[1; HW], b"", input, &cx.chi(&cx.fc.add(k, &x)))), x)
}

#[test]
fn verify_refuses_what_evaluate_refuses() {
    let cx = Ctx::new(&V192);
    let ek = EvalKey { kid: [1; HW], k: vec![cx.fc.one] };
    for (n, ok) in [(0, true), (MAX_INPUT_LEN - 1, true), (MAX_INPUT_LEN, false), (MAX_INPUT_LEN + 1, false)] {
        let input = vec![7; n];
        let (out, _) = formula(&cx, &ek.k[0], &input);
        assert_eq!(evaluate(&cx, &ek, b"", &input).ok().map(|d| digest_to_bytes(&d)), ok.then_some(out));
        assert_eq!(server_check::verify(&cx, &ek, b"", &input, &out), ok);
    }
    // The key k = -x has no output at x.
    let ek = EvalKey { kid: [1; HW], k: vec![cx.fc.neg(&formula(&cx, &cx.fc.one, b"x").1)] };
    assert_eq!(evaluate(&cx, &ek, b"", b"x"), Err(Error::InvalidInput));
    assert!(!server_check::verify(&cx, &ek, b"", b"x", &formula(&cx, &ek.k[0], b"x").0));
    assert!(!server_check::verify(&cx, &ek, b"", b"x", &[0; DIGEST_BYTES]));
}

#[test]
fn verify_at_run_time() {
    let s: Suite = V192T;
    let cx = Ctx::new(&s);
    let key = Plain::evaluator(s.id, &put_ek(&cx, &EvalKey { kid: [1; HW], k: vec![cx.fc.one; 2] })).unwrap();
    let out = Plain::evaluate(&key, b"x", b"tag").unwrap();
    assert!(Plain::verify(&key, b"x", b"tag", &out));
    assert!(!Plain::verify(&key, b"x", b"", &out) && !Plain::verify(&key, b"y", b"tag", &out));
}

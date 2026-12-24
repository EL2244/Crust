//! Parts of the designs that take shares and nonces, and three steps of Nilas in full.
use crate::shared::{SET, short};
use crate::{Ops, Source};
use glaze::{fixed, normal};
use mldsa::{ring, sample};
use moulin_core::field::{F4, F8, Fp, Fq};
use moulin_core::{dist, fips, hadamard, lift, ntt, shamir};
use nilas::certificate::{Identity, Terms};
use nilas::coordinator::Opening;
use nilas::list::{Group, List};
use nilas::party::Offer;
use rime::parts::{self, Vector};

pub fn all(ops: &mut Ops) {
    rime(ops);
    nilas(ops);
    glaze(ops);
    moulin(ops);
    let shares = |s: &mut Source| s.list(2816, Source::u32);
    let inputs = "X_below8380417:11264,Mask_below8380417:11264";
    ops.add("gyre masks", inputs, move |s| (shares(s), shares(s)), |(x, m)| {
        gyre::band::masked(x, &m[..1280], &m[1280..])
    });
    steps(ops);
}

fn vector(s: &mut Source) -> Vector {
    let mut v = Vector::zero(65);
    let (first, second) = v.parts();
    first.iter_mut().chain(second).for_each(|x| *x = short(s));
    v
}

fn rime(ops: &mut Ops) {
    let c = ring::centred(&sample::sample_in_ball(&[3; 48], 49));
    let trials = || parts::trials(2 * 210_000_000 * 4);
    let (share, nonce) = ("S1_pm24:5120,S2_pm5:6144", "Y1_pm40000:5120,Y2_pm30000:6144");
    let coins = |s: &mut Source| -> [u64; 64] { s.array(Source::u64) };
    let t = trials();
    let make = move |s: &mut Source| (vector(s), vector(s), coins(s));
    ops.add("rime test", &format!("{share},{nonce},Coins_word:512"), make, move |(share, nonce, coins)| {
        let w = parts::times(65, &c, share);
        parts::accept(&t, parts::exponent(2, 4_565_000_000, nonce, &w, parts::energy(&w)), coins)
    });
    let t = trials();
    let make = move |s: &mut Source| (s.list(16, Source::i64), s.list(16, coins));
    ops.add("rime accept", "E_pm2e40:128,Coins_word:8192", make, move |(e, coins)| {
        e.iter().zip(coins.iter()).filter(|(e, coins)| parts::accept(&t, **e, coins)).count()
    });
    ops.add("rime key_check", share, vector, |x| parts::key_check(65, 6, 8_840_000, 36, -40_888_982_674, x));
    let a = parts::expand_a(65, &[4; 32]);
    ops.add("rime image", nonce, vector, move |nonce| {
        let mut out = [[0; 256]; 6];
        parts::image(&a, nonce, &mut out);
        out
    });
}

fn nilas(ops: &mut Ops) {
    use nilas::{draw, params::row, vector};
    let n = draw::length(&row(17).y1, 1).div_ceil(64);
    let make = move |s: &mut Source| s.list(n, |s| s.bytes::<64>()).concat();
    ops.add("nilas draw", &format!("Coins_word:{}", 64 * n), make, |x| draw::poly(x, 0, &row(17).y1));
    let (a, w_bits, z_bits) = (sample::expand_a(SET, &[4; 32]), row(17).w_bits, row(17).z_bits);
    let make = |s: &mut Source| (s.array(short), s.array(short));
    ops.add("nilas commitment", "Y1_pm40000:5120,Y2_pm6000:6144", make, move |(y1, y2)| {
        vector::enc_vector(&vector::image(&a, y1, y2), w_bits)
    });
    ops.add("nilas response", "Y_pm40000:5120", |s| -> vector::ShortL { s.array(short) }, move |y| {
        let mut out = Vec::with_capacity(4096);
        vector::put_response(&mut out, &y.map(|x| vector::rotate_short(&x, 77)), z_bits);
        out
    });
}

fn glaze(ops: &mut Ops) {
    let wide = |s: &mut Source| s.i64() as i128;
    let word = |s: &mut Source| s.u64() as u128;
    ops.add("glaze products", "A_pm2e60:512,B_pm2e60:512", move |s| (s.list(64, wide), s.list(64, wide)), |(a, b)| {
        a.iter().zip(b.iter()).fold(0, |y, (&a, &b)| {
            y ^ fixed::times(a, b) ^ fixed::mul(a << 20, b) ^ fixed::mul_shift(a, b << 30, 80)
        })
    });
    let make = move |s: &mut Source| (s.list(4, wide), s.list(4, |s| 1 << 40 | s.u64() as i128));
    ops.add("glaze quotients", "A_pm2e60:32,B_word:32", make, |(a, b)| {
        a.iter().zip(b.iter()).fold(0, |y, (&a, &b)| y ^ fixed::div(a, b) ^ fixed::mul_div(a, a, b))
    });
    let make = move |s: &mut Source| (s.list(4, word), s.list(4, |s| s.i128() as u128));
    ops.add("glaze roots", "A_word:32,B_below2e100:64", make, |(a, b)| {
        a.iter().zip(b.iter()).fold(0, |y, (&a, &b)| y ^ fixed::isqrt_wide(a, b) ^ fixed::isqrt(b))
    });
    let make = |s: &mut Source| s.list(4, |s| [s.u64(), s.u64() | 1 << 32, s.u64()]);
    ops.add("glaze normal", "X_word:96", make, |x| x.iter().fold(0, |y, &x| y ^ normal::standard_at(x)));
    ops.add("glaze radius", "Shell_below63:4,U:16", |s| (s.u32() as usize, s.i128() as u128), |&mut (shell, u)| {
        normal::radius_at(shell, u)
    });
    let make = |s: &mut Source| (s.array(|s| s.i32().into()), s.array(Source::i128));
    ops.add("glaze ring", "X_pm4096:1024,H_pm2e84:4096", make, |(x, h)| glaze::ring::mul_int(x, h));
    let c = ring::centred(&sample::sample_in_ball(&[3; 48], 49)).map(i64::from);
    ops.add("glaze pad", "Kappa_pm40:1024", |s| s.array(|s| s.i32().into()), move |kappa| {
        glaze::score::pad(kappa, &c, 60_000)
    });
}

fn moulin(ops: &mut Ops) {
    let p = |s: &mut Source| Fp::reduce(s.u64());
    let q = |s: &mut Source| Fq::reduce(s.u32().into());
    let modp = |n: usize| format!("X_below{}:{}", moulin_core::field::P, 8 * n);
    let make = move |s: &mut Source| (s.list(128, p), s.list(128, q));
    ops.add("moulin fields", &(modp(128) + ",Y_below8380417:512"), make, |(x, y)| {
        let (u, v) = (F4::at(x, 2), F8(core::array::from_fn(|i| y[i])));
        let dots = (Fp::dot(&x[..64], &x[64..]), Fq::dot(&y[..64], &y[64..]));
        (dots, u * u + u, v * v - v, x[0].inv(), y[0].inv())
    });
    ops.add("moulin transforms", &modp(dist::BLOCK), move |s| s.list(dist::BLOCK, p), |x| {
        hadamard::on_blocks(x);
        ntt::forward_each(x);
        ntt::inverse_each(x);
    });
    let make = move |s: &mut Source| (s.list(256, p), s.list(256, Source::i64));
    ops.add("moulin lift", &(modp(256) + ",E_pm2e40:2048"), make, |(a, e)| {
        a.iter().zip(e.iter()).fold(0, |y, (&a, &e)| y ^ lift::phase(lift::round_to_q(a, e.into())))
    });
    let (matrix, ball) = (fips::Matrix::expand(&[7; 32]), fips::Challenge::sample(&[9; 48]));
    ops.add("moulin matrix_challenge", "Y_below8380417:5120", move |s| s.list(1280, q), move |y| {
        (matrix.times(y), ball.times(y))
    });
    ops.add("moulin shares", &modp(90), move |s| s.list(90, p), |x| shamir::symbols(x, &[1, 2, 3, 5, 8], 2));
}

/// Steps of the first of two signers. The secrets are its seeds; the seeds of the others are drawn at random.
fn steps(ops: &mut Ops) {
    let keys = [1, 2].map(|i| Identity::from_seed(SET, &[i; 32]).unwrap().public_key().to_vec());
    let group: &Group = Box::leak(Box::new(Group::new(&List::encode(SET, 2, 1000, &keys), &[9; 32]).unwrap()));
    let keygen = move |s: &mut Source| {
        let terms = Terms { not_before: 100, not_after: 200, note: Vec::new() };
        let [(one, first), (two, second)] = [1, 2].map(|i| Offer::new(group, i, &s.bytes(), &s.bytes()).unwrap());
        let (opening, request) = Opening::new(group, &[1, 2], &[first, second], &s.bytes(), &terms).unwrap();
        let [(one, first), (two, second)] = [one, two].map(|offer| offer.open(group, &request, &terms).unwrap());
        let (key, request) = opening.finish(group, &[first, second]).unwrap();
        (key, [one, two].map(|opened| opened.finish(group, &request).unwrap().0))
    };
    let seeds = "Key_seed:64,Lasting_seed:64";
    ops.add("nilas step_offer", seeds, |s| (s.bytes(), s.bytes()), move |(seed, lasting)| {
        Offer::new(group, 1, seed, lasting).unwrap()
    });
    let make = move |s: &mut Source| (keygen(s).1, s.bytes());
    ops.add("nilas step_commit", &format!("{seeds},others:160,Nonce_seed:64"), make, move |(signers, seed)| {
        signers[0].commit(group, seed).unwrap()
    });
    let asked = move |s: &mut Source| {
        let (key, [mut one, mut two]) = keygen(s);
        let [(y1, first), (y2, second)] = [&mut one, &mut two].map(|x| x.commit(group, &s.bytes()).unwrap());
        let (session, request) = key.reveal(group, &[first, second], &s.bytes(), b"", b"m").unwrap();
        let (bound, first) = one.reveal(group, y1, &request, b"", b"m").unwrap();
        let second = two.reveal(group, y2, &request, b"", b"m").unwrap().1;
        (one, Some(bound), session.answer(group, &key, &[first, second]).unwrap().1)
    };
    ops.add("nilas step_answer", &format!("{seeds},others:160,nonces:160"), asked, move |(signer, bound, request)| {
        signer.answer(group, bound.take().unwrap(), request).unwrap()
    });
    ops.varies();
}

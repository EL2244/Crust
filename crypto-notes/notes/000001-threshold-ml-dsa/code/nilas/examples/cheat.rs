//! One honest signer beside T - 1 parties that stay inside the public test and try to spoil sessions unnamed.
//!
//! `cargo run --release -p nilas --example cheat [T] [SESSIONS]` prints, for each play, how many sessions failed with
//! nobody to blame and how many named a cheater.
#[path = "../tests/common/mod.rs"]
mod common;

use common::{World, terms};
use harness::Meter;
use harness::seed::{Seeds, fixed};
use mldsa::ring::{centred, challenge_times, sub_assign};
use nilas::blame::plausible;
use nilas::certificate::{VOUCH, statement};
use nilas::challenge::{ball, key_hash, message_hash};
use nilas::commit::{NONCE, SHARE, SPIN, pad_bits, pad_mod_q, spins};
use nilas::coordinator::Opening;
use nilas::ext;
use nilas::hash::{g, h};
use nilas::list::Group;
use nilas::party::Offer;
use nilas::vector::*;
use std::f64::consts::PI;

type Shape = [[f64; 256]; K];

/// Independent normal values, or the same energy on the given number of roots alone.
fn shape(label: &str, roots: Option<usize>) -> Shape {
    let bytes = g(b"cheat", label.as_bytes(), 8 * 256 * K);
    let unit =
        |at: usize| (u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()) as f64 + 0.5) / 2f64.powi(32);
    let normal = |n: usize| (-2.0 * unit(8 * n).ln()).sqrt() * (2.0 * PI * unit(8 * n + 4)).cos();
    let wave = |i: usize, k: usize, m: usize| {
        let term =
            |j: usize| (PI * (k * (10 * j + 1)) as f64 / 256.0 + 2.0 * PI * unit(8 * (256 * i + j))).cos();
        (0..m).map(term).sum::<f64>() * (2.0 / m as f64).sqrt()
    };
    std::array::from_fn(|i| std::array::from_fn(|k| roots.map_or(normal(256 * i + k), |m| wave(i, k, m))))
}

fn scaled(shape: &Shape, scale: f64) -> ShortK {
    shape.map(|p| p.map(|x| (x * scale).round() as i32))
}

/// The second part of a nonce as the coordinator sees it, after rounding.
fn rounded(group: &Group, y1: &ShortL, y2: &ShortK) -> ShortK {
    let (a, bits) = (&group.basis().a, group.row().w_bits);
    let (mut w, ay) = (dec_vector(&enc_vector(&image(a, y1, y2), bits), bits), image(a, y1, &[[0; 256]; K]));
    (0..K).for_each(|i| sub_assign(&mut w[i], &ay[i]));
    w.map(|p| centred(&p))
}

/// The largest scale at which the test passes.
fn largest(passes: impl Fn(f64) -> bool) -> f64 {
    let (mut low, mut high) = (0.0, 20000.0);
    for _ in 0..14 {
        let middle = (low + high) / 2.0;
        (low, high) = if passes(middle) { (middle, high) } else { (low, middle) };
    }
    low
}

/// What all cheaters use: s1 = 0, this s2, and this nonce in every session.
struct Play {
    s2: ShortK,
    y1: ShortL,
    y2: ShortK,
}

fn play(group: &Group, label: &str, long_share: bool, roots: Option<usize>, part: f64) -> Play {
    let small = scaled(&shape(&format!("{label} y"), None), 1000.0);
    let (y1, zero, form): (ShortL, _, _) =
        (std::array::from_fn(|i| small[i]), [[0; 256]; K], shape(label, roots));
    if !long_share {
        let passes = |s| plausible(group.row(), &[0; 256], &y1, &rounded(group, &y1, &scaled(&form, s)));
        return Play { s2: zero, y1, y2: scaled(&form, part * largest(passes)) };
    }
    // The gap depends on the challenge, so the scale is set on a sample of 100.
    let error = rounded(group, &y1, &zero);
    let passes = |s| {
        (0..100).map(|k| ball(&h(&fixed::<48>("sample", k)))).all(|c| {
            let cs = scaled(&form, s).map(|p| challenge_times(&c, &p));
            plausible(
                group.row(),
                &c,
                &y1,
                &std::array::from_fn(|i| std::array::from_fn(|k| cs[i][k] + error[i][k])),
            )
        })
    };
    Play { s2: scaled(&form, part * largest(passes)), y1, y2: zero }
}

fn sent(digest: [u8; 64], body: &VecK, bits: u32) -> Vec<u8> {
    let mut out = digest.to_vec();
    put_polys(&mut out, body, K, bits);
    out
}

/// One key. Party 1 is honest. It gives the sessions that failed unnamed and those that named a party.
fn run(world: &World, play: &Play, key_number: u64, sessions: u64) -> (u64, u64) {
    let (group, t) = (&world.group, world.group.list().t);
    let (a, bits, list) = (&group.basis().a, group.row().w_bits, &group.list().hash);
    let parties: Vec<u8> = (1..=t as u8).collect();
    let opening_of = |i: u8, k: u64| fixed::<48>(&format!("opening {key_number} {i}"), k).to_vec();
    let digests = |all: &[Vec<u8>]| all.iter().flat_map(|x| x[..64].to_vec()).collect::<Vec<_>>();
    let with = |own: Vec<u8>, others: &dyn Fn(u8) -> Vec<u8>| {
        [own].into_iter().chain(parties[1..].iter().map(|&i| others(i))).collect::<Vec<_>>()
    };

    let (offer, own) = Offer::new(group, 1, &fixed("share", key_number), &[0; 64]).unwrap();
    let offers = with(own, &|i| {
        let (digest, mut body) = pad_mod_q(&SHARE, list, i, &opening_of(i, 0));
        add_rotated(&mut body, &image(a, &[[0; 256]; L], &play.s2), 0);
        sent(digest, &body, Q_BITS)
    });
    let salt = fixed("salt", key_number);
    let (opening, request) = Opening::new(group, &parties, &offers, &salt, &terms()).unwrap();
    let kid = *opening.kid();
    let (opened, own) = offer.open(group, &request, &terms()).unwrap();
    let (mut key, request) = opening.finish(group, &with(own, &|i| opening_of(i, 0))).unwrap();
    let (mut signer, own) = opened.finish(group, &request).unwrap();
    let v = statement(group.list(), &parties, key.public_key(), &terms());
    assert_eq!(own.bytes(), v);
    let set = group.list().set;
    let secret = |i: u8| ext::keygen(set, &world.seeds.get("identity", i as usize - 1, 0)).unwrap().1;
    let vouch = |i: u8| ext::sign(set, &secret(i), &VOUCH, &v, &[0; 32]).unwrap();
    let own = own.vouch(group, &world.identities[0], &[0; 32]).unwrap();
    key.certificate(group, &with(own, &vouch)).unwrap();

    let (w, mut spoiled, mut named) = (enc_vector(&image(a, &play.y1, &play.y2), bits), 0, 0);
    let mu = message_hash(&key_hash(key.public_key()), b"", b"m").unwrap();
    for k in 1..=sessions {
        let (nonce, own) = signer.commit(group, &fixed("nonce", k)).unwrap();
        let commitments = with(own, &|i| {
            let (digest, mut body) = pad_bits(&NONCE, &kid, i, &opening_of(i, k), bits);
            add_rotated_bits(&mut body, &w, 0, bits);
            sent(digest, &body, bits)
        });
        let salt = fixed(&format!("salt {key_number}"), k);
        let (session, request) = key.reveal(group, &commitments, &salt, b"", b"m").unwrap();
        let (bound, own) = signer.reveal(group, nonce, &request, b"", b"m").unwrap();
        let (asked, request) = session.answer(group, &key, &with(own, &|i| opening_of(i, k))).unwrap();
        let g = spins(&SPIN, &kid, &mu, &salt, &digests(&commitments));
        let responses = with(signer.answer(group, bound, &request).unwrap(), &|i| {
            let mut out = Vec::new();
            put_response(&mut out, &play.y1.map(|p| rotate_short(&p, g[i as usize - 1])), group.row().z_bits);
            out
        });
        match key.combine(group, asked, &responses) {
            Ok(signature) => spoiled += signature.is_none() as u64,
            Err(fault) => {
                assert_ne!(fault.party, Some(1), "the honest party is never named");
                named += 1;
            }
        }
    }
    (spoiled, named)
}

/// One key with all parties honest, for comparison.
fn honest(t: usize, key_number: u64, sessions: u64) -> u64 {
    let (mut world, mut meter) =
        (World::new(mldsa::Set::MlDsa65, t, t, Seeds::Run(key_number)), Meter::new(t));
    let mut live = world.keygen(&mut meter, &(0..t).collect::<Vec<_>>()).unwrap();
    let mut failed = 0;
    for _ in 0..sessions {
        let nonces = world.commit(&mut meter, &mut live).unwrap();
        failed += world.session(&mut meter, &mut live, nonces, b"", b"m").unwrap().is_none() as u64;
    }
    failed
}

fn main() {
    let number =
        |at: usize, default| std::env::args().nth(at).and_then(|x| x.parse().ok()).unwrap_or(default);
    let (t, sessions) = (number(1, 17), number(2, 2000));
    let world = World::new(mldsa::Set::MlDsa65, t as usize, t as usize, Seeds::Fixed("cheat"));
    println!("T = {t}, {sessions} sessions on 20 keys: play, spoiled unnamed, named");
    let failed: Vec<_> = (0..20).map(|k| honest(t as usize, k, sessions / 20)).collect();
    println!("all honest: {}, 0 (by key: {failed:?})", failed.iter().sum::<u64>());
    for (name, long_share, roots, part) in [
        ("no noise at all", false, None, 0.0),
        ("wide nonces", false, None, 1.0),
        ("wide nonces on 24 roots", false, Some(24), 1.0),
        ("long shares", true, None, 1.0),
        ("long shares on 24 roots", true, Some(24), 1.0),
        ("long shares on 4 roots", true, Some(4), 1.0),
        ("long shares, past the test", true, None, 1.3),
    ] {
        let play = play(&world.group, name, long_share, roots, part);
        let runs: Vec<_> = std::thread::scope(|scope| {
            let jobs: Vec<_> = (0..20).map(|k| (k, &world, &play)).collect();
            let spawn = |(k, world, play)| {
                let thread = std::thread::Builder::new().stack_size(1 << 24);
                thread.spawn_scoped(scope, move || run(world, play, k, sessions / 20)).unwrap()
            };
            jobs.into_iter().map(spawn).collect::<Vec<_>>().into_iter().map(|j| j.join().unwrap()).collect()
        });
        let (spoiled, named) = runs.iter().fold((0, 0), |sum, run| (sum.0 + run.0, sum.1 + run.1));
        let worst = runs.iter().map(|run| run.0).max().unwrap();
        println!("{name}: {spoiled}, {named} (the worst key: {worst} of {})", sessions / 20);
    }
}

//! A loop that keeps only its last verdict, in the key generation of the stateless signer (crate nunatak-stateless).
//! The rule is that of Ends in specs/nunatak-stateless.md: the provers are those of the windows, and a proof under the
//! own name is the own proof. The loop in_place tests both at each place of the request.
//! The move needs no corrupt party and runs after the key is made. A sender has the target prove only 128 products.
//! It then shows altered proofs under the target's own name, which need no MAC, and a true proof at the last place.
//! The ends of the own proof are linear in the share under fixed masks, so a few requests solve for 128 values.
//! The move reads requests, replies and the public key. The judge signs from the result for three stock verifiers.
#[path = "../../../nunatak-stateless/tests/by_hand/mod.rs"]
mod by_hand;
#[path = "../../../nunatak-stateless/tests/common/mod.rs"]
mod common;
use attacks_general::report;
use attacks_stateless::algebra::{forges, polys, solve};
use by_hand::*;
use nunatak_stateless::oracle::coin_stream;

const WIDTH: usize = 128;

/// The challenges of a proof of prover h, as each verifier derives them.
fn challenges(ctx: &View, h: usize, p: &Proof) -> Vec<Fq16> {
    let mut start = Code::new().fixed(ctx).number(h as u32);
    p.nu.put(&mut start.bytes);
    let mut chain = view(b"proof-start", &start.bytes);
    let level = |pair: &[Fq16]| {
        let mut code = Code::new().fixed(&chain);
        pair.iter().for_each(|x| x.put(&mut code.bytes));
        chain = view(b"proof-level", &code.bytes);
        Fq16::draw(&mut coin_stream(&chain))
    };
    p.rounds.chunks(2).map(level).collect()
}

/// The share of a that party t, 0 or 1, holds at the places from lo, or the refusal.
fn read(
    ps: &mut [Party],
    t: usize,
    v1: &View,
    o2: &[u32],
    lo: usize,
    calls: &mut usize,
) -> Result<Vec<u32>, Abort> {
    let (hi, rest, with) = (VALUES.min(lo + WIDTH), [1 - t, 2, 3], [t, 1 - t, 3]);
    let width = hi - lo;
    let mut windows = vec![Window { segment: 0, lo, hi, parties: with }];
    if lo > 0 {
        windows.insert(0, Window { segment: 0, lo: 0, hi: lo, parties: rest });
    }
    if hi < VALUES {
        windows.push(Window { segment: 0, lo: hi, hi: VALUES, parties: rest });
    }
    windows.push(window(1, rest));
    let prove = Request::Prove { opened: o2.to_vec(), windows: windows.clone() };
    let (Reply::Proof { proof: own, .. }, Reply::Proof { proof: last, tags }) =
        (ask(&mut ps[t], &prove)?, ask(&mut ps[3], &prove)?)
    else {
        panic!("two proofs");
    };
    *calls += 2;
    let (ctx, gamma) = engine::gamma(&key::next_view(v1, o2), &windows);
    let mut power = (0..lo).fold(Fq16::ONE, |g, _| g.mul(&gamma));
    let mut weight = || {
        power = power.mul(&gamma);
        power.scale(engine::lagrange(&with, t, 0))
    };
    let weights: Vec<Fq16> = (0..width).map(|_| weight()).collect();
    // The unknowns are the values of the share and two masks of 16 values each.
    let (unknowns, c) = (width + 32, own.rounds.len() / 2 - 1);
    let mut rows = Vec::new();
    for shift in 1..=(unknowns + 16).div_ceil(32) as u32 {
        let mut altered = own.clone();
        altered.nu.0[0] = add(altered.nu.0[0], shift);
        let place = |k: usize| match k {
            3 => (3, last.clone(), tags[t], None),
            _ => (t, if k == t { altered.clone() } else { last.clone() }, [0; 32], None),
        };
        *calls += 1;
        let Reply::Ends { ends, .. } =
            ask(&mut ps[t], &Request::Ends { proofs: (0..4).map(place).collect() })?
        else {
            panic!("ends");
        };
        let r = challenges(&ctx, t, &altered);
        let bit = |i: usize, k: usize| if (i >> (c - 1 - k)) & 1 == 1 { r[k] } else { Fq16::ONE.sub(&r[k]) };
        let eq: Vec<Fq16> = (0..width).map(|i| (0..c).fold(r[c], |x, k| x.mul(&bit(i, k)))).collect();
        let unit = |i: usize| Fq16(std::array::from_fn(|j| u32::from(i == j)));
        let masks: Vec<Fq16> = (0..16).map(|i| Fq16::ONE.sub(&r[c]).mul(&unit(i))).collect();
        for d in 0..16 {
            for end in 0..2 {
                let mut row = vec![0; unknowns + 1];
                for i in 0..width {
                    row[i] = if end == 0 { eq[i].mul(&weights[i]).0[d] } else { eq[i].0[d] };
                }
                for i in 0..16 {
                    row[width + 16 * end + i] = masks[i].0[d];
                }
                row[unknowns] = ends[48 * t + 16 * end + d];
                rows.push(row);
            }
        }
    }
    Ok(solve(rows, unknowns).expect("one solution")[..width].to_vec())
}

#[test]
fn altered_proofs_under_the_own_name() {
    attacks_stateless::roomy(|| {
        let s = Setup::new();
        let (mut ps, list) = (s.parties(), s.list(0, 1));
        let ended = run(&s, &mut ps, &list, [0, 1, 3]).expect("an honest run");
        let pk = deliver(&mut ps[0], 0, &ended.finals, &ended.given).expect("keys").pk.clone();
        let pi = s.purpose.digest();
        let first = key::first_view(&seeds::first_digest(&pi, &seeds::list_digest(&pi, &list)), 0);
        let v1 = key::next_view(&first, &ended.replies[0]);
        let mut calls = 0;
        let mut share = |t: usize| -> Result<Vec<u32>, Abort> {
            let parts =
                (0..VALUES).step_by(WIDTH).map(|lo| read(&mut ps, t, &v1, &ended.replies[1], lo, &mut calls));
            Ok(parts.collect::<Result<Vec<_>, _>>()?.concat())
        };
        let shares = share(0).and_then(|a| Ok((a, share(1)?)));
        let forged = shares.as_ref().is_ok_and(|(a, b)| {
            key_of(&interpolate(&[0, 1], &[a, b], 0)).is_some_and(|s| forges(&pk, &polys(&s)[..5]))
        });
        let end = shares.map_or_else(|why| format!("refused ({why:?})"), |_| "all answered".into());
        report(
            "stateless key generation, altered proofs",
            forged,
            false,
            &format!("{end} after {calls} requests"),
        );
    })
}

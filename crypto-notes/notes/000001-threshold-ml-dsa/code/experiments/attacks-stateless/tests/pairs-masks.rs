//! The masks K' of the dealer's tags under pair keys that change (proofs/stateless-keygen.md, section 6).
//!
//! J is E1 in one session on 48 attempts of one message, and reads each challenge and, in step 6, psi' of piece J,
//! which it lacks. Then it asks each of the two possible dealers alone for its messages up to the proofs, under four
//! pair keys with J, which the crate's four draw numbers allow. The views stay, so the tags for E2 travel under one
//! pad. If K' comes from the pair key, their XOR shows bits of chi xi' + K', and each value that both dealers fix is
//! an equation on piece J of s2. No party is copied. All sizes are the crate's.
#[path = "../../../nunatak-stateless/tests/common/mod.rs"]
mod common;
mod pairs;
use attacks_stateless::algebra::{polys, s1_from_s2, solve, sum};
use attacks_stateless::{report, roomy};
use mldsa::ring::{add, mul, sub};
use mldsa::{Poly, Q};
use nunatak_stateless::link::{Kind, Session, formatted, unpack};
use nunatak_stateless::oracle::{Key, item_mask, lasting};
use pairs::{Group, J, Judge, Sent, Talk, difference};

const ATTEMPTS: usize = 48;

fn attempts(dealer: usize, message: &[u8]) -> Session {
    let items = (0..ATTEMPTS as u32).map(|i| (i / 16, i % 16)).collect();
    Session { kind: Kind::Attempts, plan: 1, roles: [dealer, J, 1], message: message.to_vec(), items }
}

/// The message of a dealer to E2 in the round of the proofs. A dealer tests only its own slots, so J asks nobody else.
fn dealt(group: &mut Group, dealer: usize, message: &[u8]) -> Vec<u8> {
    let mut talk = Talk::new(&group.own, &attempts(dealer, message), Default::default());
    for _ in 0..=talk.plan().exchanges() {
        let mut sent = Sent::default();
        sent[0] = talk.reply(&mut group.signers[dealer], 0).expect("a deal");
        talk.deliver(&group.own.kd, sent);
    }
    talk.reply(&mut group.signers[dealer], 0).expect("tags")[2].take().expect("tags")
}

/// The values x below q for which (x + k_0) XOR (x + k_i) is the seen XOR, for i = 1, 2, 3 and sums modulo q.
fn candidates(masks: &[u32; 4], seen: &[u32; 4]) -> Vec<u32> {
    // A sum y + d that differs from y in the bits of x has (x + d) / 2 as its bits where y has zeros.
    let mut known = vec![(0u32, 0u32)];
    for i in 1..4 {
        let (step, x) = (i64::from(sub(masks[i], masks[0])), i64::from(seen[i]));
        let rises = [step, step - i64::from(Q)].map(|d| x + d).into_iter().filter(|s| *s >= 0 && s % 2 == 0);
        let bits: Vec<u32> = rises.filter(|s| (s / 2) & !x == 0).map(|s| (x & !(s / 2)) as u32).collect();
        let join = |&(m, v): &(u32, u32)| {
            let fit = bits.iter().filter(move |&b| (b ^ v) & m & seen[i] == 0);
            fit.map(move |b| (m | seen[i], v | b)).collect::<Vec<_>>()
        };
        known = known.iter().flat_map(join).collect();
    }
    let mut out = Vec::new();
    for (mask, value) in known {
        let free = !mask & ((1 << 23) - 1);
        let mut part = free;
        loop {
            out.extend(
                (value | part < Q).then(|| sub(value | part, masks[0])).filter(|&x| fits(x, masks, seen)),
            );
            if part == 0 {
                break;
            }
            part = (part - 1) & free;
        }
    }
    out
}

fn fits(x: u32, masks: &[u32; 4], seen: &[u32; 4]) -> bool {
    (1..4).all(|i| add(x, masks[0]) ^ add(x, masks[i]) == seen[i])
}

/// The factors of s in the inner product of a row with c s.
fn through(row: &[u32], c: &Poly) -> Vec<u32> {
    let term = |j: usize, k: usize| {
        if j + k < 256 { mul(c[k], row[j + k]) } else { sub(0, mul(c[k], row[j + k - 256])) }
    };
    (0..256).map(|j| (0..256).filter(|&k| c[k] != 0).fold(0, |sum, k| add(sum, term(j, k)))).collect()
}

#[test]
fn four_keys_with_each_of_two_dealers() {
    roomy(|| {
        let mut group = Group::generate("attacks-stateless/pairs");
        let (judge, message) = (Judge::of(&group), formatted(b"", b"message 0").expect("a message"));
        let items = vec![(0, 0), (1, 0), (2, 0)];
        let nonces = Session { kind: Kind::Nonces, items, ..attempts(0, &message) };
        let mut roundings = Talk::new(&group.own, &nonces, Default::default());
        roundings.run(&mut group.signers, 7).expect("roundings");
        let mut talk = Talk::new(&group.own, &attempts(0, &message), roundings.cookies);
        talk.run(&mut group.signers, 7).expect("step 6");
        let (challenges, six) = (talk.challenges(&group.own), talk.read(&group.own, 7, 2));
        let mut runs: [Vec<(Key, Vec<u8>)>; 2] = Default::default();
        for draw in 0..4 {
            for (d, dealer) in [0, 2].into_iter().enumerate() {
                if draw > 0 {
                    group.change_key(dealer, draw);
                }
                let sent = dealt(&mut group, dealer, &message);
                runs[d].push((group.own.pair[dealer], sent));
            }
        }
        let own = &group.own;
        let xors = runs.each_ref().map(|r| [0, 1, 2, 3].map(|k| difference(&r[0].1, &r[k].1)));
        let start = xors[0][0].len() - 27 * (6 * ATTEMPTS + 15);
        let chi = lasting(&own.seeds[1], &own.kd, own.rules, J as u32).0;
        let (mut fixed, mut needed, mut piece) = ([0; 2], 0, Vec::new());
        for p in 0..6 {
            let mut rows = Vec::new();
            for (i, &(nu, a)) in talk.session.items.iter().enumerate() {
                let code = [0, nu, a].map(u32::to_le_bytes).concat();
                let mask = |key: &Key| item_mask(key, &own.kd, &talk.mu, &code, 5 + p as u32, J as u32);
                let masks = runs.each_ref().map(|r| [0, 1, 2, 3].map(|k| mask(&r[k].0)));
                let psi = unpack(&six, &mut (4443 * i + 736 * p), 256, 23).expect("values");
                for row in 0..9 {
                    let at = start + 27 * (6 * i + p) + 3 * row;
                    let value = |x: &Vec<u8>| u32::from_le_bytes([x[at], x[at + 1], x[at + 2], 0]);
                    let (k, seen) =
                        (masks.map(|m| m.map(|t| t[row])), xors.each_ref().map(|x| x.each_ref().map(value)));
                    let mut open = candidates(&k[0], &seen[0]);
                    fixed[0] += usize::from(open.len() == 1);
                    open.retain(|&x| fits(x, &k[1], &seen[1]));
                    // chi psi' = chi xi' - 16 chi (c s2) on polynomial p of piece J.
                    if let [tag] = open[..] {
                        let chi = &chi[2816 * row + 256 * (5 + p)..][..256];
                        let shown = (0..256).fold(0, |sum, j| add(sum, mul(chi[j], psi[j])));
                        let factors = through(chi, &challenges[i]).into_iter().map(|v| mul(16, v));
                        rows.push(factors.chain([sub(tag, shown)]).collect());
                        fixed[1] += 1;
                        needed = if rows.len() == 256 { needed.max(i + 1) } else { needed };
                    }
                }
            }
            piece.extend(solve(rows, 256).unwrap_or(vec![0; 256]));
        }
        let outcome = format!("values fixed by one dealer {}, by both {}, of 2592", fixed[0], fixed[1]);
        report(
            "the tags under four keys with each of two dealers",
            &outcome,
            "values fixed by one dealer 0, by both 0, of 2592",
        );
        let right =
            (0..6).filter(|p| piece[256 * p..][..256] == judge.piece(J)[1280 + 256 * p..][..256]).count();
        let outcome = format!("polynomials {right} of 6, attempts for 256 equations on each {needed}");
        report(
            "the piece of s2 that J lacks",
            &outcome,
            "polynomials 0 of 6, attempts for 256 equations on each 0",
        );
        let s2 = sum(&[&piece, &own.pieces[0][1280..], &own.pieces[1][1280..], &own.pieces[2][1280..]]);
        let s1 = s1_from_s2(&own.pk, &own.t0, &polys(&s2)).unwrap_or(vec![[0; 256]; 5]);
        report("s1 from s2", &judge.verdict(&s1), "polynomials of s1 0 of 5, forgery false");
    })
}

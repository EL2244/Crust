//! True keys under a build that reads them otherwise, with another A or another order of the NTT slots. The test
//! builds these keys from parts, since key generation and load refuse them on the key's image (tests/stored.rs and
//! tests/guards_keygen.rs). Corrupt holder 1 and the coordinator claim values that pass the test, and read one
//! equation on the key from this holder's lock in each attempt.
mod common;
#[path = "support/solve.rs"]
mod solve;
use common::*;
use gyre_helped::extension::{Ext, F11};
use gyre_helped::field::{Q, add, mul, of_signed, sub};
use gyre_helped::finish::Session;
use gyre_helped::hand_off::collect;
use gyre_helped::key::{HolderKey, N1, N2, Public, V_E, inner, sigma, vector};
use gyre_helped::public_test::w1_of;
use gyre_helped::sign::{Signer, challenge, digits_of, draw, formatted};
use mldsa::ring::{Matrix, Poly, intt};
use solve::solve;

const ATTEMPTS: usize = 262;

/// How the builds differ. The first T holders sign. Where the build of signer 0 differs from that of the helpers, the
/// other signers follow it, as corrupt ones may and as honest ones on this build do.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Build {
    /// All parties run one build: the twin.
    Same,
    /// The signers expand A otherwise than the helpers, which made t, each sigma_i and the batch.
    Matrix,
    /// The signers read the slots in reverse order, and the helpers do not.
    SignersReverse,
    /// All parties run this build on keys that a build with the slots in reverse order has stored.
    AllReverse,
    /// The same under the order p to -p modulo 256, which keeps slots 0 and 128.
    AllNegate,
}

/// The slot that stands at place p in the other order.
fn other_slot(build: Build, p: usize) -> usize {
    match build {
        Build::Same | Build::Matrix => p,
        Build::SignersReverse | Build::AllReverse => 255 - p,
        Build::AllNegate => (256 - p) % 256,
    }
}

/// The public data as the signers read it. The crate has one expansion, so another seed stands for the other build:
/// the signers' seed names the key, and the helpers read theirs for A alone.
fn as_signers_read(build: Build, public: &Public) -> Public {
    let mut rho = *public.rho();
    if build == Build::Matrix {
        rho[0] ^= 1;
    }
    Public::new(&rho, public.t(), &public.kid(), public.shape()).unwrap()
}

/// Holder j's key as this build meets it. To read the slots in reverse order is to read a reversed list in this
/// order, and corrupt holder 1 keeps its K as the helpers read it. Keys that another order has stored hold shares of
/// K_i * Sigma with Sigma in that order, and one shift of all shares moves the shared value and keeps the degree.
fn key_under(build: Build, dealt: &Dealt, read: &Public, j: usize) -> HolderKey {
    let (key, big) = (dealt.holder(j), sigma(&dealt.public, &dealt.s1));
    let (mut shares, mut k) = (key.sigma().to_vec(), key.k().to_vec());
    for i in 0..shares.len() {
        if build == Build::SignersReverse {
            shares[i].reverse();
            continue;
        }
        for p in 0..256 {
            let shift = big[other_slot(build, p)].minus(big[p]);
            shares[i][p] = shares[i][p].plus(dealt.k[i][V_E + p].times(shift));
        }
    }
    if build == Build::SignersReverse && j != 1 {
        k[V_E..].reverse();
    }
    let (holders, helpers) = (key.holders().to_vec(), key.helpers().to_vec());
    HolderKey::from_parts(read, j, key.s1().to_vec(), shares, k, holders, helpers).unwrap()
}

/// What holder 1 and the coordinator read in each attempt: the transform of the challenge, and the sum over the
/// slots of c_p times (the sigma_1 that the signers read at p, less K_p times the Sigma_p that round 2 showed).
fn equations(dealt: &Dealt, read: &Public, keys: Vec<HolderKey>) -> Vec<Vec<u32>> {
    let (seed, k) = (keys[1].holders()[1], keys[1].k().to_vec());
    let ids: Vec<u32> = (0..keys.len() as u32).collect();
    let mut signers: Vec<Signer> = keys.into_iter().map(Signer::new).collect();
    let m = formatted(b"", b"one approved message").unwrap();
    let mu = read.mu(b"", b"one approved message").unwrap();
    let mut batch = prepare(dealt, "batch", ATTEMPTS);
    let mut send = senders(dealt, &mut batch);
    let mut rows = Vec::new();
    for g in 0..ATTEMPTS as u32 {
        let bytes = request(dealt, &mut signers, &[g], &ids, &[0, 1, 2], "r", g as u64).encode();
        let replies: Vec<_> = (0..3).map(|a| send[a].hand_off(&dealt.public, &bytes).unwrap()).collect();
        let handed = collect(read, &batch.rid, &shown_of(&batch, &[g]), &bytes, &replies).unwrap();
        for j in 0..signers.len() {
            signers[j].take(read, &handed.takes[j]).unwrap();
        }
        let (mut s, one) = Session::open(read, &handed, 0, 0, &m).unwrap();
        let r1 = round(&mut signers, &ids, |p| p.round1_among(read, &ids, &m, &one)).unwrap();
        let e = s.sum_one(&r1).unwrap();
        let two = s.claim_one(&e).unwrap();
        let r2 = round(&mut signers, &ids, |p| p.round2(read, &two)).unwrap();
        let (psi, psi2) = s.sum_two(read, &r2).unwrap();
        let (a, b) = (vec![Q / 2; N1], vec![16 * 261888; N2]);
        let (three, passes) = s.claim_two(read, &a, &b).unwrap();
        assert!(passes);
        let r3 = round(&mut signers, &ids, |p| p.round3(read, &three)).unwrap();
        let lock = s.locks(&r3).unwrap().1[1];
        let (star, seen) = (vector(&e, &a, &b), vector(&e, &psi, &psi2));
        let diff: Vec<F11> = (0..star.len()).map(|p| star[p].minus(seen[p])).collect();
        let y = lock.minus(draw(&seed, &s.chain(), 1)).plus(inner(&k, &diff));
        let (_, c_hat) = challenge(&mu, &w1_of(&handed.d_low[0][0], &digits_of(&e)));
        rows.push([c_hat.to_vec(), y.0.to_vec()].concat());
    }
    rows
}

/// A key at t of n, on three helpers that hold no share.
fn key(t: usize, n: usize) -> Dealt {
    deal(Shape { t, n, m: 3, h: 1, k: 1, same: false }, "true")
}

/// What value i of a slot of s1 adds to k times this slot of Sigma = (8 s1, 16 A s1).
fn column(k: F11, a: &Matrix, slot: usize, i: usize) -> F11 {
    let mut unit = [0u32; 11];
    unit[i] = 8;
    for r in 0..6 {
        unit[5 + r] = mul(16, a.rows[r][i][slot]);
    }
    k.times(Ext(unit))
}

/// The short polynomial with the given transform at all slots but those kept, by guesses of as many coefficients.
fn short_with(mut known: Poly, kept: &[usize]) -> Poly {
    intt(&mut known);
    let mut units = vec![[0u32; 256]; kept.len()];
    for u in 0..kept.len() {
        units[u][kept[u]] = 1;
        intt(&mut units[u]);
    }
    for guess in 0..9i64.pow(kept.len() as u32) {
        let mut system = Vec::new();
        for j in 0..kept.len() {
            let mut row: Vec<u32> = units.iter().map(|u| u[j]).collect();
            row.push(sub(of_signed(guess / 9i64.pow(j as u32) % 9 - 4), known[j]));
            system.push(row);
        }
        let (values, mut s) = (solve(system, kept.len()).unwrap(), known);
        for u in 0..kept.len() {
            for j in 0..256 {
                s[j] = add(s[j], mul(values[u][0], units[u][j]));
            }
        }
        if s.iter().all(|&v| add(v, 4) <= 8) {
            return s;
        }
    }
    known
}

/// The parties sign under build, and the adversary solves for the difference that solved_as names, on the secrets of
/// holder 1 alone. It gives the count of attempts whose lock shows more than zero, and the s1 that it finds.
fn play(dealt: &Dealt, build: Build, solved_as: Build) -> (usize, Vec<u32>) {
    let read = as_signers_read(build, &dealt.public);
    let keys: Vec<HolderKey> = (0..dealt.shape.t).map(|j| key_under(build, dealt, &read, j)).collect();
    let k = keys[1].k()[V_E..].to_vec();
    let rows = equations(dealt, &read, keys);
    let shown = rows.iter().filter(|r| r[256..].iter().any(|&v| v != 0)).count();
    let sums = solve(rows, 256).unwrap();
    let other = as_signers_read(solved_as, &dealt.public);
    let (stored, now) = (&dealt.public.stock().a, &other.stock().a);
    let (mut hat, mut kept) = ([[0u32; 256]; 5], Vec::new());
    for p in 0..256 {
        // Eleven equations, on the five values of slot p and, where another slot stands at p, on its five too.
        let at = other_slot(solved_as, p);
        let k_at = if solved_as == Build::SignersReverse { k[at] } else { k[p] };
        let own: Vec<F11> = (0..5).map(|i| F11::ZERO.minus(column(k[p], now, p, i))).collect();
        let read_there: Vec<F11> = (0..5).map(|i| column(k_at, stored, at, i)).collect();
        let columns: Vec<F11> = if at == p {
            (0..5).map(|i| own[i].plus(read_there[i])).collect()
        } else {
            [own, read_there].concat()
        };
        let system = (0..11).map(|r| columns.iter().map(|c| c.0[r]).chain([sums[p][r]]).collect()).collect();
        match solve(system, columns.len()) {
            Some(s) => (0..5).for_each(|i| hat[i][p] = s[i][0]),
            None => kept.push(p),
        }
    }
    assert!(kept.len() <= 2);
    (shown, hat.map(|h| short_with(h, &kept)).concat())
}

const OTHERS: [Build; 4] = [Build::Matrix, Build::SignersReverse, Build::AllReverse, Build::AllNegate];

#[test]
fn another_matrix_or_order_gives_the_key() {
    for dealt in [key(2, 3), key(3, 5)] {
        for build in OTHERS {
            assert!(play(&dealt, build, build) == (ATTEMPTS, dealt.s1.clone()), "{build:?}");
        }
    }
}

#[test]
fn under_one_build_the_locks_show_nothing() {
    let dealt = key(2, 3);
    for solved_as in OTHERS {
        assert!(play(&dealt, Build::Same, solved_as) == (0, vec![0; N1]), "{solved_as:?}");
    }
    assert!(dealt.s1 != vec![0; N1]);
}

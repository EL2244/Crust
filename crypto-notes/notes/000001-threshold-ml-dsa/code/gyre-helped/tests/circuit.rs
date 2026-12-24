//! What the circuit reads and opens, on one lane in the clear: each output reads fresh values of its own, and each
//! opened range product and character test has a factor and a bit of its own.
use gyre_helped::circuit::{Attempts, R_CANDIDATES, Ready, XI_CANDIDATES, Y0};
use gyre_helped::field::{Q, ROOT_MINUS_3, add, cube_root, inverse, mul, sub};
use gyre_helped::hash::{stream, uniforms};
use gyre_helped::key::{N1, N2};
use gyre_helped::shows::{Fresh, Kind, Out, Program, View, apply};
use mldsa::Set;
use mldsa::ring::Matrix;

/// Where the fresh values lie: 23 bits for each candidate, the bits of m, u, m' and the character tests, the trits of
/// m and m', a factor for each candidate, and a factor for each character test.
const CANDIDATES: usize = XI_CANDIDATES + R_CANDIDATES;
const M_BITS: usize = 23 * CANDIDATES;
const U_BITS: usize = M_BITS + 6 * N1;
const P_BITS: usize = U_BITS + 4 * N2;
const TEST_BITS: usize = P_BITS + N2;
const TRITS: usize = TEST_BITS + 3 * N2;
const RANGE_FACTORS: usize = TRITS + 2 * N1 + 2 * N2;
const TEST_FACTORS: usize = RANGE_FACTORS + CANDIDATES;
const ALL: usize = TEST_FACTORS + 3 * N2;

fn matrix() -> Matrix {
    mldsa::sample::expand_a(Set::MlDsa65, &[7; 32])
}

/// Nonzero fresh values, with the top bit of each candidate set to 0, so that all candidates lie below q.
fn fresh_values(n: u8) -> Vec<u32> {
    let mut values = uniforms(&mut stream(b"gyre-helped/test-circuit", &[&[n]]), ALL);
    for v in values.iter_mut().filter(|v| **v == 0) {
        *v = 1;
    }
    for j in 0..CANDIDATES {
        values[23 * j + 22] = Q - 1;
    }
    values
}

/// A run in the clear: the outputs, and the values that each round opens.
fn run(a: &Matrix, values: &[u32]) -> (Ready, Vec<Vec<u32>>) {
    let mut program = Attempts::new(View::of(vec![1]), a);
    assert_eq!(program.fresh(), ALL);
    let (mut fresh, mut opened) = (Fresh::of(values.to_vec()), Vec::new());
    loop {
        let shows = program.ask(&mut fresh);
        if shows.is_empty() {
            break;
        }
        opened.push(shows.iter().filter(|s| s.kind == Kind::Open).map(|s| s.value()).collect());
        let outs: Vec<Out> = shows
            .iter()
            .map(|s| match (s.kind, s.value()) {
                (Kind::Keep, v) => Out::Kept(v),
                (Kind::Open, v) => Out::Opened(vec![v], v),
            })
            .collect();
        program.take(&outs);
    }
    let ready = program.ready();
    assert!(opened.len() == 8 && !ready.void[0]);
    (ready, opened)
}

/// The bit of a fresh value: 1 if it is the root of its square in the lower half.
fn bit(a: u32) -> u32 {
    (a <= (Q - 1) / 2) as u32
}

/// The number that n bits from place at make.
fn number(values: &[u32], at: usize, n: usize) -> u32 {
    (0..n).map(|i| bit(values[at + i]) << i).sum()
}

/// The trit of a fresh value plus 1, on [0, 2].
fn trit(a: u32) -> u32 {
    let w = mul(a, inverse(cube_root(mul(a, mul(a, a))).unwrap()));
    add(mul(sub(w, mul(w, w)), inverse(ROOT_MINUS_3)), 1)
}

/// The outputs as the fresh values at their own places give them: xi, m + 292, R, and 16 (m' + 9) + u. The bits of u
/// are read from place u_bits on.
fn from_places(values: &[u32], u_bits: usize) -> [Vec<u32>; 4] {
    let pair = |at: usize| 3 * trit(values[at]) + trit(values[at + 1]);
    [
        (0..N1).map(|c| number(values, 23 * c, 23)).collect(),
        (0..N1).map(|c| pair(TRITS + 2 * c) + 9 * number(values, M_BITS + 6 * c, 6)).collect(),
        (0..N2).map(|j| number(values, 23 * (XI_CANDIDATES + j), 23)).collect(),
        (0..N2)
            .map(|j| {
                let low = pair(TRITS + 2 * N1 + 2 * j) + 9 * bit(values[P_BITS + j]);
                16 * low + number(values, u_bits + 4 * j, 4)
            })
            .collect(),
    ]
}

// The places of xi, m, R, m' and u are disjoint, so no output shares a bit or a trit with another. This matters since
// u and xi mod 8 open on failed attempts too. The control reads u from the bits of m.
#[test]
fn each_output_reads_fresh_values_of_its_own() {
    let a = matrix();
    for n in 0..2 {
        let values = fresh_values(n);
        let (r, _) = run(&a, &values);
        let short: Vec<u32> = (0..N1).map(|c| sub(sub(r.xi[c] / 8, Y0), r.m[c])).collect();
        let w = apply(&a, &short);
        // x = 16 (A (y0 - m) + m' + gamma2) + u = D + R.
        let got = [
            r.xi.clone(),
            (0..N1).map(|c| add(r.m[c], 292)).collect(),
            (0..N2).map(|j| sub(r.x[j], r.d[0][j])).collect(),
            (0..N2).map(|j| sub(r.x[j], mul(16, add(w[j], 261888 - 9)))).collect(),
        ];
        let want = from_places(&values, U_BITS);
        for (i, name) in ["xi", "m", "R", "m' and u"].iter().enumerate() {
            assert!(got[i] == want[i], "{name}");
        }
        assert!(got[3] != from_places(&values, M_BITS)[3], "the control");
    }
}

// Each factor is multiplied by a number of its own, and the bits of some character tests change sign. Then each range
// product and each character test moves by the square of its own number, a test by 5 or 1/5 more if its own bit
// changed, and nothing else moves. The control compares with the number of the next place.
#[test]
fn each_range_product_and_character_test_has_a_factor_of_its_own() {
    let a = matrix();
    let values = fresh_values(2);
    let (by, turned) = (|i: usize| i as u32 + 2, |g: usize| g % 5 < 2);
    let mut changed = values.clone();
    for i in RANGE_FACTORS..ALL {
        changed[i] = mul(changed[i], by(i - RANGE_FACTORS));
    }
    for g in (0..3 * N2).filter(|&g| turned(g)) {
        changed[TEST_BITS + g] = Q - changed[TEST_BITS + g];
    }
    let ((r, before), (s, after)) = (run(&a, &values), run(&a, &changed));
    assert!(r.xi == s.xi && r.x == s.x && r.e == s.e && r.m == s.m && r.d == s.d);
    // The rounds open squares, cubes, nothing, range products, D and the three character tests.
    assert!([0, 1, 2, 4].iter().all(|&i| before[i] == after[i]));
    let moved = |next: usize| {
        let square = |i: usize| mul(by(i + next), by(i + next));
        let range = (0..CANDIDATES).filter(|&j| after[3][j] == mul(before[3][j], square(j))).count();
        let tests = (0..3 * N2).filter(|&g| {
            let sign = match (turned(g), bit(values[TEST_BITS + g])) {
                (false, _) => 1,
                (true, 0) => 5,
                (true, _) => inverse(5),
            };
            after[5 + g % 3][g / 3] == mul(before[5 + g % 3][g / 3], mul(sign, square(CANDIDATES + g)))
        });
        (range, tests.count())
    };
    assert_eq!(moved(0), (CANDIDATES, 3 * N2));
    assert_eq!(moved(1), (0, 0), "the control");
}

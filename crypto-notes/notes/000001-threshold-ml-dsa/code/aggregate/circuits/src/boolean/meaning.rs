//! Tests of what the slot circuits mean (specs/aggregate-inner-proof.md, section 2; specs/unregistered-keys.md,
//! section 4). A solver fixes each bit from the inputs in a way that holds for all values of the inputs, so a
//! dropped row or mask leaves bits open. The values that it finds are compared with FIPS 204.
use super::circuit::*;
use super::keccak::linear;
use super::slot::*;
use mldsa::Set::MlDsa65;
use std::collections::BTreeMap;

/// One bit of an expression: the bits of words that it adds up, and its constant.
type Sum = (Vec<u32>, bool);
fn cancelled(mut v: Vec<u32>) -> Vec<u32> {
    v.sort_unstable();
    v.chunk_by(|a, b| a == b).filter(|run| run.len() % 2 == 1).map(|run| run[0]).collect()
}
fn sums(e: &WordExpr) -> Vec<Sum> {
    let mut out = vec![vec![]; 64];
    for t in &e.terms {
        let (Term::Rot { mask, .. } | Term::Spread { mask, .. }) = *t;
        for s in (0..64).filter(|s| mask >> s & 1 == 1) {
            match *t {
                Term::Rot { word, rot, .. } => out[(s + rot as usize) % 64].push(64 * word + s as u32),
                Term::Spread { word, bit, .. } => out[s].push(64 * word + bit as u32),
            }
        }
    }
    out.into_iter().enumerate().map(|(i, v)| (cancelled(v), e.konst >> i & 1 == 1)).collect()
}
/// What the solver found.
struct Solved {
    words: Vec<u64>,
    /// The bits that an equation reads and the inputs leave open, by word.
    open: BTreeMap<usize, u64>,
    /// The equations on single bits that fix nothing and so test the inputs, and those of them that fail.
    checks: usize,
    failed: usize,
}
/// Solves the circuit from inputs (word, mask, value). A bit counts as fixed through the side c of an equation
/// whose sides a and b are fixed, through an equation with a constant side, or as a state of a unit.
fn solve(c: &Circuit, inputs: &[(usize, u64, u64)]) -> Solved {
    let n = 64 << c.log_words();
    let (mut known, mut constant, mut value) = (vec![false; n], vec![false; n], vec![false; n]);
    for (j, mask, v) in inputs {
        for b in (0..64).filter(|b| mask >> b & 1 == 1) {
            (known[64 * j + b], value[64 * j + b]) = (true, v >> b & 1 == 1)
        }
    }
    let and = |a, b, c| sums(a).into_iter().zip(sums(b)).zip(sums(c)).map(|((a, b), c)| [a, b, c]);
    let mut ands: Vec<[Sum; 3]> =
        c.gen_rows.iter().flat_map(|r| and(&r.a1, &r.b1, &r.c1).chain(and(&r.a2, &r.b2, &r.c2))).collect();
    let read: Vec<u32> = ands.iter().flatten().flat_map(|s| s.0.clone()).collect();
    let mut units: Vec<(&Unit, Vec<Sum>)> =
        c.units.iter().map(|u| (u, u.input.iter().flat_map(sums).collect())).collect();
    let state = |j: usize| {
        j >> c.tl < 25 && c.units.iter().any(|u| (u.t0..u.t0 + u.rc.len()).contains(&(j % (1 << c.tl))))
    };
    let (mut checks, mut failed) = (0, 0);
    loop {
        let left = ands.len() + units.len();
        units.retain(|(u, input)| {
            if !input.iter().all(|s| s.0.iter().all(|x| known[*x as usize])) {
                return true;
            }
            let bit = |s: &Sum| s.0.iter().fold(s.1, |a, x| a ^ value[*x as usize]) as u64;
            let mut a: [u64; 25] =
                core::array::from_fn(|l| (0..64).fold(0, |w, b| w | bit(&input[64 * l + b]) << b));
            for (r, rc) in u.rc.iter().enumerate() {
                let m = linear(&a);
                a = core::array::from_fn(|i| m[i] ^ !m[i / 5 * 5 + (i + 1) % 5] & m[i / 5 * 5 + (i + 2) % 5]);
                a[0] ^= rc;
                for (l, b) in (0..25).flat_map(|l| (0..64).map(move |b| (l, b))) {
                    let x = 64 * c.word(l, u.t0 + r) + b;
                    (known[x], value[x]) = (true, a[l] >> b & 1 == 1)
                }
            }
            false
        });
        ands.retain(|[a, b, out]| {
            let all = |s: &Sum, of: &[bool]| s.0.iter().all(|x| of[*x as usize]);
            let at = |s: &Sum| s.0.iter().fold(s.1, |v, x| v ^ value[*x as usize]);
            let with = |s: &Sum| (cancelled([&s.0[..], &out.0].concat()), s.1 ^ out.1);
            // The equation as a sum that must be zero, and whether it holds for all values of the inputs.
            let (zero, plain) = match [a, b].map(|s| all(s, &constant).then(|| at(s))) {
                [Some(false), _] | [_, Some(false)] => (out.clone(), true),
                [Some(true), _] => (with(b), true),
                [_, Some(true)] => (with(a), true),
                _ if all(a, &known) && all(b, &known) => ((out.0.clone(), out.1 ^ (at(a) & at(b))), false),
                _ => return true,
            };
            let open: Vec<usize> = zero.0.iter().map(|x| *x as usize).filter(|x| !known[*x]).collect();
            match open[..] {
                [] => {
                    checks += usize::from(!(plain && zero.0.is_empty()));
                    failed += usize::from(at(&zero))
                }
                [x] if !state(x / 64) => {
                    let v = at(&zero);
                    constant[x] = plain && zero.0.iter().all(|y| *y as usize == x || constant[*y as usize]);
                    (known[x], value[x]) = (true, v)
                }
                _ => return true,
            }
            false
        });
        if ands.len() + units.len() == left {
            break;
        }
    }
    let mut open = BTreeMap::new();
    let inputs = units.iter().flat_map(|u| u.1.iter().flat_map(|s| s.0.clone()));
    for x in read.into_iter().chain(inputs).filter(|x| !known[*x as usize]) {
        *open.entry(x as usize / 64).or_insert(0) |= 1 << (x % 64)
    }
    let words = value.chunks(64).map(|w| w.iter().rev().fold(0, |a, b| a << 1 | *b as u64)).collect();
    Solved { words, open, checks, failed: failed + ands.len() + units.len() }
}
/// The entries of the table T: the bits of words that the expressions read.
fn entries(c: &Circuit) -> usize {
    let rows = c.gen_rows.iter().flat_map(|r| [&r.a1, &r.b1, &r.c1, &r.a2, &r.b2, &r.c2]);
    rows.chain(c.units.iter().flat_map(|u| &u.input)).flat_map(sums).map(|s| s.0.len()).sum()
}

/// The plane block of an honest signature on M', with tr or with mu in block 63.
fn signed(seed: u8, formatted: &[u8], holds_mu: bool) -> [u64; plane_block::WORDS] {
    let (mut pk, mut sk, mut sig) =
        (vec![0; MlDsa65.pk_len()], vec![0; MlDsa65.sk_len()], vec![0; MlDsa65.sig_len()]);
    assert!(mldsa::sign::keygen(MlDsa65, &[seed; 32], &mut pk, &mut sk));
    let tr = mldsa::hash::tr(&pk);
    let mu = mldsa::hash::mu_internal(&tr, formatted);
    assert!(mldsa::sign::SigningKey::expand(MlDsa65, &sk).unwrap().sign_mu(&mu, &[seed; 32], &mut sig));
    let (mut z, mut h, mut w) = ([[0; 256]; 5], [[false; 256]; 6], [[0; 256]; 6]);
    assert!(mldsa::encode::sig_decode(MlDsa65, &sig, &mut z, &mut h));
    mldsa::verify::PublicKey::expand(MlDsa65, &pk).unwrap().estimate(&sig[..48], &z, &mut w);
    let c = mldsa::sample::challenge(MlDsa65, &sig[..48]).map(mldsa::ring::centre);
    let z = z.map(|p| p.map(|x| mldsa::ring::centre(x) as i64));
    let (w, h) = (w.map(|p| p.map(i64::from)), h.map(|p| p.map(u8::from)));
    plane_block::block(&z, &w, &h, &c, if holds_mu { &mu } else { &tr })
}
/// Solves a signature circuit from the bits tr (or mu), k', x and h of a plane block.
fn solve_slot(c: &Circuit, l: &Layout, block: &[u64]) -> Solved {
    let whole = l.tr.iter().chain(&l.jw).map(|j| (*j, !0));
    let inputs = whole.chain(l.mw.iter().map(|j| (*j, 7 * N0)));
    solve(c, &inputs.map(|(j, mask)| (j, mask, block[j - l.plane_base])).collect::<Vec<_>>())
}
fn masks(block: &[u64]) -> Vec<u64> {
    block[16 * plane_block::B_POSNEG..][..16].iter().map(|w| w & (12 * N0)).collect()
}
/// The circuit fixes all but 32 bits of word 6,551, which stand beside a factor zero, tests this many bits, and
/// gives the challenge of an honest signature. It gives another one for another message.
fn means_the_standard(c: &Circuit, l: &Layout, block: &[u64], other: &[u64], checks: usize) {
    let s = solve_slot(c, l, block);
    assert_eq!((s.open, s.checks, s.failed), ([(6551, 3 * N0)].into(), checks, 0));
    assert_eq!(masks(&s.words[l.plane_base..]), masks(block));
    assert_ne!(masks(&solve_slot(c, l, other).words[l.plane_base..]), masks(other));
}

#[test]
fn the_slot_circuit_with_tr() {
    for (len, checks) in [(2, 3080), (71, 3080), (72, 3087), (99, 3087), (207, 3087)] {
        let m: Vec<u8> = (0..len).collect();
        let (c, l) = slot_circuit_with(&m, &SlotOptions::with_tr(28 << 8));
        assert_eq!(entries(&c), 363_715);
        let mut other = m.clone();
        other[usize::from(len).min(80) - 1] ^= 1;
        let (block, other) = (signed(len, &m, false), signed(len, &other, false));
        means_the_standard(&c, &l, &block, &other, checks)
    }
}
#[test]
fn the_slot_circuits_with_mu() {
    let block = signed(1, b"one", true);
    let mut other = block;
    other[16 * plane_block::B_TR + 7] ^= 1 << 63;
    let (c, l) = slot_circuit_with(&[], &SlotOptions::with_mu(28 << 8));
    assert_eq!(entries(&c), 363_715);
    means_the_standard(&c, &l, &block, &other, 3080);
    let (c, l) = wide_signature_circuit();
    assert_eq!(entries(&c), 363_715);
    means_the_standard(&c, &l, &block, &other, 3080)
}
#[test]
fn hints_and_high_bits_are_tested() {
    let (c, l) = slot_circuit_with(&[], &SlotOptions::with_mu(28 << 8));
    let with = |hints: usize, x: bool, k: bool| {
        let mut block = [0; plane_block::WORDS];
        (0..hints).for_each(|i| block[plane_block::m_word(i % 96)] |= 4 << (4 * (i / 96)));
        block[plane_block::m_word(95)] |= u64::from(x) << 61 | u64::from(k) << 60;
        solve_slot(&c, &l, &block).failed
    };
    assert_eq!((with(55, false, true), with(0, true, false)), (0, 0));
    assert!([56, 64, 311, 1536].into_iter().all(|n| with(n, false, false) > 0) && with(0, true, true) > 0)
}
/// A slot from s on has its constants multiplied by zero. It then holds any mu with no signature and a zero
/// challenge, so the party that states s must set it from the list.
#[test]
fn a_slot_past_the_count_needs_no_signature() {
    let (mut c, l) = wide_signature_circuit();
    for u in &mut c.units {
        u.rc.fill(0);
        u.input.iter_mut().for_each(|e| e.konst = 0)
    }
    for r in &mut c.gen_rows {
        [&mut r.a1, &mut r.b1, &mut r.c1, &mut r.a2, &mut r.b2, &mut r.c2]
            .into_iter()
            .for_each(|e| e.konst = 0)
    }
    let mut block = [0; plane_block::WORDS];
    block[16 * plane_block::B_TR..][..8].fill(0x0123_4567_89ab_cdef);
    let found = solve_slot(&c, &l, &block);
    assert_eq!((found.failed, masks(&found.words[l.plane_base..])), (0, vec![0; 16]))
}
/// The polynomial in the output planes of the block circuit.
fn coefficients(s: &Solved) -> impl Iterator<Item = u32> {
    let plane = |i: usize, e: usize| (s.words[expand::OUT + i / 64 + 4 * e] >> (i % 64) & 1) as u32;
    (0..256).map(move |i| (0..expand::PLANES).map(|e| plane(i, e) << e).sum())
}
#[test]
fn the_block_circuit_runs_expand_a() {
    let (c, _) = expand::block();
    assert_eq!(entries(&c), 198_690);
    for (seed, r, s) in [(1, 0, 0), (2, 5, 4)] {
        let rho = (0..4).map(|i| (expand::RHO + i, !0, u64::from_le_bytes([seed; 8])));
        let inputs: Vec<_> = rho.chain([(expand::INDEX, !0, (s + 256 * r) as u64)]).collect();
        let found = solve(&c, &inputs);
        assert_eq!((found.open.len(), found.checks, found.failed), (0, 278, 0));
        let want = mldsa::sample::expand_a_entry(&[seed; 32], r, s);
        assert!(coefficients(&found).eq(want))
    }
}
/// The block's rows on a stream of the test's own choice: values up to q - 1 are taken, values from q on are refused, the top bit of a draw
/// is dropped, and the cut lies at 24 refusals.
#[test]
fn the_block_circuit_refuses_draws_from_q_on() {
    let c = Circuit { units: vec![], ..expand::block().0 };
    let q = mldsa::ring::Q;
    for refusals in [0, 24, 25, 32, 64] {
        let draw = |i: usize| match i % 3 {
            1 if i / 3 < refusals => q - 1 + (1 << (i % 13)),
            0 => ((1 << 23) - 1) ^ 1 << (13 + i % 10),
            _ => q - 1 - i as u32 / 3,
        };
        let bytes =
            (0..expand::DRAWS).flat_map(|i| (draw(i) | (i as u32 & 1) << 23).to_le_bytes()[..3].to_vec());
        let bytes: Vec<u8> = bytes.collect();
        let stream = bytes.as_chunks().0.iter().enumerate();
        let inputs = stream.map(|(i, w)| (expand::stream_word(i), !0, u64::from_le_bytes(*w)));
        let found = solve(&c, &inputs.collect::<Vec<_>>());
        assert_eq!(found.failed == 0, refusals <= expand::CAP);
        let taken = (0..expand::DRAWS).map(draw).filter(|x| *x < q);
        assert!(refusals > expand::CAP || taken.take(256).eq(coefficients(&found)))
    }
}

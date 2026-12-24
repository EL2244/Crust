//! Where each hidden value comes from. The placement gives each random value one role. Programs and whole sessions must
//! compute, keep and open what the signing layer in the clear computes from these values, and each secret stream must
//! serve once. No test here compares pinned bytes.
mod common;

use std::collections::{BTreeMap, BTreeSet};

use common::lies::{Log, bytes, watch};
use common::view::{centred, key_vector, secret};
use common::{Group, LOPSIDED, STANDARD, batch, keygen, lucky, reshare, sign};
use harness::seed::Seeds;
use harness::{Meter, Phase};
use moulin_core::dist::{self, BLOCK, COORDINATES};
use moulin_core::field::{F3, Fp, Fq, P, Q, Scalar};
use moulin_core::fips::{Challenge, LEN_K, LEN_L, Matrix, inverse_ntt};
use moulin_core::gauss::widths::square;
use moulin_core::hash::watch::{Call, calls};
use moulin_core::lift::phase;
use moulin_core::pack::read_values;
use moulin_core::params::{FIPS_SMALL, KeyDist, Params, WIDE_SMALL};
use moulin_core::pick::pick;
use moulin_core::shamir::{Fit, lagrange, numbers};
use moulin_core::{clear, hadamard, ntt, statistic};
use moulin_mpc::channel::{Channel, Round};
use moulin_mpc::coins::Coins;
use moulin_mpc::hash::Uniform;
use moulin_mpc::mac::{Opening, Placed, Rows};
use moulin_mpc::parties::Side;
use moulin_mpc::prep::Prep;
use moulin_mpc::program::audit::{NONE, Run, Walk, play, public};
use moulin_mpc::program::{Program, Wire, Wires};
use moulin_mpc::rounds::nonces;
use moulin_mpc::testing::{World, sum, tape};
use moulin_mpc::toss::Coin;
use moulin_unaided::batch::program::BatchProgram;
use moulin_unaided::engine::{Engine, Lattice, Plain};
use moulin_unaided::keygen::program::{KeygenProgram, t_values};
use moulin_unaided::load::{self, key_claims, opened_share};
use moulin_unaided::online::{AttemptRows, PACKED};
use moulin_unaided::placement::*;
use moulin_unaided::reshare::program::ReshareProgram;
use moulin_unaided::{Crs, NAME, Secret, Task, convert, formatted};

const SEEDS: Seeds = Seeds::Fixed("provenance");

fn full() -> bool {
    std::env::var_os("FULL").is_some()
}

/// The slots of values that the placement names.
fn places(placement: &Placement, named: impl Fn(&Placement, &mut Program) -> Vec<Wires>) -> Vec<usize> {
    let mut program = Program::public(placement.layout());
    let all = named(placement, &mut program);
    all.iter()
        .flat_map(|&wires| (0..wires.len()).map(move |i| (wires, i)))
        .map(|(w, i)| program.at(w, i).0 as usize)
        .collect()
}

fn bit(x: Fp) -> u8 {
    (x.value() <= P / 2) as u8
}

fn number(bits: &[u8]) -> u64 {
    bits.iter().rev().fold(0, |x, &b| 2 * x + b as u64)
}

fn key_of(set: &Placed, r: usize, slots: &[Fp]) -> F3 {
    F3([0, 1, 2].map(|l| slots[set.key(r, l).0 as usize]))
}

fn masks_of(set: &Placed, r: usize, masks: std::ops::Range<usize>) -> impl Iterator<Item = usize> {
    masks.map(move |k| set.mask(r, k).0 as usize)
}

/// The slots of M = (m, m', m''), which hide the stored key when it is loaded.
fn loading(placement: &Placement, key: usize, product: usize) -> Vec<usize> {
    let sets = placement.rows();
    let m = (0..KEY_ROWS).flat_map(|r| masks_of(&sets[key], r, 0..3));
    let chi = (0..3).map(|l| sets[product].key(0, l).0 as usize);
    m.chain(chi).chain(places(placement, |p, program| vec![p.mac_masks(program)])).collect()
}

#[test]
fn each_slot_has_one_role() {
    let once = |placement: &Placement, mut all: Vec<usize>| {
        for set in placement.rows() {
            for r in 0..set.rows() {
                let keys = (0..3 * set.masks()).map(|k| set.key_beside(r, k / 3, k % 3).0 as usize);
                all.extend(BTreeSet::from_iter(keys).into_iter().chain(masks_of(&set, r, 0..set.masks())));
            }
        }
        let count = all.len();
        assert!(BTreeSet::from_iter(all).range(..placement.layout().fresh().end).count() == count);
    };
    for attempts in (4..=32).step_by(4) {
        let placement = Placement::batch(attempts);
        let named = |p: &Placement, program: &mut Program| {
            let mut all = vec![p.mac_masks(program), program.list(&p.copies().0)];
            for b in 0..attempts / 4 {
                all.extend(p.entry_masks(program, b).into_iter().chain(p.last_signs(program, b)));
                all.extend((0..BLOCK_RUNS).map(|j| p.block_run(program, b, j)));
            }
            all.extend(
                (0..attempts).flat_map(|a| [p.attempt_bits(program, a, 0, 764), p.noise_masks(program, a)]),
            );
            all
        };
        once(&placement, places(&placement, named));
    }
    for key in [KeyDist::Fips204, KeyDist::Wide] {
        let placement = Placement::keygen(key);
        let named = |p: &Placement, program: &mut Program| {
            let mut all = vec![p.dealt_masks(program), p.sum_masks(program), p.quotient_bits(program)];
            all.extend(p.gram_masks(program).into_iter().chain([p.test_masks(program)]));
            all.extend((0..KEY_CANDIDATES).map(|c| p.candidate_bits(program, c)));
            all.extend(if key == KeyDist::Wide {
                vec![p.key_signs(program)]
            } else {
                p.trit_sources(program).into()
            });
            all
        };
        once(&placement, places(&placement, named));
    }
    let placement = Placement::reshare();
    once(&placement, places(&placement, |p, program| vec![p.sum_masks(program), p.mac_masks(program)]));
}

/// What one attempt hides, in the clear.
struct Hidden {
    x: Vec<i64>,
    e: u64,
    candidates: [u64; 2],
}

impl Hidden {
    fn r(&self) -> Option<u64> {
        self.candidates.into_iter().find(|&r| r < P)
    }
}

fn hidden(placement: &Placement, slots: &[Fp]) -> Vec<Hidden> {
    let bits = |at: Vec<usize>| Vec::from_iter(at.into_iter().map(|slot| bit(slots[slot])));
    let mut nonces = Vec::new();
    for b in 0..placement.attempts() / 4 {
        let runs =
            bits(places(placement, |p, program| (0..21).map(|j| p.block_run(program, b, j)).collect()));
        let last = bits(places(placement, |p, program| vec![p.last_signs(program, b)[0]]));
        let run = |j: usize, g: usize| runs[BLOCK * j + g];
        let entry =
            |g| dist::entry(&std::array::from_fn(|j| run(j, g)), &std::array::from_fn(|j| run(14 + j, g)));
        let mut x = Vec::from_iter((0..BLOCK).map(entry));
        hadamard::mix(&mut x);
        nonces.extend(x.iter().zip(last).map(|(x, sign)| x * (2 * sign as i64 - 1)));
    }
    let attempt = |(a, x): (usize, &[i64])| {
        let own = bits(places(placement, |p, program| vec![p.attempt_bits(program, a, 0, 764)]));
        let e = dist::noise(
            &std::array::from_fn(|u| number(&own[46 * u..][..46])),
            own[552..676].try_into().unwrap(),
        );
        Hidden { x: x.to_vec(), e, candidates: [number(&own[676..720]), number(&own[720..])] }
    };
    nonces.chunks(COORDINATES).enumerate().map(attempt).collect()
}

/// The parties' rows are those of this set: the masks and keys are its slots, each mask carries the value due, or
/// nothing, and each MAC is the key times the mask.
fn rows_hold(set: &Placed, slots: &[Fp], rows: Vec<Rows>, carried: impl Fn(usize, usize) -> Option<Fp>) {
    let (count, width) = (set.rows(), set.masks());
    let (factors, constants) = (tape("a").uniform::<Fp>(count * width), tape("b").uniform::<Fp>(count));
    let mut due = constants.to_vec();
    for (r, k) in (0..count * width).map(|i| (i / width, i % width)) {
        let [mask, value] =
            [Rows::mask, Rows::value].map(|f| rows.iter().fold(Fp::ZERO, |x, own| x + f(own, r, k)));
        assert!(mask == slots[set.mask(r, k).0 as usize], "a kept mask is not the slot of its row");
        assert!(
            value == carried(r, k).unwrap_or(mask),
            "row {r} carries another value at mask {k} of {width}"
        );
        due[r] = due[r] + factors[width * r + k] * value;
    }
    let lift = |x: &[Fp]| Vec::from_iter(x.iter().map(|&x| F3::of(x)));
    let opened = rows.into_iter().map(|own| own.combine(lift(&factors), &lift(&constants)));
    keys_hold(set, slots, opened.collect(), |r| F3::of(due[r]));
}

/// Each row's check shares for the claim 0 sum to its key times its element.
fn keys_hold(set: &Placed, slots: &[Fp], opened: Vec<Opening>, element: impl Fn(usize) -> F3) {
    let terms = Vec::from_iter(opened.into_iter().map(Opening::check_each));
    for r in 0..set.rows() {
        let term = terms.iter().fold(F3::ZERO, |x, own| x + own[r]);
        assert!(term == key_of(set, r, slots) * element(r), "a kept key or MAC is not that of its row");
    }
}

/// The value at j of the polynomial of degree below 3 through phi.
fn extended(phi: [Fp; 3], j: usize) -> Fp {
    Fp::dot(&lagrange(&numbers(&[1, 2, 3]), Fp::from_i64(j as i64)), &phi)
}

fn attempt_holds(
    (placement, params): (&Placement, &Params),
    slots: &[Fp],
    a: usize,
    own: &Hidden,
    rows: Vec<AttemptRows>,
) {
    let (sets, attempts, r) = (placement.rows(), placement.attempts(), own.r().unwrap());
    let m = Vec::from_iter(loading(placement, BATCH_KEY, 1 + 3 * attempts).iter().map(|&slot| slots[slot]));
    let (mut test, mut mask) = (clear::slots(&own.x), m[..COORDINATES].to_vec());
    ntt::forward_each(&mut mask);
    let term =
        |b: usize, k: usize| Fp::from_i64(params.scale(b)) * test[256 * b + k] * mask[256 * b + 255 - k];
    let u = Vec::from_iter((0..256).map(|k| (0..11).fold(Fp::ZERO, |x, b| x + term(b, k))));
    test.extend(u.into_iter().chain(m[COORDINATES..][..GRAM].iter().copied()).chain([Fp::reduce(own.e + r)]));
    let cover = &sets[2 + 3 * attempts + a];
    let phi = [0, 1, 2].map(|j| slots[cover.mask(j, 0).0 as usize]);
    let mut parts = [(); 4].map(|_| Vec::new());
    for own in rows {
        parts
            .iter_mut()
            .zip([own.test, own.cells, own.digits, own.cover])
            .for_each(|(part, rows)| part.push(rows));
    }
    let [tests, cells, digits, covers] = parts;
    rows_hold(&sets[1 + 3 * a], slots, tests, |_, k| Some(test[k]));
    rows_hold(&sets[2 + 3 * a], slots, cells, |_, j| Some(Fp::from_i64((statistic::cell(r) == j) as i64)));
    rows_hold(&sets[3 + 3 * a], slots, digits, |_, _| None);
    rows_hold(cover, slots, covers, |j, _| (j > 2).then(|| extended(phi, j + 1)));
}

/// The masks of loading are the slots of M, and key row b checks (m' + d')(m_b + d_b) - (m''_b + d''_b).
fn loading_holds(placement: &Placement, slots: &[Fp], key: usize, product: usize, kept: load::Kept) {
    let (zero, d) = (vec![Fp::ZERO; KEY_WITH_MACS], tape("d").uniform::<Fp>(KEY_WITH_MACS));
    let m = Vec::from_iter(loading(placement, key, product).iter().map(|&slot| slots[slot]));
    assert!(opened_share(Fp::ONE, &zero, &kept).iter().zip(&m).all(|(&sent, &m)| sent == -m));
    let at = |i: usize| F3::at(&m, i) + F3::at(&d, i);
    let element = |b| at(KEY_ROWS) * at(b) - at(KEY_ROWS + 1 + b);
    keys_hold(&placement.rows()[key], slots, vec![key_claims(kept, &d)], element);
}

/// The walk holds, these slots neither mask an opened value nor give a sign, and the values that open with no mask.
fn unmasked(run: &Run, unread: usize, free: impl Iterator<Item = usize>) -> Vec<u64> {
    let walk = Walk::new(run).unwrap();
    assert!(walk.ordered(&run.rounds, run.rounds[0][1]..run.rounds[0][1] + unread));
    for slot in free {
        assert!(
            walk.masked[slot] == NONE && walk.sources(&[slot as u32]) == [0, 1],
            "a kept mask has served"
        );
    }
    walk.bare.iter().map(|&j| public(walk.program)[0][j].value()).collect()
}

/// The keys of all rows and their masks from these on, which later rounds read as they are.
fn bare(sets: &[Placed], masks: impl Fn(usize, usize) -> std::ops::Range<usize>) -> Vec<usize> {
    let rows = sets.iter().enumerate().flat_map(|(s, set)| (0..set.rows()).map(move |r| (s, set, r)));
    rows.flat_map(|(s, set, r)| {
        masks_of(set, r, masks(s, r)).chain((0..3).map(move |l| set.key(r, l).0 as usize))
    })
    .collect()
}

/// Puts the chosen candidates out of range and the others in range.
fn force(candidates: Vec<usize>, out: impl Fn(usize) -> bool) -> impl FnOnce(&mut [Fp]) {
    move |slots| {
        for (c, bits) in candidates.chunks(44).enumerate() {
            let small = |slot: usize| Fp::from_i64(5 + slot as i64);
            bits[40..].iter().filter(|_| out(c)).for_each(|&slot| slots[slot] = small(slot));
            let turn = bits[41 + c % 3];
            slots[turn] = if out(c) { small(turn) } else { -small(turn) };
        }
    }
}

#[test]
fn batch_programs_keep_the_values_of_the_clear_layer() {
    // Candidate c of attempt a has the number 2a + c. The patterns take first, second and no candidates.
    let patterns: [fn(usize) -> bool; 4] =
        [|_| false, |c| c % 2 == 0, |c| c % 4 == 0, |c| c < 3 || c / 2 == 6];
    let sizes = if full() { Vec::from_iter((4..=32).step_by(4)) } else { vec![4, 8] };
    let cases = sizes.into_iter().flat_map(|k| patterns.map(|out| (k, out))).chain([(32, patterns[2])]);
    for (case, (attempts, out)) in cases.enumerate() {
        let placement = Placement::batch(attempts);
        let at = places(&placement, |p, program| {
            (0..attempts).map(|a| p.attempt_bits(program, a, 676, 88)).collect()
        });
        let mut world = World::with(placement.layout(), 1, &format!("batch {case}"), force(at, out));
        let mut own = world.each(|program| BatchProgram::new(program, &placement, &FIPS_SMALL).unwrap());
        let run = play(world, |i, program| own[i].stage(program).unwrap(), |_| ());
        let (slots, kept) = (&run.world.slots, own.remove(0).keep(&run.world.programs[0]));
        let (all, product) = (hidden(&placement, slots), 1 + 3 * attempts);
        let masks = |s: usize, r: usize| match s {
            s if s == 0 || s < product && s % 3 == 0 => 0..3,
            s => 0..(s > product && r < 3) as usize,
        };
        let free = bare(&placement.rows(), masks).into_iter().chain(loading(&placement, BATCH_KEY, product));
        let ranges = all.iter().flat_map(|own| own.candidates.map(|r| (r < P) as u64));
        assert!(ranges.eq(unmasked(&run, 0, free)), "a value opens with no mask that is no range bit");
        assert!(kept.attempts.iter().map(|x| x.0).eq((0..attempts).filter(|&a| all[a].r().is_some())));
        kept.attempts
            .into_iter()
            .for_each(|(a, rows)| attempt_holds((&placement, &FIPS_SMALL), slots, a, &all[a], vec![rows]));
        loading_holds(&placement, slots, BATCH_KEY, product, kept.loaded);
    }
}

/// The key that the sources give: two trits a coefficient, or weighted signs.
fn clear_key(placement: &Placement, params: &Params, slots: &[Fp]) -> Vec<i64> {
    if params.key == KeyDist::Wide {
        let signs = places(placement, |p, program| vec![p.key_signs(program)]);
        return clear::wide_key(&Vec::from_iter(signs.iter().map(|&slot| 2 * bit(slots[slot]) as i8 - 1)));
    }
    let (third, sources) = ((P - 1) / 3, places(placement, |p, program| vec![p.trit_sources(program)[0]]));
    let (w, root) =
        (Fp::from_i64(7).pow(third), (1..3).map(|k| k * third + 1).find(|x| x % 3 == 0).unwrap() / 3);
    let trit = |a: Fp| [Fp::ONE, w, w * w].iter().position(|&u| u * a.pow(3).pow(root) == a).unwrap();
    let trits = Vec::from_iter(sources.iter().map(|&slot| [0, 1, -1][trit(slots[slot])]));
    (0..COORDINATES).map(|i| trits[i] + 3 * trits[COORDINATES + i]).collect()
}

/// A s1 + s2 over the integers, for A with centred coefficients.
fn integer_image(matrix: &Matrix, s: &[i64]) -> Vec<i64> {
    let mut t = s[LEN_L..].to_vec();
    for (j, c) in (0..30).map(|i| (i / 5, i % 5)) {
        let mut entry = Vec::from_iter((0..256).map(|i| matrix.entry(256 * j + i, c)));
        inverse_ntt(&mut entry);
        let product = clear::product(&s[256 * c..][..256], &Vec::from_iter(entry.into_iter().map(centred)));
        t[256 * j..].iter_mut().zip(product).for_each(|(t, x)| *t += x);
    }
    t
}

#[test]
fn key_programs_keep_the_values_of_the_clear_layer() {
    let (toss, field) =
        (Coin::on([1; 64], 4, [2; 64]), |x: &[i64]| Vec::from_iter(x.iter().map(|&x| Fp::from_i64(x))));
    let weights = convert::weights(&[3; 64], &[Fp::ONE; 12]);
    let converted = |set: &Placed, slots: &[Fp], base: &[Fp], opened: Opening| {
        let dot =
            |j: usize| (0..LEN_L).fold(Fp::ZERO, |x, k| x + Fp::from_i64(weights[j][k].into()) * base[k]);
        let due = Vec::from_iter((0..21).map(|j| dot(j) + slots[set.mask(j / 3, LEN_L + j % 3).0 as usize]));
        assert!(opened.shares()[..] == due);
        keys_hold(set, slots, vec![opened], |r| F3::at(&due, r));
    };
    for (params, out) in [(FIPS_SMALL, [0, 2]), (WIDE_SMALL, [1, 9])] {
        let placement = Placement::keygen(params.key);
        let at = places(&placement, |p, program| (0..6).map(|c| p.candidate_bits(program, c)).collect());
        let mut world =
            World::with(placement.layout(), 1, "key", force(at.clone(), move |c| out.contains(&c)));
        let mut own = world.each(|program| KeygenProgram::new(program, &placement, &params).unwrap());
        let run = play(world, |i, program| own[i].stage(program, &toss).unwrap(), |_| ());
        let (slots, sets, kept) =
            (&run.world.slots, placement.rows(), own.remove(0).keep(&run.world.programs[0]));
        let (s, scale) = (clear_key(&placement, &params, slots), params.scales[0].pow(2));
        let gram = clear::gram(&s, &params);
        let tested = [gram[0] / scale, gram[1..].iter().map(|x| (x / scale).pow(2)).sum()];
        let r = Vec::from_iter(
            at.chunks(44).map(|c| number(&Vec::from_iter(c.iter().map(|&slot| bit(slots[slot]))))),
        );
        let masked = r.iter().filter(|&&r| r < P).zip(tested).map(|(r, x)| (r + x as u64) % P);
        let masks = |s: usize, _| [LEN_L..LEN_L + 3, 0..3, 0..0, 0..0, 0..0][s].clone();
        let due = r.iter().map(|&r| (r < P) as u64).chain(masked);
        assert!(due.eq(unmasked(&run, DEAL_SUMS, bare(&sets, masks).into_iter())));
        // K - R, then s1 and the masks of the test mod q, the seed, the bits of the key test and t under multiples of q.
        let stored = gram.iter().map(|x| if params.key == KeyDist::Wide { *x } else { x / scale });
        let mut k = field(&Vec::from_iter(s.iter().copied().chain(stored).chain([0, 0])));
        let chi = key_of(&sets[KEYGEN_PRODUCT], 0, slots);
        let macs = Vec::from_iter((0..KEY_ROWS).flat_map(|b| (chi * F3::at(&k, b)).0));
        k.extend(chi.0.into_iter().chain(macs));
        let mb =
            (0..7).flat_map(|r| masks_of(&sets[CONVERSION], r, LEN_L..LEN_L + 3)).map(|slot| slots[slot]);
        assert!(kept.masked(&[0; convert::WIDE]).iter().copied().eq(k[..LEN_L].iter().copied().chain(mb)));
        let (seed, after, shift) = kept.seed();
        let dealt = places(&placement, |p, program| vec![p.dealt_masks(program)]);
        assert!(shift.into_iter().eq(k.iter().zip(dealt).map(|(&k, slot)| k - slots[slot])), "K - R");
        let due = Vec::from_iter((0..4).flat_map(|r| masks_of(&sets[SEED], r, 0..3)).map(|slot| slots[slot]));
        assert!(seed.shares()[..] == due);
        keys_hold(&sets[SEED], slots, vec![seed], |r| F3::at(&due, r));
        let matrix = Matrix::expand(&[5; 32]);
        let mut claims = after.claims(&matrix, &weights, &[Fp::ZERO; convert::WIDE]);
        let (t, kappa) =
            (claims.pop().unwrap(), places(&placement, |p, program| vec![p.quotient_bits(program)]));
        let kappa = kappa.chunks(20).map(|c| number(&Vec::from_iter(c.iter().map(|&slot| bit(slots[slot])))));
        let due =
            integer_image(&matrix, &s).into_iter().zip(kappa).map(|(t, kappa)| t + Q as i64 * kappa as i64);
        let opened = t.shares();
        assert!(t_values(&opened) == field(&Vec::from_iter(due)), "t + q kappa");
        keys_hold(&sets[T], slots, vec![t], |r| F3::at(&opened, r));
        converted(&sets[CONVERSION], slots, &k, claims.pop().unwrap());
        let passed =
            F3([0, 1, 2].map(|i| Fp::from_i64((i < 2 && tested[i] as u64 <= params.caps[i]) as i64)));
        assert!(claims[0].shares()[..] == passed.0);
        keys_hold(&sets[TEST_BITS], slots, claims, |_| passed);
    }
    let placement = Placement::reshare();
    let mut world = World::new(placement.layout(), 1, "reshare");
    let mut own = world.each(|program| ReshareProgram::new(program, &placement));
    let run = play(world, |i, program| own[i].stage(program, &toss).unwrap(), |_| ());
    let (slots, sets, kept) =
        (&run.world.slots, placement.rows(), own.remove(0).keep(&run.world.programs[0]));
    let (m, masks) =
        (loading(&placement, RESHARED_KEY, 3), |s: usize, _| [LEN_L..LEN_L + 3, 0..3, 0..3, 0..0][s].clone());
    assert!(unmasked(&run, DEAL_SUMS, bare(&sets, masks).into_iter().chain(m.clone())).is_empty());
    let zero = [Fp::ZERO; LEN_L];
    let base = Vec::from_iter(m.iter().map(|&slot| slots[slot]));
    converted(
        &sets[CONVERSION],
        slots,
        &base,
        convert::claims(kept.conversion, &weights, &[Fp::ZERO; 1_301], &zero),
    );
    rows_hold(&sets[SEED], slots, vec![kept.seed], |_, _| None);
    loading_holds(&placement, slots, RESHARED_KEY, 3, kept.loaded);
}

/// A meter that runs all parties on this thread, with its log.
fn watched(n: usize) -> (Meter, Log) {
    let mut meter = Meter::new(n).with_threaded_parties();
    let log = watch(&mut meter, |_, _| ());
    (meter, log)
}

fn keyed<E: Engine + Send>(crs: &mut Crs, t: usize, n: usize, set: u8) -> Group {
    lucky(|number| keygen::<E>(&mut watched(n).0, crs, (t, n), set, SEEDS, number)).unwrap()
}

/// The parties' messages of this length in a phase, as values from a byte on.
fn sent(log: &Log, phase: Phase, length: usize, from: usize) -> Vec<Vec<Fp>> {
    let log = log.borrow();
    let found =
        log.iter().filter(|(hop, message)| hop.phase == phase && hop.from_party && message.len() == length);
    found.map(|(_, message)| read_values(&message[from..])).collect()
}

fn correlation(a: &[f64], b: &[f64]) -> f64 {
    let dot = |a: &[f64], b: &[f64]| a.iter().zip(b).map(|(a, b)| a * b).sum::<f64>();
    let count = a.len().min(b.len());
    dot(a, b) / (dot(&a[..count], &a[..count]) * dot(&b[..count], &b[..count])).sqrt()
}

/// The vectors have their due deviations, alone and together, and no two vectors are correlated, nor one with its shifts.
fn apart(vectors: &[(Vec<f64>, f64)]) {
    let ratio =
        |(a, width): &(Vec<f64>, f64)| a.iter().map(|x| (x / width).powi(2)).sum::<f64>() / a.len() as f64;
    for (i, (a, width)) in vectors.iter().enumerate() {
        let alike = Vec::from_iter(vectors.iter().filter(|other| other.1 == *width).map(ratio));
        let mean = alike.iter().sum::<f64>() / alike.len() as f64;
        assert!((ratio(&vectors[i]) - 1.0).abs() < 0.2, "vector {i} has another deviation");
        assert!(
            (mean - 1.0).abs() < 0.18 / (alike.len() as f64).sqrt(),
            "the mean square is {mean} of its due size"
        );
        assert!(
            (1..=a.len() / 2).all(|lag| correlation(a, &a[lag..]).abs() < 0.25),
            "places of vector {i} are tied"
        );
        assert!(
            vectors[..i].iter().all(|(b, _)| correlation(a, b).abs() < 0.15),
            "vector {i} follows another"
        );
    }
}

#[test]
fn sessions_open_the_values_of_the_clear_layer() {
    sessions::<Plain>(3, STANDARD, &[4, 4, 32], None);
    sessions::<Plain>(2, LOPSIDED, &[8], None);
    sessions::<Plain>(2, STANDARD, &[32], Some(3));
    if full() {
        sessions::<Plain>(41, STANDARD, &[4, 8], None);
    }
}

#[test]
fn sessions_on_the_lattice_engine_open_them_too() {
    sessions::<Lattice>(2, STANDARD, if full() { &[4, 4, 32] } else { &[4, 4] }, None);
    if full() {
        sessions::<Lattice>(5, LOPSIDED, &[8], None);
    }
}

/// The slots of a batch. Each signer's upload is formed again from its seeds, and must be the message that it sent.
fn uploaded<E: Engine>(crs: &Crs, group: &Group, placement: &Placement, number: u64, log: &Log) -> Vec<Fp> {
    let log = log.borrow();
    let at = |party: usize, from_party: bool, k: usize| {
        &log.iter().filter(|(hop, _)| (hop.party, hop.from_party) == (party, from_party)).nth(k).unwrap().1
    };
    let task = Task::read(NAME, at(0, false, 0)).unwrap();
    let shares = task.signers.iter().enumerate().map(|(place, &index)| {
        let (i, keys) = (index as usize - 1, Secret::new(vec![0; 32 * task.signers.len()]));
        let mut channel = Channel::party(task.clone(), 0, place, keys, Some(*group.key.crs_seed()));
        channel.send(Round::new(nonces(Side::Signers), vec![at(i, true, 0).clone()]));
        channel.receive(at(i, false, 1)).unwrap();
        let mut coins = Coins::new(group.identities[i].coin_secret(), &SEEDS.get("batch", i, number));
        coins.derive(&channel.sid);
        let mut prep = Prep::<E>::new(placement.layout());
        assert!(prep.upload(crs, &channel, &coins).unwrap().concat() == *at(i, true, 1));
        Vec::from_iter(placement.layout().fresh().map(|slot| prep.program.share(Wire::slot(slot))))
    });
    sum(&Vec::from_iter(shares))
}

/// Batches of these sizes on T of T + 1 parties, each with one request on all its attempts. With a number, they start
/// at the first batch from there on that has a void attempt before its last three.
fn sessions<E: Engine + Send>(t: usize, set: u8, sizes: &[usize], void: Option<u64>) {
    let (mut crs, signers) = (Crs::new(), Vec::from_iter((1..=t as u8 + 1).filter(|&i| i != 2)));
    let group = keyed::<E>(&mut crs, t, t + 1, set);
    let params = group.committee.params(t).unwrap();
    let (s, k, key) = (secret(&group, &signers), key_vector(&group, &signers), &group.key.key);
    let (mut earlier, mut last, mut made) = (BTreeSet::new(), Vec::<Fp>::new(), 0);
    let mut left = |n| batch::<E>(&mut watched(t + 1).0, &mut crs, &group, &signers, 32, SEEDS, n).unwrap();
    let first =
        void.map_or(0, |from| (from..from + 60).find(|&n| left(n).coordinator.left()[28] != 28).unwrap());
    for (&attempts, number) in sizes.iter().zip(first..) {
        let ((mut meter, log), placement) = (watched(t + 1), Placement::batch(attempts));
        let mut ready =
            batch::<E>(&mut meter, &mut crs, &group, &signers, attempts as u8, SEEDS, number).unwrap();
        // The slots repeat no more often than chance allows.
        let (sets, fresh) = (placement.rows(), placement.layout().fresh().end);
        let slots = uploaded::<E>(&crs, &group, &placement, number, &log);
        assert!(slots.iter().filter(|x| !earlier.insert(x.value().min(P - x.value()))).count() < 6);
        // If one slot were a fixed multiple of another, both would change by one factor between two batches.
        let factors = BTreeSet::from_iter(slots.iter().zip(&last).map(|(&a, b)| (a * b.inv()).value()));
        assert!(last.len() != fresh || factors.len() + 2 > fresh, "two slots keep their ratio");
        last.clone_from(&slots);
        let all = hidden(&placement, &slots);
        let live = Vec::from_iter((0..attempts).filter(|&a| all[a].r().is_some()));
        assert!(ready.coordinator.left().iter().map(|&a| a as usize).eq(live.iter().copied()));
        let again =
            batch::<E>(&mut watched(t + 1).0, &mut crs, &group, &signers, attempts as u8, SEEDS, number);
        let mut kept = again.unwrap().signers;
        for &a in &live {
            let rows = kept.iter_mut().map(|signer| signer.attempts_mut()[a].take().unwrap().rows).collect();
            attempt_holds((&placement, &params), &slots, a, &all[a], rows);
        }
        // Loading opens K - M. Then all attempts meet one message.
        let loaded = sum(&sent(&log, Phase::Offline, bytes(KEY_WITH_MACS + PACKED * live.len()), 0));
        let m = loading(&placement, BATCH_KEY, 1 + 3 * attempts);
        assert!((0..KEY_WITH_MACS).all(|i| loaded[i] == k[i] - slots[m[i]]), "K - M");
        let shares = |a: usize| {
            Vec::from_iter(ready.signers.iter().map(|p| p.attempts()[a].as_ref().unwrap().y.to_vec()))
        };
        let y = Vec::from_iter(
            live.iter().map(|&a| (shares(a), ready.coordinator.public_nonce(a as u8).unwrap())),
        );
        let key_shares = Vec::from_iter(ready.signers.iter().map(|p| p.key_share().to_vec()));
        let numbers = ready.coordinator.left();
        let signatures = sign(&mut meter, &mut ready, &numbers, b"message").unwrap();
        let [w, v, check, z] =
            [PACKED, 1, 3, LEN_L].map(|n| sum(&sent(&log, Phase::Online, bytes(n * live.len()), 0)));
        let (mu, mut dithers, mut signed) =
            (key.mu(&formatted(b"", b"message").unwrap()), Vec::new(), Vec::new());
        for (i, &a) in live.iter().enumerate() {
            let ((shares, public), own, w) = (&y[i], &all[a], &w[PACKED * i..][..PACKED]);
            let digits = (0..256).flat_map(|r| masks_of(&sets[3 + 3 * a], r, 0..3)).map(|slot| slots[slot]);
            let masked = &loaded[KEY_WITH_MACS + PACKED * i..][..PACKED];
            assert!(
                digits.enumerate().all(|(j, mask)| w[j] == masked[j] + mask),
                "w under the masks of its rows"
            );
            // The nonce mod q is the scaled x plus the dithers. Its second part follows from w, to within rounding.
            let mut y =
                Vec::from_iter((0..LEN_L).map(|j| shares.iter().fold(public[j], |x, own| x + own[j])));
            let (ay, open) = (key.matrix().times(&y), key.matrix().times(&public[..LEN_L]));
            let rounded =
                |j: usize| (w[j / 2].value() >> (21 * (j % 2))) + phase(open[j] + public[LEN_L + j]) as u64;
            let w = Vec::from_iter((0..LEN_K).map(|j| rounded(j) as u16 & 0x3fff));
            y.extend((0..LEN_K).map(|j| Fq::reduce((w[j] as u64 * Q as u64 + (1 << 13)) >> 14) - ay[j]));
            let error = |g: usize| {
                centred(y[g]) as f64 - own.x[g] as f64 * params.lift(g) as f64 * Q as f64 / P as f64
            };
            for (part, range) in [0..LEN_L, LEN_L..COORDINATES].into_iter().enumerate() {
                let one = 13.2 * 13.2 * square(params.dithers[part]) as f64 / (P as f64).powi(2);
                let width =
                    (t as f64 * one + (part * (t + 1)) as f64 * (Q as f64 / 16_384.0).powi(2) / 12.0).sqrt();
                dithers.push((range.map(error).collect(), width));
            }
            let pick = pick(&ready.coordinator.loaded().table, params.margin, &mu, &w).unwrap();
            let (u, gram) = (clear::cross(&params, &own.x, &s), clear::gram(&s, &params));
            assert!(v[i] == statistic::plain(&pick.c, &pick.cc, &u, &gram, own.e, own.r().unwrap()), "v");
            // The check value is the cell row's key times b - 1, and the cover is each row's key times its extension.
            let (accepts, cover) =
                (clear::accepts(&params, v[i], own.r().unwrap()), &sets[2 + 3 * attempts + a]);
            let delta = if accepts { F3::ZERO } else { F3::ZERO - key_of(&sets[2 + 3 * a], 0, &slots) };
            let phi = F3([0, 1, 2].map(|j| slots[cover.mask(j, 0).0 as usize]));
            assert!(F3::at(&check, i) == delta - phi, "delta - phi");
            let terms =
                Vec::from_iter((0..429).map(|r| key_of(cover, r, &slots).scale(extended(delta.0, r + 1))));
            let shifts = Vec::from_iter(key_shares.iter().map(|share| Challenge::of(&pick.c).times(share)));
            let mut powers = vec![Fp::ONE; 429];
            for j in 0..LEN_L {
                let plain: u64 = (0..t).map(|p| (shares[p][j] + shifts[p][j]).value() as u64).sum();
                powers.iter_mut().enumerate().for_each(|(r, x)| {
                    *x = if j % 427 == 0 { Fp::ONE } else { *x * Fp::reduce(r as u64 + 1) };
                });
                let covered = (0..429).fold(Fp::reduce(plain), |x, r| x + powers[r] * terms[r].0[j / 427]);
                assert!(z[LEN_L * i + j] == covered, "the response under its cover");
            }
            let shift = (0..5).flat_map(|b| clear::product(&pick.c, &s[256 * b..][..256])).zip(pick.offset());
            let z = Vec::from_iter(
                shift.zip(&y).map(|((cs, offset), &y)| centred(y + Fq::from_i64(cs + offset))),
            );
            let w1 = Vec::from_iter(pick.w1.iter().map(|&x| x as i64));
            signed.extend(key.signature(&mu, &pick.ctilde, &z, &w1).filter(|_| accepts));
        }
        assert!(signed == signatures, "{} signatures for {}", signatures.len(), signed.len());
        made += signed.len();
        apart(&dithers);
    }
    println!("{t} signers made {made} signatures");
    assert!(made > 0);
}

/// The coefficients of degree 1 to T - 1 of the polynomials through the stored shares.
fn coefficients<F: Scalar>(group: &Group, part: impl Fn(&moulin_unaided::Share) -> Vec<F>) -> Vec<Vec<F>> {
    let (t, indices) = (group.committee.threshold(), group.committee.indices());
    let all =
        Fit::coefficients(&indices, t - 1).open(&Vec::from_iter(group.shares.iter().flat_map(part))).unwrap();
    (1..t).map(|d| all.iter().skip(d).step_by(t).copied().collect()).collect()
}

#[test]
fn dealt_shares_and_wide_masks_are_fresh() {
    // The coefficients are the values of the stream in turn, from degree T - 1 down.
    let (values, drawn) = (tape("values").uniform::<Fp>(9), tape("deal").uniform::<Fp>(27));
    let points = convert::share_out(&values, 4, 6, &mut tape("deal")).unwrap();
    let rows = Vec::from_iter(points.iter().flat_map(|point| point.to_vec()));
    let all = Fit::coefficients(&[1, 2, 3, 4, 5, 6], 3).open(&rows).unwrap();
    assert!(
        (0..36).all(|i| all[i] == if i % 4 == 0 { values[i / 4] } else { drawn[9 * (3 - i % 4) + i / 4] })
    );
    let converted = |log: &Log| sum(&sent(log, Phase::Keygen, bytes(1_301), 0));
    for set in [STANDARD, LOPSIDED] {
        let (mut crs, (mut meter, log)) = (Crs::new(), watched(12));
        let old = lucky(|n| {
            keygen::<Plain>(&mut meter, &mut crs, (3, 5), set, SEEDS, n).inspect_err(|_| log.take().clear())
        });
        let old = old.unwrap();
        let new = reshare::<Plain>(&mut meter, &mut crs, &old, &[1, 3, 4], (5, 7), SEEDS, 0).unwrap();
        let centre =
            |x: Vec<Fq>| (Vec::from_iter(x.into_iter().map(|x| centred(x) as f64)), Q as f64 / 12f64.sqrt());
        let (mut seen, mut mod_q) = (BTreeSet::new(), Vec::new());
        for group in [&old, &new] {
            let all = coefficients(group, |share| share.mod_p().to_vec()).concat();
            assert!(
                all.iter().all(|x| seen.insert(x.value().min(P - x.value()))),
                "a coefficient mod P repeats"
            );
            mod_q.extend(coefficients(group, |share| share.mod_q().to_vec()).into_iter().map(centre));
        }
        // Conversion opens s1 less the sum of all signers' wide masks. In a resharing its two parts add up to this.
        let s = secret(&old, &[1, 2, 3]);
        let wide = |sums: Vec<Fp>, n: f64| {
            (
                Vec::from_iter((0..LEN_L).map(|i| (s[i] - sums[i].centred()) as f64)),
                n.sqrt() * 2f64.powf(36.865),
            )
        };
        let moved = sum(&sent(&log, Phase::Reshare, bytes(KEY_WITH_MACS + 1_301), 0));
        mod_q.push(wide(converted(&log), 5.0));
        mod_q.push(wide((0..LEN_L).map(|i| moved[i] + moved[KEY_WITH_MACS + i]).collect(), 3.0));
        // The 21 masks of the test mod q open under wide masks of their own.
        let (placement, opened) = (Placement::keygen(old.committee.params(3).unwrap().key), converted(&log));
        let (rows, length) = (&placement.rows()[CONVERSION], bytes(placement.layout().fresh().end));
        let slots = sum(&sent(&log, Phase::Keygen, 4 * 128 + length + 4 * 1_568, 4 * 128));
        let more = (0..21).map(|j| slots[rows.mask(j / 3, LEN_L + j % 3).0 as usize] - opened[LEN_L + j]);
        let all = (0..LEN_L).map(|i| Fp::from_i64(s[i]) - opened[i]).chain(more).map(|x| x.centred().abs());
        let all = Vec::from_iter(all);
        assert!(
            BTreeSet::from_iter(&all).len() == 1_301
                && all[LEN_L..].iter().all(|x| (1 << 24..1 << 42).contains(x))
        );
        apart(&mod_q);
    }
}

/// A key, two batches with one request each, and a resharing. It gives the log and the live attempts.
fn life<E: Engine + Send>(t: usize, n: usize, attempts: [u8; 2]) -> (Log, usize) {
    let (mut crs, (mut meter, log), signers) = (Crs::new(), watched(2 * n), Vec::from_iter(1..=t as u8));
    let (group, mut live) = (keygen::<E>(&mut meter, &mut crs, (t, n), STANDARD, SEEDS, 0).unwrap(), 0);
    for (number, count) in attempts.into_iter().enumerate() {
        let mut ready =
            batch::<E>(&mut meter, &mut crs, &group, &signers, count, SEEDS, number as u64).unwrap();
        let left = ready.coordinator.left();
        live += left.len();
        sign(&mut meter, &mut ready, &left, b"message").unwrap();
    }
    reshare::<E>(&mut meter, &mut crs, &group, &signers, (t, n), SEEDS, 0).unwrap();
    (log, live)
}

/// The name of a keyed call: its label, and the name of the draw.
fn name(call: &Call) -> Option<String> {
    let draw = call.label == "u/draw";
    let step = if draw || call.label == "u/coins" { &call.parts[if draw { 1 } else { 3 }][..] } else { b"" };
    let own = call.label == "u/nonce" && call.parts.len() > 5;
    (call.prf || draw).then(|| {
        let purpose = call.label["u/".len()..].trim_end_matches("-pad");
        format!("{purpose} {}{}", String::from_utf8_lossy(step), if own { "own" } else { "" })
    })
}

#[test]
fn each_secret_stream_serves_once() {
    /// With carries each of the four sessions opens one more pad for each pair.
    fn count<E: Engine + Send>(t: usize, n: usize, attempts: [u8; 2], carries: usize) {
        let ((_, live), all) = calls(|_| false, || life::<E>(t, n, attempts));
        let mut inputs = BTreeMap::<_, (String, usize)>::new();
        for call in &all {
            name(call).into_iter().for_each(|name| inputs.entry(call.input).or_insert((name, 0)).1 += 1);
        }
        let mut streams = BTreeMap::<_, usize>::new();
        for (name, opened) in inputs.into_values() {
            let own = ["draw", "coins", "nonce own"].iter().any(|own| name.starts_with(own));
            assert_eq!(
                opened,
                if own { 1 } else { 2 },
                "{name}: a party's own stream opens once, and a pair's at both ends"
            );
            *streams.entry(name).or_default() += 1;
        }
        println!("{streams:?}");
        // Parties in all sessions and those that compute, pairs of all parties and of signers, and keyed directions.
        let (all, computing, nn, tt) = (2 * n + 3 * t, n + 3 * t, n * (n - 1) / 2, t * (t - 1) / 2);
        let due = [
            ("nonce own", all),
            ("coins early", all),
            ("coins dither", all),
            ("coins check", all),
            ("draw engine", 4 * computing),
            ("draw dither", 8 * t * live),
            ("draw deal", 2 * (n + t)),
            ("draw wide", 5 * (n + t)),
            ("draw kem", 4 * nn + 2 * t * n),
            ("draw piece", 5 * n + 9 * t),
            ("draw toss-rnd", 5 * n + 9 * t),
            ("draw check-rnd", 2 * n + 4 * t),
            ("pair ", 4 * nn + 2 * t * n),
            ("encrypt ", 2 * nn + t * n),
            ("stored ", 2 * nn),
            ("prep ", 15 * nn + (2 * 9 + 3) * tt + carries * (nn + 3 * tt)),
            ("load ", nn + 3 * tt),
            ("share ", 2 * tt),
            ("nonce ", 2 * tt),
            ("reveal ", 2 * nn + 2 * tt),
            ("check ", 2 * nn + 4 * tt),
            ("online ", 8 * tt),
        ];
        due.iter().for_each(|&(name, count)| assert_eq!(streams[name], count, "{name}"));
    }
    count::<Lattice>(2, 3, if full() { [4, 32] } else { [4, 4] }, 0);
    if full() {
        count::<Plain>(17, 18, [4, 8], 0)
    } else {
        count::<Plain>(5, 6, [4, 8], 0)
    }
    #[cfg(feature = "carries")]
    {
        count::<moulin_unaided::engine::Carried>(2, 3, [4, 4], 1);
        count::<moulin_unaided::engine::PlainCarried>(5, 6, [4, 8], 1);
    }
}

/// In round 3 the shares of opened slots follow the digits, and each leaves under the pad. A resharing opens none.
#[cfg(feature = "carries")]
#[test]
fn each_share_of_an_opened_slot_leaves_under_a_pad() {
    let run = |turned: bool| {
        let life = || life::<moulin_unaided::engine::PlainCarried>(3, 3, [4, 4]);
        calls(move |call| turned && call.prf && call.label == "u/prep", life).0.0.take()
    };
    // In key generation the opening of toss 4 comes first, with a tag for each other party.
    let toss = moulin_mpc::wire::len(&moulin_mpc::rounds::toss(4).entry) + 2 * 32;
    let forms =
        [(Placement::keygen(FIPS_SMALL.key), toss), (Placement::batch(4), 0)].map(|(placement, before)| {
            let digits = before + moulin_mpc::carries::form(placement.layout().products().len(), 3).len();
            (digits, digits + bytes(placement.layout().shown_count()))
        });
    let (base, other, mut padded) = (run(false), run(true), 0);
    for ((hop, a), (_, b)) in base.iter().zip(&other) {
        assert!(hop.from_party || a == b, "the pads cancel in each sum");
        if let Some(&(digits, _)) = forms.iter().find(|form| hop.from_party && form.1 == a.len()) {
            let [x, y] = [a, b].map(|message| read_values::<Fp>(&message[digits..]));
            assert!(
                a[..digits] == b[..digits] && x.iter().zip(&y).all(|(x, y)| x != y),
                "a share has no pad"
            );
            padded += 1;
        }
    }
    assert_eq!(padded, 3 * 3);
}

#[test]
fn each_share_leaves_under_a_pad() {
    let run = |turned: &'static [&str]| {
        calls(|call| call.prf && turned.contains(&&call.label[..]), || life::<Plain>(3, 3, [4, 4])).0.0.take()
    };
    let (base, other) = (run(&[]), run(&["u/prep", "u/load", "u/reveal", "u/online"]));
    let mut padded = 0;
    for ((hop, a), (_, b)) in base.iter().zip(&other) {
        if a != b {
            assert!(hop.from_party, "the pads cancel in each sum");
            // Three rounds hold more than the padded values: two lists for tests on dealt shares, and tags.
            let (tags, list) = (a.len() == bytes(21) + 3 * 32, a.len() == bytes(1_560) + 61);
            let (end, inner) =
                (a.len() - 96 * tags as usize - 61 * list as usize, if padded < 3 { 33..66 } else { 0..0 });
            for part in [0..inner.start, inner.end..end] {
                let [a, b] = [a, b].map(|message| read_values::<Fp>(&message[part.clone()]));
                assert!(a.iter().zip(&b).all(|(a, b)| a != b), "a share has no pad");
            }
            padded += 1;
        }
    }
    // Programs take 14, 8 and 2 rounds. Then come a loading or conversion, two reveals, and four online rounds.
    assert_eq!(padded, 3 * (14 + 1 + 2 + 2 * (8 + 1 + 4) + 2 + 1 + 2));
    // The pads on the nonce and on the share of s1 mod q move what a signer keeps, and not the sums.
    let (mut crs, signers) = (Crs::new(), [1, 2, 3]);
    let group = keyed::<Plain>(&mut crs, 3, 3, STANDARD);
    let [a, b] = [false, true].map(|turn| {
        let pad = move |call: &Call| {
            turn && call.parts.len() == 5
                && ["u/nonce", "u/share"].contains(&call.label.trim_end_matches("-pad"))
        };
        calls(pad, || batch::<Plain>(&mut watched(3).0, &mut crs, &group, &signers, 4, SEEDS, 0).unwrap())
            .0
            .signers
    });
    let live = (0..4).find(|&i| a[0].attempts()[i].is_some()).unwrap();
    let parts: [fn(&moulin_unaided::Prepared, usize) -> &[Fq]; 2] =
        [|p, _| p.key_share(), |p, i| &p.attempts()[i].as_ref().unwrap().y];
    for part in parts {
        let moved = |p: usize, j: usize| part(&a[p], live)[j] - part(&b[p], live)[j];
        assert!((0..3).all(|p| (0..LEN_L).filter(|&j| centred(moved(p, j)).abs() < 100).count() < 3));
        assert!((0..LEN_L).all(|j| centred(moved(0, j) + moved(1, j) + moved(2, j)).abs() < 4));
    }
}

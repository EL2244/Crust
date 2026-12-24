use num_bigint::{BigInt, BigUint};
use sha3::{Digest, Sha3_256};

use super::super::super::stated::{PM, RUN};
use super::*;
use crate::engine::relations::cut_form;
use crate::engine::sample::big;
use crate::engine::tests::fifths;
use crate::field::P;
use crate::gather::Gather;
use crate::parties::Parties;
use crate::task::Kind;
use crate::testing::tape;
use crate::wire::write_values;

fn large(x: I192) -> BigInt {
    BigInt::from_signed_bytes_le(&x.0.map(u64::to_le_bytes).concat())
}

fn small(x: &BigInt) -> I192 {
    let mut words = ((x + (BigInt::from(1) << 192u32)) % (BigInt::from(1) << 192u32)).to_u64_digits().1;
    words.resize(3, 0);
    I192([words[0], words[1], words[2]])
}

fn modulo(x: &BigInt, m: &BigInt) -> BigInt {
    ((x % m) + m) % m
}

fn residues(values: &[BigInt]) -> Residues {
    let mut out = Residues::zero(Modulus::Q1, values.len());
    for (g, i) in (0..4).flat_map(|g| (0..values.len()).map(move |i| (g, i))) {
        out.row_mut(g)[i] = small(&modulo(&values[i], &PRIMES[g].value.into())).0[0];
    }
    out
}

/// Values below Q1 from a tape.
fn uniform(name: &str) -> Vec<BigInt> {
    let mut stream = tape(name);
    Vec::from_iter(
        (0..N).map(|_| BigInt::from(BigUint::from_bytes_le(&stream.bytes::<32>())) % large(MODULUS)),
    )
}

#[test]
fn the_offset_and_the_digit_are_exact_at_the_edges_of_cells() {
    let (q, random) = (large(MODULUS), uniform("digits"));
    for t in 1..=128u64 {
        assert_eq!(large(offset(t as usize)), &q / (2 * t));
        let edges = (1..t).flat_map(|k| [-2, -1, 0, 1].map(|d| (&q * k + t - 1) / t + d));
        let ends = [BigInt::from(0), BigInt::from(1), &q - 2, &q - 1];
        for y in edges.chain(ends).chain(random[..50].iter().cloned()) {
            assert_eq!(BigInt::from(digit(small(&y), t)), &y * t / &q, "{t} parties at {y}");
        }
    }
}

/// The terms of t parties whose sum is sp. In most coefficients all terms but the first lie at the edge of a cell.
fn terms(t: usize, sp: &[BigInt]) -> Vec<Vec<BigInt>> {
    let q = large(MODULUS);
    let mut terms = Vec::from_iter((0..t).map(|place| uniform(&format!("term {place}"))));
    for (place, i) in (1..t).flat_map(|place| (0..N).map(move |i| (place, i))) {
        let edge = (&q * ((i + place * (i / t)) % t) + t - 1) / t;
        match i % 5 {
            0 => {}
            1 | 2 => terms[place][i] = edge,
            _ => terms[place][i] = modulo(&(edge - 1), &q),
        }
    }
    for i in 0..N {
        let rest: BigInt = (1..t).map(|place| &terms[place][i]).sum();
        terms[0][i] = modulo(&(&sp[i] - rest), &q);
    }
    terms
}

/// The number of coefficients at which the kept values, less Q1 times the carry, miss sp mod P.
fn misses(t: usize, sp: &[BigInt]) -> usize {
    let (zero, mut sums, mut kept) =
        (Residues::zero(Modulus::Q1, N), vec![0u64; N], vec![BigInt::from(0); N]);
    for (place, term) in terms(t, sp).iter().enumerate() {
        let (of, mut digits) = (if place == 0 { offset(t) } else { I192::ZERO }, Vec::new());
        let pm = (zero.clone(), Secret::new(vec![0; N]));
        let own = keep(residues(term), &vec![0; N], &pm, of, t, &mut digits);
        (0..N).for_each(|i| sums[i] += digits[i] as u64);
        (0..N).for_each(|i| kept[i] += own[i]);
    }
    let miss = |i: usize| {
        let carry = sums[i].div_ceil(t as u64);
        assert!(carry < t as u64);
        modulo(&(&kept[i] - large(MODULUS) * carry - &sp[i]), &P.into()) != BigInt::from(0)
    };
    (0..N).filter(|&i| miss(i)).count()
}

#[test]
fn terms_with_a_small_sum_give_it_back_at_the_bound_of_lemma_1() {
    for t in [2, 3, 7, 17, 128] {
        let bound = large(MODULUS) / (4 * t);
        let within = Vec::from_iter((0..N).map(|i| &bound * (i as i64 % 3 - 1)));
        assert_eq!(misses(t, &within), 0, "{t} parties");
        // The control: a sum of three quarters of a cell is read falsely at some coefficients.
        let beyond = Vec::from_iter((0..N).map(|i| &bound * 3 * (i as i64 % 3 - 1)));
        assert!(misses(t, &beyond) > 0, "{t} parties");
    }
}

/// Ciphertext 0 is 1 and the secrets are 0, so dp is the other ciphertext and ds is 0. The digits and shares are those
/// of the text, with the mask of each pair, the own products, and the offset at place 0 alone. The last pair is a
/// square whose slots all open.
#[test]
fn send_gives_the_digits_and_shares_of_the_text() {
    let layout = Layout::new(3, &[[0, 1], [0, 2], [0, 0]], &[(2, 0..N)], 3, 4);
    let (draws, mut crs, q) = (Draws::fresh(tape("edge")), Crs::new(), large(MODULUS));
    crs.expand_for(None, &[1, 2, 3], &layout);
    let (mut ct, mut phases) = (vec![Residues::zero(Modulus::Q1, N); 3], vec![0i64; 3 * N]);
    (0..4).for_each(|g| ct[0].row_mut(g)[0] = 1);
    phases[0] = 1 << 50;
    (N..3 * N).for_each(|i| phases[i] = (i as i64 - 30_000) << 35);
    let pm = [0, 1, 2].map(|p| Vec::from_iter(big(&draws, "pm", p, fifths(PM), N).iter().map(|&x| large(x))));
    let own = |p: usize, i: usize| BigInt::from(phases[N * ((1 + p) % 3) + i]) << 50;
    // At place 0 the term plus the offset lies one step under the edge of a cell or on it, in the first two pairs.
    let edge = |i: usize| (&q * (1 + i % 2) + 2) / 3 - i.is_multiple_of(3) as u8;
    let public = |p: usize, i: usize| match p {
        2 => BigInt::from((i == 0) as u8),
        _ => edge(i) - &q / 6 - &pm[p][i] + own(p, i),
    };
    (0..2).for_each(|p| ct[1 + p] = residues(&Vec::from_iter((0..N).map(|i| public(p, i)))));
    for place in 0..2 {
        let setting = Setting { seed: None, layout: layout.clone(), parties: vec![1, 2, 3], place };
        let pairs = Pairs::new(place, &vec![0; N], &vec![0; N]);
        let (field, shares) = send(&setting, &crs, &draws, &ct, &phases, pairs);
        let (sent, of) = (carries::read(&field, 3 * N, 3), if place == 0 { &q / 6 } else { BigInt::from(0) });
        for p in 0..3 {
            let added = |i| if place == 0 { public(p, i) + &of } else { BigInt::from(0) };
            let lifted = |i| modulo(&(added(i) + &pm[p][i] - own(p, i)), &q);
            assert!((0..N).all(|i| BigInt::from(sent[N * p + i]) == lifted(i) * 3 / &q));
            let kept = |i| small(&modulo(&(lifted(i) - &of - &pm[p][i] + own(p, i)), &P.into())).low_i64();
            assert!(shares[N * p..N * (p + 1)] == slots(&Vec::from_iter((0..N).map(kept)))[..]);
        }
        // At place 1 the digits of the last pair show the sign of its mask.
        assert!(place == 0 || sent[2 * N..].iter().filter(|&&digit| digit == 2).count() > N / 3);
    }
}

#[test]
fn slots_are_those_of_the_modulus_times_the_carries() {
    let carries = Vec::from_iter((0..2 * N as u64).map(|i| i * i % 128));
    let times = |k: &u64| small(&(large(MODULUS) * k % P)).low_i64();
    let due = |p: usize| slots(&Vec::from_iter(carries[N * p..N * (p + 1)].iter().map(times))).to_vec();
    assert!(Carried::slots(128, &carries) == [due(0), due(1)].concat());
}

fn layout() -> Layout {
    Layout::new(3, &[[0, 1], [1, 2], [2, 2]], &[(2, 5..100), (2, 200..300)], 3, 0)
}

type Sent = Result<(Data, Secret<Vec<Fp>>), Abort>;

/// Rounds 1 to 3 at three parties, with a change of Ko's first value and of the last party's engine before round 3.
/// The first places add and take away one pad on Ko, as many as pads says.
fn multiplied(moved: u128, pads: usize, change: fn(&mut Lattice)) -> Vec<Sent> {
    let (mut crs, signers) = (Crs::new(), vec![1, 2, 3]);
    crs.expand_for(None, &signers, &layout());
    let draws = |place: usize, step: &str| Draws::fresh(tape(&format!("{step} {place}")));
    let carry = |step: Step, data: &[Data]| {
        let parties = Parties { kind: Kind::KeyGen, signers: signers.clone(), new: 0 };
        let mut gather = Gather::new(Carried::fields(step, &layout(), 3), parties);
        data.iter().enumerate().for_each(|(place, data)| gather.take(place, &data.concat()).unwrap());
        gather.close(Vec::new()).0
    };
    let upload = |place| {
        let setting = Setting { seed: None, layout: layout(), parties: signers.clone(), place };
        let (engine, data, _) = Carried::upload(&crs, setting, draws(place, "upload"));
        (engine, data)
    };
    let (mut engines, data): (Vec<_>, Vec<_>) = (0..3).map(upload).unzip();
    let landed = carry(Step::Upload, &data);
    let key = |(place, engine): (usize, &mut Carried)| {
        let mut pad = KeyPad::zero();
        if place < pads {
            pad.add(&mut tape("pad"), place == 1);
        }
        engine.joint_key(&landed, 0, draws(place, "key"), &pad)
    };
    let mut data = Vec::from_iter(engines.iter_mut().enumerate().map(key));
    let mut values = crate::wire::read_long(cut_form(KEY_CUT), &data[0][0]);
    values[0] = (values[0] + moved) % (1 << 77);
    data[0][0].clear();
    crate::wire::write_long(cut_form(KEY_CUT), &mut data[0][0], &values);
    let (landed, toss) = (carry(Step::JointKey, &data), Coin::on([7; 64], 1, [1; 64]));
    change(&mut engines[2].0);
    let multiply = |(place, engine): (usize, &mut Carried)| {
        let sent = engine.multiply(&crs, &landed, 0, &toss, draws(place, "multiply"));
        assert!(sent.is_err() || engine.0.ym.is_empty(), "ym is erased");
        sent
    };
    engines.iter_mut().enumerate().map(multiply).collect()
}

#[test]
fn e1_and_the_own_e2_come_before_any_digit() {
    let ends = |sent: Vec<Sent>| Vec::from_iter(sent.into_iter().map(Result::err));
    let (refused, passed) = ([Some(Abort::JointKey); 3], [None; 3]);
    // The bound 3 b_key is 10.1 units of the cut on the rest. On the quotient 7,047 * 2^50 units are 1.5 times it.
    for (moved, due) in
        [(1 << 8, refused), (15, refused), (3, passed), (7_047 << 50, refused), (2_349 << 50, passed)]
    {
        assert_eq!(ends(multiplied(moved, 2, |_| ())), due, "{moved}");
    }
    assert_eq!(ends(multiplied(0, 1, |_| ())), refused);
    assert_eq!(ends(multiplied(0, 2, |e| e.e0[0] += 1 << 20)), [None, None, Some(Abort::OwnProjection)]);
}

/// On zero secrets place 0 lifts each value three steps above or below the edge of digit 1, just if it adds pm of its
/// pair in full.
fn at_the_edge(count: usize) -> Vec<u8> {
    let pairs = Vec::from_iter((1..=count).map(|j| [0, j]));
    let (layout, draws) = (Layout::new(count + 1, &pairs, &[], 3, 0), Draws::fresh(tape("mask 0")));
    let (mut crs, mut ct) =
        (Crs::new(), vec![residues(&Vec::from_iter((0..N).map(|i| u8::from(i == 0).into())))]);
    for p in 0..count {
        let (pm, step) =
            (big(&draws, "pm", p, fifths(PM), N), |i: usize| if i.is_multiple_of(3) { 3 } else { -3 });
        ct.push(residues(&Vec::from_iter((0..N).map(|i| large(offset(3)) + step(i) - large(pm[i])))));
    }
    crs.expand_for(None, &[1, 2, 3], &layout);
    let setting = Setting { seed: None, layout, parties: vec![1, 2, 3], place: 0 };
    send(&setting, &crs, &draws, &ct, &vec![0; (count + 1) * N], Pairs::new(0, &vec![0; N], &vec![0; N])).0
}

#[test]
fn each_pair_takes_its_own_mask() {
    let digits = carries::read(&at_the_edge(17), 17 * N, 3);
    assert!((0..17 * N).all(|i| digits[i] == u64::from((i % N).is_multiple_of(3))));
}

/// vectors/engine-carried.txt holds the digits, the projections and the kept slots of each place. The build for long
/// sessions has no such file, and the test passes there with nothing to compare.
#[test]
fn vectors_of_carries() {
    if RUN != "engine-run.txt" {
        return;
    }
    let mut made = String::new();
    let mut note = |name: String, bytes: &[u8]| {
        let (hash, start) = (harness::hex(&Sha3_256::digest(bytes)), harness::hex(&bytes[..16]));
        made += &format!("{name}: {} {hash} {start}\n", bytes.len());
    };
    for (place, sent) in multiplied(0, 0, |_| ()).into_iter().enumerate() {
        let (data, shares) = sent.ok().unwrap();
        data.iter().enumerate().for_each(|(i, field)| note(format!("place {place} field {i}"), field));
        note(format!("place {place} kept"), &write_values(&shares));
    }
    for t in [2, 17, 128] {
        let (x, mut field) = (uniform("x"), Vec::new());
        carries::write(&mut field, &Vec::from_iter(x.iter().map(|x| digit(small(x), t))), t as usize);
        note(format!("digits of {t}"), &field);
        note(
            format!("slots of {t}"),
            &write_values(&Carried::slots(t as usize, &carries::read(&field, N, t as usize))),
        );
    }
    note("digits at the edge".into(), &at_the_edge(3));
    let path = format!("{}/vectors/engine-carried.txt", env!("CARGO_MANIFEST_DIR"));
    if std::env::var_os("WRITE_VECTORS").is_some() {
        std::fs::write(&path, &made).unwrap();
    }
    assert!(std::fs::read_to_string(path).unwrap() == made);
}

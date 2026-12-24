//! Samples, counters, tags, keys and the store, against big integers and with each refusal beside a passing twin.
use glaze_lasting_samples::draws::Draws;
use glaze_lasting_samples::error::Abort;
use glaze_lasting_samples::field::K;
use glaze_lasting_samples::inner::{Label, Part, Use, Vectors, inner};
use glaze_lasting_samples::member::Member;
use glaze_lasting_samples::params::{CHUNK, COLUMNS, DITHER, ERROR, Form, MARGIN};
use glaze_lasting_samples::samples::{self, Counters, Table};
use glaze_lasting_samples::store::{Loaded, MARKS_BYTES, Store};
use glaze_lasting_samples::wide::{Modulus, Q2, reduce};
use glaze_lasting_samples::zq::{self, Zq};
use glaze_lasting_samples::{beside, deal};
use moulin_core::field::{Fp, P};
use moulin_core::secret::Secret;
use moulin_mpc::ring::I192;
use num_bigint::{BigInt, Sign};

const DIGITS: [i32; COLUMNS] =
    [-1024, 1023, 0, 1, -1, 512, -513, 7, 999, -999, 2, -2, 1000, -1023, 33, -32, 31, 64, -700, 5];

fn big(x: I192) -> BigInt {
    BigInt::from_signed_bytes_le(&x.0.map(u64::to_le_bytes).concat())
}

fn word(x: &BigInt) -> I192 {
    let mut bytes = x.to_signed_bytes_le();
    bytes.resize(24, if x.sign() == Sign::Minus { 255 } else { 0 });
    I192(std::array::from_fn(|i| u64::from_le_bytes(bytes[8 * i..8 * i + 8].try_into().expect("a word"))))
}

fn modulo(x: BigInt, m: &BigInt) -> BigInt {
    ((x % m) + m) % m
}

/// Numbers below Q2 and residues that look random.
fn numbers(seed: u8, count: usize) -> Vec<I192> {
    let (d, mut bytes) = (Draws::new(&[seed; 64], &[0; 64]), vec![0; 23 * count]);
    d.bytes("numbers", 0, &mut bytes);
    bytes.chunks(23).map(|b| word(&(BigInt::from_bytes_le(Sign::Plus, b) % big(Q2)))).collect()
}

fn residues<M: Modulus>(seed: u8, count: usize) -> Vec<M> {
    numbers(seed, count).into_iter().map(|x| M::split(x).0).collect()
}

fn value<M: Modulus>(x: M) -> BigInt {
    big(x.lifted()) / big(M::CELL)
}

fn fits<M: Modulus + PartialEq>(tags: &Table<M>, keys: &Table<M>, digits: &[i32], values: &[M]) -> Vec<bool> {
    let n = values.len();
    (0..COLUMNS * n)
        .map(|x| keys.data[x] == tags.data[x] + M::small(digits[x / n] as i64) * values[x % n])
        .collect()
}

fn both(p: impl Fn(), q: impl Fn()) {
    p();
    q();
}

fn committed<M: Modulus>() {
    let (own, mut values) = (numbers(1, 40), residues::<M>(2, 40));
    (values[0], values[1]) = (M::small(0), M::small(-1));
    let noise = Vec::from_iter((0..40).map(|i| I192::from_i64((i - 20) * 1_000_003)));
    let (sent, mut bytes) = (samples::commit(&own, &values, &noise), vec![7]);
    for v in 0..40 {
        let whole = modulo(big(own[v]) + big(M::CELL) * value(values[v]) + big(noise[v]), &big(Q2));
        assert_eq!(big(sent.samples[v]), &whole >> M::CUT);
        assert_eq!(
            big(sent.rests[v]),
            &whole % (BigInt::from(1) << M::CUT) - (BigInt::from(1) << (M::CUT - 1))
        );
    }
    samples::pack::<M>(&sent.samples[..39], &mut bytes);
    let all = (0..39).map(|v| big(sent.samples[v]) << (M::BITS as usize * v)).sum::<BigInt>();
    assert_eq!((bytes[0], BigInt::from_bytes_le(Sign::Plus, &bytes[1..])), (7, all));
    let bytes = &bytes[1..];
    assert_eq!(bytes.len(), samples::bytes::<M>(39));
    assert!(samples::unpack::<M>(bytes, 39).is_some_and(|x| x == sent.samples[..39]));
    assert!(samples::unpack::<M>(&bytes[1..], 39).is_none() && samples::unpack::<M>(bytes, 38).is_none());
    assert!(samples::unpack::<M>(&[bytes, &[0]].concat(), 39).is_none());
    let mut high = bytes.to_vec();
    *high.last_mut().expect("a byte") |= 128;
    assert!(samples::unpack::<M>(&high, 39).is_none());
    let full = vec![255; samples::bytes::<M>(8)];
    assert!(samples::unpack::<M>(&full, 8).is_some_and(|x| x[7] == I192::pow2(M::BITS).sub(I192::ONE)));
}

#[test]
fn a_sample_is_the_top_of_its_number_and_has_one_form() {
    both(committed::<Fp>, committed::<Zq>);
    assert_eq!((samples::bytes::<Fp>(8), samples::bytes::<Zq>(48)), (59, 888));
}

#[test]
fn counters_have_one_form() {
    let mut all = vec![0u8; 2 * COLUMNS];
    (all[0], all[2], all[39]) = (2, 255, 1);
    let mut bytes = vec![9];
    Counters(all.clone()).write(&mut bytes);
    let bytes = &bytes[1..];
    assert_eq!((bytes.len(), bytes[0], bytes[32], bytes[37]), (38, 0xf3, 0x07, 1));
    let read = |b: &[u8], count| Counters::read(b, count).map(|c| c.0);
    assert_eq!((read(bytes, 29), read(bytes, 56)), (Some(all.clone()), Some(all)));
    assert_eq!((read(bytes, 28), read(bytes, 57)), (None, None));
    assert_eq!((read(&bytes[..37], 29), read(&[bytes, &[0]].concat(), 29)), (None, None));
    let changed = |at: usize, bit: u8| {
        let mut b = bytes.to_vec();
        b[at] |= bit;
        read(&b, 29)
    };
    // A filler bit, a counter of 256 and a last counter with no end.
    assert_eq!(
        (changed(37, 4), changed(37, 128), changed(32, 8), changed(37, 254)),
        (None, None, None, None)
    );
    assert_eq!((read(&[], 0), read(&[0], 0), read(&[], 1)), (Some(vec![]), None, None));
    // Lists that end on a whole byte, and one bit after it.
    for (first, size) in [(4, 3), (5, 4)] {
        let (mut list, mut out) = (vec![0; COLUMNS], Vec::new());
        list[0] = first;
        Counters(list.clone()).write(&mut out);
        assert_eq!((out.len(), read(&out, 1)), (size, Some(list)));
    }
}

/// The least counter and the tags of one chunk, from the words of the specification.
fn plain<M: Modulus>(numbers: &[I192], rests: &[I192]) -> (u8, Vec<BigInt>) {
    let cell = big(M::CELL);
    let moved = |t: usize, x: I192| modulo(big(x) + &cell / 256 * (97 * t % 256), &big(Q2));
    let kept = |t: usize, v: usize| {
        let (at, margin) =
            (moved(t, numbers[v]) % &cell, BigInt::from(big(rests[v]).magnitude().clone()) * 1024 + MARGIN);
        margin <= at && at < &cell - margin
    };
    let t = (0..256).find(|&t| (0..numbers.len()).all(|v| kept(t, v))).expect("a counter");
    (t as u8, numbers.iter().map(|&x| moved(t, x) / &cell).collect())
}

fn meets_plain<M: Modulus>(all: &[I192], rests: &[I192]) -> Vec<u8> {
    let (n, (counters, tags)) = (rests.len(), samples::rounded::<M>(&mut all.to_vec(), rests));
    let chunks = n.div_ceil(CHUNK);
    for x in 0..COLUMNS * chunks {
        let (c, from) = (x / chunks, CHUNK * (x % chunks));
        let end = n.min(from + CHUNK);
        let (t, due) = plain::<M>(&all[c * n + from..c * n + end], &rests[from..end]);
        assert_eq!(counters.0[x], t);
        assert!((from..end).all(|v| value(tags.data[c * n + v]) == due[v - from]));
    }
    counters.0
}

fn least<M: Modulus>() {
    let half = I192::pow2(M::CUT - 1);
    let rests = Vec::from_iter(numbers(3, 61).iter().map(|x| word(&(big(*x) % (big(half) * 2))).sub(half)));
    let mut all = numbers(4, COLUMNS * 61);
    (all[0], all[1], all[2]) = (I192::from_i64(-5), Q2.add(I192::from_i64(5)), Q2.sub(I192::ONE));
    meets_plain::<M>(&all, &rests);
    // Each end of the margin, in the first and in the last cell.
    for rest in [I192::ZERO, half.negate(), half.sub(I192::ONE)] {
        let margin = word(&(BigInt::from(big(rest).magnitude().clone()) * 1024 + MARGIN));
        let ends = [margin, margin.sub(I192::ONE), M::CELL.sub(margin).sub(I192::ONE), M::CELL.sub(margin)];
        let all =
            Vec::from_iter((0..COLUMNS).map(|c| ends[c % 4].add(Q2.sub(M::CELL).mul_u64(c as u64 / 4 % 2))));
        assert_eq!(meets_plain::<M>(&all, &[rest])[..8], [0, 1, 0, 1, 0, 1, 0, 1]);
    }
    // The first place bars shift 0, and shift 1 puts the second one at each side of the upper end.
    let last = M::CELL.sub(I192::from_i64(MARGIN)).sub(M::CELL.shr(8).mul_u64(97));
    let all = Vec::from_iter((0..COLUMNS).flat_map(|c| [I192::ZERO, last.sub(I192::from_i64(c as i64 % 2))]));
    assert_eq!(meets_plain::<M>(&all, &[I192::ZERO; 2])[..2], [2, 1]);
    // Places 8 steps apart bar 224 of the 256 shifts at P and 168 at Q (no chunk bars more than 252), and places 5
    // apart bar about 140. Each such chunk still has a counter, and these are the largest.
    let (step, rests) = (M::CELL.shr(8), vec![half.negate(); CHUNK]);
    let wide = |apart: u64, c: u64| {
        (0..CHUNK as u64).map(move |v| step.mul_u64(apart * v + 13 * c).add(step.shr(1)))
    };
    let most = |apart| {
        let all = Vec::from_iter((0..COLUMNS as u64).flat_map(|c| wide(apart, c)));
        meets_plain::<M>(&all, &rests).into_iter().max().expect("counters")
    };
    assert_eq!([most(8), most(5)], [if M::BITS == 59 { 10 } else { 6 }, 2]);
}

#[test]
fn a_counter_is_the_least_that_keeps_all_margins() {
    both(least::<Fp>, least::<Zq>);
}

fn edge<M: Modulus + PartialEq>() {
    let (own, values) = (numbers(5, 1), residues::<M>(6, 1));
    for noise in [0, 3_000_000, -3_000_000] {
        let sent = samples::commit(&own, &values, &[I192::from_i64(noise)]);
        let margin = word(&(BigInt::from(big(sent.rests[0]).magnitude().clone()) * 1024 + MARGIN));
        let down = sent.rests[0].sign() != 0;
        // The number of the prover lies at an end of its margin, and the digit -1024 moves it toward the edge.
        let at = if down { margin } else { M::CELL.sub(margin).sub(I192::ONE) };
        for (past, due) in [(0, true), (1, false)] {
            let hint = if down { -MARGIN - past } else { MARGIN + past };
            let dither = |c: usize| I192::from_i64(DIGITS[c] as i64 * noise - hint);
            let long = |c: usize| own[0].mul_i64(DIGITS[c] as i64).sub(at.sub(dither(c)));
            let (counters, tags) = samples::rounded::<M>(&mut [at; COLUMNS], &sent.rests);
            let keys = Vec::from_iter((0..COLUMNS).map(|c| reduce(long(c))));
            let keys = samples::keyed::<M>(&DIGITS, &keys, &sent.samples, &counters);
            let fit = fits(&tags, &keys, &DIGITS, &values);
            assert!(counters.0 == [0; COLUMNS] && fit[0] == due && fit[1] && fit[4]);
        }
    }
}

#[test]
fn a_key_fits_its_tag_up_to_the_margin_and_not_past_it() {
    both(edge::<Fp>, edge::<Zq>);
}

fn label(using: Use) -> Label {
    Label { setup: [1; 64], prover: 0, run: [2; 64], using }
}

/// A pair with digits over the whole range.
fn pair(form: Form) -> (Vec<i32>, Vec<i32>, Vec<i32>) {
    let mut stores = deal::stores(form, &deal::members(2, 4, &[1; 32]), &[2; 32]).0;
    let (own, long) = (stores[0].own().to_vec(), stores[0].parts(1).0.long.to_vec());
    let keys = (0..long.len()).map(|x| DIGITS[x / own.len()] * own[x % own.len()] - long[x]).collect();
    (own, long, keys)
}

fn mean<M: Modulus>(printed: f64) {
    let zeros = (vec![M::small(0); 5600], vec![I192::ZERO; 5600]);
    let rests = samples::commit(&numbers(14, 5600), &zeros.0, &zeros.1).rests;
    let counters = samples::rounded::<M>(&mut numbers(15, COLUMNS * 5600), &rests).0;
    let bits = counters.0.iter().map(|&t| t as f64 + 1.0).sum::<f64>() / 5600.0;
    assert!((bits - printed).abs() < 0.03, "{bits}");
}

#[test]
fn counters_take_the_printed_bits() {
    both(|| mean::<Fp>(1.11), || mean::<Zq>(1.06));
}

fn whole<M: Modulus + PartialEq>() {
    let (own, long, long_keys) = pair(Form::small(1, 2, [6, 5]));
    let parts = [Part { first: 0, count: 540 }, Part { first: 1018, count: 20 }];
    let (public, n, d) =
        (Vectors::over(&label(Use::Block(0)), 2, &parts), 560, Draws::new(&[3; 64], &[4; 64]));
    let values = residues::<M>(7, n);
    let sent = samples::commit(&inner(&public, &parts, &own), &values, &d.chain("er", 0, ERROR, n));
    for h in 0..4 {
        let (counters, tags) = samples::tags::<M>(&long, &public, &parts, &sent.rests, &d, "dt", h);
        let keys = samples::keys::<M>(&DIGITS, &long_keys, &public, &parts, &sent.samples, &counters);
        assert!(fits(&tags, &keys, &DIGITS, &values).iter().all(|&x| x));
    }
    // The dithers are the named draws, one list for each verifier and column.
    let mut due = inner(&public, &parts, &long);
    for c in 0..COLUMNS {
        let dithers = d.chain("dt", COLUMNS * 3 + c, DITHER, n);
        (0..n).for_each(|v| due[c * n + v] = due[c * n + v].add(dithers[v]));
    }
    let (counters, tags) = samples::tags::<M>(&long, &public, &parts, &sent.rests, &d, "dt", 3);
    let again = samples::rounded::<M>(&mut due, &sent.rests);
    assert!(again.0.0 == counters.0 && again.1.data[..] == tags.data[..]);
    // Another counter, sample or long key moves keys off their tags.
    let missed = |counters: &Counters, top: &[I192], long: &[i32]| {
        let keys = samples::keys::<M>(&DIGITS, long, &public, &parts, top, counters);
        fits(&tags, &keys, &DIGITS, &values).iter().filter(|&&x| !x).count()
    };
    let (mut other, mut top, mut moved) =
        (Counters(counters.0.clone()), sent.samples.to_vec(), long_keys.clone());
    (other.0[21], top[5], moved[700]) =
        (other.0[21] + 1, top[5].add(I192::pow2(M::BITS - 9)), moved[700] + 1);
    assert!((1..29).contains(&missed(&other, &sent.samples, &long_keys)));
    assert_eq!((missed(&counters, &top, &long_keys), missed(&counters, &sent.samples, &moved)), (19, n));
    // The column test on two lanes.
    let keys = samples::keys::<M>(&DIGITS, &long_keys, &public, &parts, &sent.samples, &counters);
    let lanes = [residues::<M>(8, n), residues::<M>(9, n)];
    let mut opened = [M::dot(&lanes[0], &values), M::dot(&lanes[1], &values)];
    let sums = tags.sums(&lanes);
    assert!(sums[2 * 4 + 1] == M::dot(&lanes[1], &tags.data[4 * n..5 * n]) && sums.len() == 40);
    assert!(keys.expected(&lanes, &DIGITS, &opened)[..] == sums[..]);
    opened[1] = opened[1] + M::small(1);
    let lied = keys.expected(&lanes, &DIGITS, &opened);
    assert!((0..40).all(|x| (lied[x] == sums[x]) == (x % 2 == 0 || DIGITS[x / 2] == 0)));
}

#[test]
fn keys_meet_tags_on_true_values_alone() {
    both(whole::<Fp>, whole::<Zq>);
}

fn macs<M: Modulus>(values: &[M]) -> [Table<M>; 2] {
    let (n, tags) = (values.len(), residues::<M>(10, COLUMNS * values.len()));
    let keys = (0..tags.len()).map(|x| tags[x] + M::small(DIGITS[x / n] as i64) * values[x % n]).collect();
    [Table { count: n, data: Secret::new(tags) }, Table { count: n, data: Secret::new(keys) }]
}

#[test]
fn digits_tags_and_keys_join_under_one_list_of_factors() {
    let (values, digit) = (residues::<Zq>(11, 3), samples::digit_q(&DIGITS));
    let [tags, keys] = macs(&values).map(|t| samples::join_q(&t));
    let due = (0..COLUMNS).map(|c| BigInt::from(DIGITS[c]) << (11 * c)).sum::<BigInt>();
    assert_eq!(big(digit.value()), modulo(due, &big(zq::Q)));
    assert!((0..3).all(|v| keys[v] == tags[v] + digit * values[v] && tags[v] != tags[(v + 1) % 3]));
    let (values, digit) = (residues::<Fp>(12, 3), samples::digit_k(&DIGITS));
    let [tags, keys] = macs(&values).map(|t| samples::join_k(&t));
    for i in 0..5 {
        let due = (0..4).map(|j| (DIGITS[4 * i + j] as i64) << (11 * j)).sum::<i64>();
        assert!(digit.0[i] == Fp::from_i64(due));
    }
    assert!((0..3).all(|v| keys[v] == tags[v] + digit.scale(values[v]) && tags[v] != tags[(v + 1) % 3]));
    let top = Table { count: 1, data: Secret::new(vec![Fp::from_i64(-1); COLUMNS]) };
    assert!(samples::join_k(&top)[0].0[4] == Fp::from_i64(-1 - (1 << 11) - (1 << 22) - (1 << 33)));
}

#[test]
fn the_field_is_that_of_the_fifth_root_of_two() {
    assert!(P % 5 == 1 && Fp::from_i64(2).pow((P - 1) / 5) != Fp::ONE);
    let x = residues::<Fp>(13, 10);
    let top = [Fp::from_i64(-1); 5];
    for (a, b) in [(std::array::from_fn(|i| x[i]), std::array::from_fn(|i| x[5 + i])), (top, top)] {
        let mut due = [Fp::ZERO; 10];
        (0..25).for_each(|t| due[t / 5 + t % 5] = due[t / 5 + t % 5] + a[t / 5] * b[t % 5]);
        assert!((K(a) * K(b)).0 == std::array::from_fn(|e| due[e] + due[e + 5] + due[e + 5]));
        assert!(
            K(a) + K(b) - K(a) == K(b) && K(a) + -K(a) == K::ZERO && K(a) * K::of(b[0]) == K(a).scale(b[0])
        );
    }
}

#[test]
fn the_hash_names_all_that_it_covers() {
    let own = samples::hash(b"a", 1, 2, b"bc", b"d");
    let others = [
        samples::hash(b"x", 1, 2, b"bc", b"d"),
        samples::hash(b"a", 3, 2, b"bc", b"d"),
        samples::hash(b"a", 1, 3, b"bc", b"d"),
        samples::hash(b"a", 2, 1, b"bc", b"d"),
        samples::hash(b"a", 1, 2, b"bx", b"d"),
        samples::hash(b"a", 1, 2, b"bc", b"x"),
        samples::hash(b"a", 1, 2, b"b", b"cd"),
        samples::hash(b"ab", 1, 2, b"c", b"d"),
    ];
    assert!(others.iter().all(|x| samples::differ(&own, x) != 0) && samples::differ(&own, &own) == 0);
    for at in [0, 31, 63] {
        let mut x = own;
        x[at] ^= 128;
        assert!(samples::differ(&own, &x) != 0);
    }
    assert!(samples::differ(&own, &own[..63]) != 0 && samples::differ(&own, &[&own[..], &[0]].concat()) != 0);
}

#[test]
fn messages_beside_a_channel_fill_their_bytes() {
    let mut out = Vec::new();
    [&[1; 300][..], &[], &[2]].iter().for_each(|m| beside::put(m, &mut out));
    assert_eq!((out.len(), out[0], out[1]), (307, 44, 1));
    assert_eq!(beside::read(&out, 3), Some(vec![&[1; 300][..], &[], &[2]]));
    assert_eq!(
        [beside::read(&out, 2), beside::read(&out, 4), beside::read(&out[..306], 3)],
        [None, None, None]
    );
    assert_eq!([beside::read(&out[..305], 3), beside::read(&[&out[..], &[0]].concat(), 3)], [None, None]);
}

const SMALL: Form = Form::small(1, 1, [2, 1]);

#[allow(clippy::type_complexity)]
fn written(seed: u8, change: &dyn Fn(&mut Store)) -> (Vec<Member>, Vec<(Vec<u8>, Vec<u8>)>) {
    let members = deal::members(3, 4, &[1; 32]);
    let write = |mut store: Store| {
        change(&mut store);
        let (store, marks) = store.write();
        (store.to_vec(), marks)
    };
    let disk = deal::stores(SMALL, &members, &[seed; 32]).0.into_iter().map(write).collect();
    (members, disk)
}

#[test]
fn dealt_keys_fit_their_tags_and_have_their_widths() {
    let form = Form::small(1, 4, [6, 5]);
    let mut stores = deal::stores(form, &deal::members(2, 4, &[1; 32]), &[2; 32]).0;
    let width = |x: &[i32]| (x.iter().map(|&v| v as f64 * v as f64).sum::<f64>() / x.len() as f64).sqrt();
    let (own, share) = (stores[2].own().to_vec(), stores[2].share().to_vec());
    let (long, joined) = (stores[2].parts(1).0.long.to_vec(), stores[2].parts(1).0.joined.to_vec());
    assert!((width(&own) / 13.2 - 1.0).abs() < 0.1 && (width(&long) / 628_000.0 - 1.0).abs() < 0.02);
    let on = stores[1].parts(2).1;
    assert!(on.digits.iter().all(|d| (-1024..1024).contains(d)) && width(&on.digits) > 300.0);
    assert!((0..long.len()).all(|x| on.long[x] == on.digits[x / 1024] * own[x % 1024] - long[x]));
    assert!((0..256).all(|x| on.joined[x] == joined[x] + samples::digit_q(&on.digits) * share[x]));
}

#[test]
fn a_store_loads_only_whole_and_with_its_marks() {
    let (members, disk) = written(2, &|_| ());
    let load = |i: usize, store: &[u8], marks: &[u8]| Loaded::settled(&members[i], store, marks).err();
    let (store, marks) = &disk[1];
    assert_eq!((store.len(), marks.len()), (Store::size(&SMALL, 4), MARKS_BYTES));
    assert_eq!([19, 25].map(|n| Store::size(&Form::SAMPLES, n)), [28_817_848, 37_628_584]);
    assert_eq!(load(1, store, marks), None);
    for at in (0..store.len()).step_by(997).chain([0, 4, 5, 68, 69, 70, 71, 72, 199, store.len() - 1]) {
        let mut changed = store.clone();
        changed[at] ^= 128;
        let due = if at < 72 { Abort::Task } else { Abort::Faulty };
        assert_eq!(load(1, &changed, marks), Some(due), "byte {at}");
    }
    for at in 0..marks.len() {
        let mut changed = marks.clone();
        changed[at] ^= 1;
        assert_eq!(load(1, store, &changed), Some(Abort::Faulty));
    }
    for cut in [0, 5, 200, store.len() - 1] {
        assert_eq!(load(1, &store[..cut], marks), Some(Abort::Faulty));
    }
    assert_eq!(load(1, &[store, &[0][..]].concat(), marks), Some(Abort::Faulty));
    assert_eq!(load(1, store, &[]), Some(Abort::Faulty));
    assert_eq!(load(1, store, &[marks, &[0][..]].concat()), Some(Abort::Faulty));
    assert_eq!(load(1, store, &disk[2].1), Some(Abort::Faulty));
    assert_eq!(load(1, store, &written(3, &|_| ()).1[1].1), Some(Abort::Faulty));
    assert_eq!(load(2, store, marks), Some(Abort::Task));
    let other = deal::members(3, 4, &[5; 32]);
    assert_eq!(Loaded::settled(&other[1], store, marks).err(), Some(Abort::Faulty));
    assert_eq!(Loaded::settled(&deal::members(2, 4, &[1; 32])[1], store, marks).err(), Some(Abort::Task));
}

#[test]
fn values_out_of_range_are_refused_under_a_true_tag() {
    let (members, disk) = written(2, &|_| ());
    let load = |change: &dyn Fn(&mut Vec<u8>)| {
        let mut bytes = disk[1].0.clone();
        change(&mut bytes);
        glaze_lasting_samples::store::lab::retag(&members[1], &mut bytes);
        Loaded::settled(&members[1], &bytes, &disk[1].1).err()
    };
    let (own, long, joined) = (200 + zq::bytes(512), 3 * COLUMNS * 256, zq::bytes(256));
    let (tags, digits) = (own + 512 + long, own + 512 + long + joined);
    for at in [200, tags, digits + 40 + long, disk[1].0.len() - 32 - joined] {
        assert_eq!(load(&|b| b[at..at + 16].fill(254)), None);
        assert_eq!(load(&|b| b[at..at + 17].fill(255)), Some(Abort::Faulty));
    }
    for (at, most) in [(own, 511u16), (own + 510, 511), (digits, 7), (digits + 38, 7)] {
        assert_eq!(load(&|b| b[at..at + 2].copy_from_slice(&most.to_le_bytes())), None);
        for past in [most + 1, 1 << 15] {
            assert_eq!(load(&|b| b[at..at + 2].copy_from_slice(&past.to_le_bytes())), Some(Abort::Faulty));
        }
    }
    assert_eq!(load(&|b| b.push(0)), Some(Abort::Faulty));
    assert_eq!(load(&|b| b.truncate(b.len() - 3)), Some(Abort::Faulty));
}

#[test]
fn a_loaded_store_holds_what_was_written() {
    let ends = |s: &mut Store| {
        (s.own()[0], s.own()[1]) = (-256, 255);
        s.parts(2).0.long[..2].copy_from_slice(&[-1 << 23, (1 << 23) - 1]);
        s.parts(2).1.digits[..2].copy_from_slice(&[-4, 3]);
    };
    let (members, disk) = written(2, &ends);
    let mut dealt = deal::stores(SMALL, &members, &[2; 32]).0.remove(1);
    ends(&mut dealt);
    let mut loaded = Loaded::settled(&members[1], &disk[1].0, &disk[1].1).expect("a store");
    assert!(loaded.name() == dealt.name() && loaded.form() == SMALL && loaded.store().sid() == dealt.sid());
    assert!(loaded.store().share() == dealt.share() && loaded.store().own() == dealt.own());
    for j in [0, 2, 3] {
        let ((p, v), (q, w)) = (loaded.facing(j), dealt.parts(j));
        assert!(p.long == q.long && p.joined == q.joined);
        assert!(v.digits == w.digits && v.long == w.long && v.joined == w.joined);
    }
}

#[test]
fn a_load_owes_the_write_of_its_list() {
    let (members, disk) = written(2, &|_| ());
    let mut first = Loaded::settled(&members[1], &disk[1].0, &disk[1].1).expect("a store");
    let marks = first.tested(&[3], &[1]).bytes().to_vec();
    let load = || glaze_lasting_samples::store::load(&members[1], &disk[1].0, &marks).expect("a store");
    let ((mut loaded, write), (_, other)) = (load(), load());
    let name = *loaded.name();
    assert_eq!(write.bytes(), marks);
    let owed = (Err(Abort::Unwritten), Err(Abort::Unwritten));
    assert_eq!((loaded.lets(&name, &[0, 1, 2]), loaded.marked()), owed);
    assert_eq!(loaded.written(other), Err(Abort::State));
    assert_eq!((loaded.lets(&name, &[0, 1, 2]), loaded.marked()), owed);
    assert_eq!(loaded.written(write), Ok(()));
    assert_eq!((loaded.lets(&name, &[0, 1, 2]), loaded.marked()), (Ok(()), Ok(vec![3])));
    // A list serves only while a write is owed.
    let (once, again) = (loaded.tested(&[0], &[0]), loaded.tested(&[0], &[0]));
    assert_eq!([loaded.written(once), loaded.written(again)], [Ok(()), Err(Abort::State)]);
}

#[test]
fn marks_stop_each_step_until_they_are_written_and_last() {
    let (members, disk) = written(2, &|_| ());
    let load = |marks: &[u8]| Loaded::settled(&members[1], &disk[1].0, marks).expect("a store");
    let (mut loaded, mut twin) = (load(&disk[1].1), load(&disk[1].1));
    let name = *loaded.name();
    assert_eq!(loaded.lets(&name, &[0, 1, 3]), Ok(()));
    assert_eq!(loaded.lets(&name, &[0, 1, 4]), Err(Abort::Task));
    let clean = loaded.tested(&[0, 3], &[0, 0]);
    assert_eq!(clean.bytes(), disk[1].1);
    assert_eq!(
        (loaded.lets(&name, &[0, 1]), loaded.marked()),
        (Err(Abort::Unwritten), Err(Abort::Unwritten))
    );
    assert_eq!(loaded.written(clean), Ok(()));
    assert_eq!(loaded.written(twin.tested(&[0], &[0])), Err(Abort::State));
    // A true list of another load, and an older list of this one.
    let older = loaded.tested(&[0], &[0]);
    assert_eq!(loaded.written(twin.tested(&[0], &[0])), Err(Abort::State));
    let write = loaded.tested(&[0, 3], &[0, 1 << 63]);
    assert_eq!(loaded.written(older), Err(Abort::State));
    assert_eq!(loaded.written(twin.tested(&[0], &[0])), Err(Abort::State));
    assert_eq!(loaded.lets(&name, &[0, 1, 2]), Err(Abort::Unwritten));
    let kept = write.bytes().to_vec();
    assert_eq!((loaded.written(write), loaded.marked()), (Ok(()), Ok(vec![3])));
    for held in [&loaded, &load(&kept)] {
        assert_eq!((held.lets(&name, &[0, 1, 2]), held.lets(&name, &[1, 3])), (Ok(()), Err(Abort::Marked)));
    }
    let again = loaded.tested(&[0, 2], &[2, 0]);
    assert_eq!((loaded.written(again), loaded.marked()), (Ok(()), Ok(vec![0, 3])));
    assert_eq!((loaded.lets(&name, &[0, 1, 2]), loaded.lets(&name, &[1, 2])), (Err(Abort::Marked), Ok(())));
}

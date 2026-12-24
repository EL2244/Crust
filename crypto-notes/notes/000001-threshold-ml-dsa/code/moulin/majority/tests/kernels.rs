//! The parts of the engine against forms in the clear.
#![allow(clippy::result_large_err, clippy::type_complexity)]
use moulin_core::clear::Rng;
use moulin_core::dist::{self, CANDIDATE_BITS, CELLS, NOISE_BITS, NUMBER_BITS, NUMBERS};
use moulin_core::field::{Fp, Fq, P, Scalar};
use moulin_core::pack::read_values;
use moulin_core::secret::Secret;
use moulin_core::shamir::Fit;
use moulin_core::statistic;
use moulin_majority::channel::Channel;
use moulin_majority::coins::{COIN_BITS, Coins, Comparisons, STEPS, TIED, Work};
use moulin_majority::deal::Deal;
use moulin_majority::decode::{Column, Misfit, decode, judge};
use moulin_majority::extension::K;
use moulin_majority::group::{Group, Kind};
use moulin_majority::open::{fit_sum, gathered, own_symbols, spread, symbol_form};
use moulin_majority::relations::Relations;
use moulin_majority::rounding::{Dithers, rounded};
use moulin_majority::suite::{DEAL, FIELD_PAD, OPEN_PAD, PARAMS, POINT, ROUND_PAD};
use moulin_majority::wire::{Cut, Field, Landed, reply};
use moulin_majority::{Abort, channel, fold};

fn random(rng: &mut Rng, count: usize) -> Vec<Fp> {
    (0..count).map(|_| Fp::reduce(rng.bits(60))).collect()
}

fn element(rng: &mut Rng) -> K {
    K::at(&random(rng, 16), 0)
}

/// One party that holds values in the clear, under random masks.
fn work(rng: &mut Rng, masks: usize) -> Work {
    Work { plain: Secret::new(random(rng, masks)), next: 0, relations: Relations::default() }
}

/// Opens what waits, and gives each mask plus its opened value.
fn open(work: &mut Work) -> Vec<Fp> {
    let opened = work.relations.waiting();
    work.relations.land(&opened).to_vec()
}

fn bits_of(x: u64, count: usize) -> Vec<Fp> {
    (0..count).map(|j| Fp::small((x >> j & 1) as i64)).collect()
}

#[test]
fn comparisons_give_the_order_of_numbers() {
    let mut rng = Rng::new(1);
    for width in [44, 46] {
        for _ in 0..40 {
            let (x, top) = (rng.bits(width as u32), (1u64 << width) - 1);
            let bounds = [
                0,
                x.saturating_sub(1),
                x,
                (x + 1).min(top),
                top,
                rng.bits(width as u32),
                x ^ 1 << rng.bits(5),
            ];
            let (mut work, bits, mut tests) =
                (work(&mut rng, 400), bits_of(x, width), Comparisons::default());
            work.pairs(&bits);
            let pairs = open(&mut work);
            bounds.iter().for_each(|&k| tests.push(&bits, &pairs, k));
            for _ in 0..5 {
                tests.open(&mut work);
                let products = open(&mut work);
                assert_eq!(tests.join(&products), products.len());
            }
            for (c, &k) in bounds.iter().enumerate() {
                assert_eq!(tests.segment(c, 0)[0], Fp::small((x < k) as i64), "{x} < {k}");
            }
        }
    }
}

#[test]
fn coins_give_the_noise_the_mask_and_its_cell() {
    let (mut rng, count) = (Rng::new(2), 24);
    let (mut bits, mut due) = (Vec::new(), Vec::new());
    for i in 0..count {
        let numbers: [u64; NUMBERS] = core::array::from_fn(|_| rng.bits(NUMBER_BITS as u32));
        let low: [u8; NOISE_BITS] = core::array::from_fn(|_| rng.bits(1) as u8);
        // The first coin takes the masks at both sides of P.
        let masks = if i == 0 { [P, P - 1] } else { [rng.bits(44), rng.bits(44)] };
        numbers.iter().for_each(|&x| bits.extend(bits_of(x, NUMBER_BITS)));
        bits.extend(low.iter().map(|&b| Fp::small(b as i64)));
        masks.iter().for_each(|&r| bits.extend(bits_of(r, CANDIDATE_BITS)));
        due.extend(masks.map(|r| (dist::noise(&numbers, &low), r)));
    }
    assert_eq!(bits.len(), COIN_BITS * count);
    let (mut work, mut coins) = (work(&mut rng, 1_200 * count), Coins::new(Secret::new(bits)));
    for (step, products) in STEPS.into_iter().enumerate() {
        coins.open(step, &mut work);
        let out = open(&mut work);
        assert_eq!(out.len(), products * count);
        coins.land(step, &out);
    }
    for (k, &(noise, r)) in due.iter().enumerate() {
        let tied = coins.tied(k);
        assert_eq!((tied.len(), coins.in_range(k)), (TIED, Fp::small((r < P) as i64)));
        assert_eq!(tied[0], Fp::reduce(noise + r));
        for j in 0..CELLS {
            assert_eq!(tied[1 + j], Fp::small((statistic::cell(r) == j) as i64));
        }
    }
}

/// Whether both folds end in x y = z on random relations, of which number off opens a false value.
fn folds_hold(products: usize, off: Option<usize>, seed: u64) -> bool {
    let (mut rng, mut relations, mut left) = (Rng::new(seed), Relations::default(), products);
    while left > 0 {
        let terms = left.min(rng.bits(2) as usize);
        random(&mut rng, 2 * terms).chunks(2).for_each(|xy| relations.product(xy[0], xy[1]));
        let vm = random(&mut rng, 2);
        relations.close(vm[0], vm[1]);
        left -= terms;
    }
    let mut opened = relations.waiting();
    off.iter().for_each(|&j| opened[j] = opened[j] + Fp::ONE);
    relations.land(&opened);
    let ([k1, k2], r) = (fold::pieces(products), [0; 3].map(|_| element(&mut rng)));
    let claim = relations.join(r[0], r[0]);
    let h = fold::first_products([k1, k2], &claim);
    let [x, y] = fold::first_fold([k1, k2], r[1], &claim, [element(&mut rng), element(&mut rng)]);
    let z = fold::first_value(k1, r[1], claim.z[0], &h);
    let h = fold::second_products(&x, &y);
    fold::second_fold(r[2], &x) * fold::second_fold(r[2], &y) == fold::second_value(r[2], z, &h)
}

#[test]
fn the_folds_pass_true_relations_and_refuse_a_false_one() {
    for products in [5, 64, 1_000, 4_099] {
        assert!(folds_hold(products, None, 3), "{products} products");
        for off in [0, 1, products / 3] {
            assert!(!folds_hold(products, Some(off), 3), "{products} products, relation {off}");
        }
    }
    assert_eq!(fold::pieces(72_329 * 32), [2_048, 1_131]);
    let small = |x| K::of(Fp::small(x));
    assert!(fold::misses(small(0), 7) && fold::misses(small(8), 7));
    assert!(!fold::misses(small(1), 7) && !fold::misses(small(7), 7));
}

fn group(old: &[u8], f: usize, new: usize, new_f: usize) -> Group {
    let mut world = moulin_majority::committee::Task::keygen(&committee(old.len())).group;
    (world.old, world.f, world.new, world.new_f) = (old.to_vec(), f, new, new_f);
    world.joining = (1..=new as u8).collect();
    world.kind = if new > 0 { Kind::Reshare } else { Kind::Plain };
    world
}

fn committee(n: usize) -> moulin_majority::committee::Committee {
    let keys: Vec<_> = (0..n).map(|i| vec![i as u8; 1_568]).collect();
    moulin_majority::committee::Committee::new(3, &keys, &[0; 96]).unwrap()
}

/// Channels with a pair key for each two places, and their session keys.
fn channels(group: &Group) -> Vec<Channel> {
    let key = |i: usize, j: usize| harness::seed::fixed::<64>("pair", (256 * i.min(j) + i.max(j)) as u64);
    let one = |i| {
        let keys: Vec<u8> = (0..group.size()).flat_map(|j| key(i, j)).collect();
        let mut ch = Channel::new(group.clone(), i, Secret::new(keys));
        ch.derive_session_keys();
        ch
    };
    (0..group.size()).map(one).collect()
}

/// One round among these channels, where each sends its message.
fn carry(chs: &mut [Channel], messages: Vec<channel::Message>) -> Vec<Result<Landed, Abort>> {
    let (group, fields) = (chs[0].group.clone(), messages[0].0.clone());
    let sent: Vec<_> = chs.iter_mut().zip(messages).map(|(ch, message)| ch.send(message)).collect();
    let cuts: Vec<_> = sent.iter().enumerate().map(|(i, m)| Cut::message(&fields, i, m).unwrap()).collect();
    let out = reply(&fields, &group, &cuts, &[], &[]);
    chs.iter_mut().enumerate().map(|(j, ch)| ch.take(&out.to(j))).collect()
}

/// The points of each receiver of a deal.
fn dealt(group: &Group, deal: Deal) -> (Vec<Vec<Fp>>, Vec<Vec<Fq>>, Vec<Vec<Fp>>) {
    let mut chs = channels(group);
    let (own, entries): (Vec<_>, Vec<_>) = chs.iter().map(|ch| deal.send(ch)).unzip();
    let landed =
        carry(&mut chs, entries.into_iter().map(|e| channel::single(deal.field(group), e)).collect());
    let take = |i: usize| deal.take(&chs[i], &own[i], landed[i].as_ref().unwrap(), 0);
    let (p, q): (Vec<_>, Vec<_>) = (0..group.size()).map(take).map(|(p, q)| (p.to_vec(), q.to_vec())).unzip();
    let parts =
        (0..group.size()).filter(|&i| !own[i].0.is_empty()).map(|i| deal.part(&chs[i], &own[i].0).to_vec());
    (p, q, parts.collect())
}

#[test]
fn dealt_values_have_degree_f_and_no_less() {
    for (old, f) in [(vec![1, 2, 3], 1), (vec![2, 3, 5, 7, 8, 9, 11], 2)] {
        let group = group(&old, f, 0, 0);
        for kept in [false, true] {
            let (p, q, _) = dealt(&group, Deal { kept, counts: [50, 21] });
            let holders = if kept { old.clone() } else { old[..2 * f + 1].to_vec() };
            let (p, q) = (p.concat(), q.concat());
            assert_eq!((p.len(), q.len()), (50 * holders.len(), 21 * holders.len()));
            let values = Fit::<Fp>::at_zero(&holders, f).open(&p).expect("degree f mod P");
            assert!(Fit::<Fq>::at_zero(&holders, f).open(&q).is_some());
            assert!(Fit::<Fp>::at_zero(&holders, f - 1).open(&p).is_none(), "the degree is not lower");
            let mut sorted: Vec<u64> = values.iter().map(|x| x.value()).collect();
            sorted.sort();
            sorted.dedup();
            assert_eq!(sorted.len(), 50, "the values differ");
        }
    }
}

#[test]
fn masks_for_a_new_committee_reach_its_parties_alone() {
    let (group, deal) = (group(&[1, 2, 4], 1, 5, 2), Deal { kept: true, counts: [30, 9] });
    // Each dealer sends to all new parties but the three that fix its polynomials, and to no old party.
    let field = deal.field(&group);
    assert!((0..3).all(|i| field.to[i].len() == 5 - 3 && field.to[i].iter().all(|&j| j >= 3)));
    let (p, _, parts) = dealt(&group, deal);
    assert!(p[..3].iter().all(Vec::is_empty));
    let values = Fit::<Fp>::at_zero(&[1, 2, 3, 4, 5], 2).open(&p.concat()).expect("the new degree");
    assert!(Fit::<Fp>::at_zero(&[1, 2, 3, 4, 5], 1).open(&p.concat()).is_none());
    let sum = |k: usize| parts.iter().fold(Fp::ZERO, |sum, part| sum + part[k]);
    assert!((0..30).all(|k| values[k] == sum(k)), "the dealers' parts add up to the masks");
}

#[test]
fn streams_have_a_direction_and_pads_cancel() {
    let chs = channels(&group(&[1, 2, 3, 4], 1, 0, 0));
    let draw = |ch: &Channel, pair: [usize; 2], name: &[u8]| {
        let mut values = vec![Fp::ZERO; 8];
        ch.draw(POINT, name, &[pair], true, 8, &mut values, &[0]);
        values
    };
    assert_eq!(draw(&chs[0], [0, 1], b"kept"), draw(&chs[1], [0, 1], b"kept"));
    assert_ne!(draw(&chs[0], [0, 1], b"kept"), draw(&chs[0], [1, 0], b"kept"));
    assert_ne!(draw(&chs[0], [0, 1], b"kept"), draw(&chs[0], [0, 1], b"plain"));
    for label in [OPEN_PAD, ""] {
        let pad = |i: usize, number| {
            let mut values = vec![Fp::ZERO; 8];
            chs[i].pad(label, number, &[0, 1, 2], &mut values);
            values
        };
        let pads = [pad(0, 5), pad(1, 5), pad(2, 5)];
        assert!((0..8).all(|k| pads[0][k] + pads[1][k] + pads[2][k] == Fp::ZERO && pads[0][k] != Fp::ZERO));
        assert!(label.is_empty() || pad(0, 5) != pad(0, 6), "each round has its own pad");
    }
}

/// A long vector opens among three parties at degree 1, where the last one adds shift to its first point, and late to
/// its first symbol, before it forms its tags. It gives the refusals of the first round, or else the values that open.
fn long_opening(shift: i64, late: i64) -> Result<Vec<Vec<Fp>>, Vec<Option<Abort>>> {
    let (group, mut rng) = (group(&[1, 2, 3], 1, 0, 0), Rng::new(4));
    let (mut chs, values, slopes) = (channels(&group), random(&mut Rng::new(5), 9), random(&mut rng, 9));
    let points = |x: i64| Vec::from_iter((0..9).map(|k| values[k] + slopes[k] * Fp::small(x)));
    let mut all = [points(1), points(2), points(3)];
    all[2][0] = all[2][0] + Fp::small(shift);
    let (messages, own): (Vec<_>, Vec<_>) = (0..3).map(|i| spread(&chs[i], b"x", &all[i], 9)).unzip();
    let landed = carry(&mut chs, messages);
    let mut symbols: Vec<_> =
        (0..3).map(|i| own_symbols(&chs[i], landed[i].as_ref().unwrap(), &own[i])).collect();
    if symbols.iter().any(Result::is_err) {
        return Err(symbols.into_iter().map(Result::err).collect());
    }
    symbols[2].iter_mut().for_each(|own| own[0] = own[0] + Fp::small(late));
    let field = Field::echo(&group, b"y", &[symbol_form::<Fp>(&group, 9)]);
    let lists = symbols.iter().map(|s| channel::single(field.clone(), channel::entry(s.as_ref().unwrap())));
    let landed = carry(&mut chs, lists.collect());
    Ok((0..3).flat_map(|i| gathered(&chs[i], landed[i].as_ref().unwrap(), 9)).collect())
}

#[test]
fn a_long_opening_reads_the_own_point_from_memory() {
    assert_eq!(long_opening(0, 0), Ok(vec![random(&mut Rng::new(5), 9); 3]));
    // Two points of others always lie on a line, so only the own point shows the shift in the first round.
    assert_eq!(long_opening(1, 0), Err(vec![Some(Abort::Inconsistent); 3]));
    assert_eq!(long_opening(0, 1), Ok(vec![]), "a false symbol opens nothing");
}

#[test]
fn the_decoder_corrects_up_to_its_radius_and_names_only_with_enough_points() {
    let mut rng = Rng::new(6);
    let (a, xs) = (random(&mut rng, 3), Vec::from_iter((1..=9).map(Fp::small)));
    let mut ys = Vec::from_iter(xs.iter().map(|&x| a[0] + a[1] * x + a[2] * x * x));
    for errors in 0..5 {
        assert_eq!(decode(&xs, &ys, 2, 3) == Some(a.clone()), errors <= 3, "{errors} errors");
        ys[2 * errors] = ys[2 * errors] + Fp::ONE;
    }
    let misfit = |n: usize, off: &[usize]| {
        let points =
            (0..n).map(|i| a[0] + a[1] * xs[i] + a[2] * xs[i] * xs[i] + Fp::small(off.contains(&i) as i64));
        Misfit { parties: (1..=n as u8).collect(), degree: 2, values: vec![Column::P(points.collect())] }
    };
    assert_eq!(judge(&misfit(7, &[1, 4]), &[], &[], false).names, [2, 5]);
    assert_eq!(judge(&misfit(7, &[]), &[], &[], false), Default::default());
    // Among five parties one point off leaves four on the polynomial, which two cheaters could have helped to form.
    let narrow = judge(&misfit(5, &[1]), &[], &[], true);
    assert!(narrow.names.is_empty() && narrow.misfits && narrow.suspects == [2]);
    assert_eq!(judge(&misfit(5, &[1]), &[9], &[], true).names, [2], "with one cheater known, four points do");
}

#[test]
fn a_pair_counts_only_while_both_ends_are_unnamed() {
    // The true polynomial is zero. Parties 2 and 3 lie on one that meets it at 5, 6 and 7.
    let point = |i: i64, off: &[i64]| Fp::small(off.contains(&i) as i64 * (i - 5) * (i - 6) * (i - 7));
    let misfit = |off: &[i64]| {
        let points = (1..=8).map(|i| point(i, off)).collect();
        Misfit { parties: (1..=8).collect(), degree: 3, values: vec![Column::P(points)] }
    };
    for pair in [(1, 4), (4, 1)] {
        let verdict = judge(&misfit(&[2, 3]), &[1], &[pair], false);
        assert!(verdict.misfits && verdict.names.is_empty());
    }
    // Six points name the two ends of a pair, and nobody where no pair is known.
    assert_eq!(judge(&misfit(&[2, 3]), &[], &[(2, 3)], false).names, [2, 3]);
    assert!(judge(&misfit(&[2, 3]), &[], &[], false).names.is_empty());
}

#[test]
fn tags_and_session_keys_bind_all_their_inputs() {
    let mut chs = channels(&group(&[1, 2, 3], 1, 0, 0));
    let tag = chs[0].tag(b"a", 0, 1, b"x");
    assert_eq!(tag, chs[1].tag(b"a", 0, 1, b"x"));
    let others = [
        chs[0].tag(b"a", 1, 0, b"x"),
        chs[0].tag(b"b", 0, 1, b"x"),
        chs[0].tag(b"a", 0, 1, b"y"),
        chs[0].tag(b"a", 0, 2, b"x"),
    ];
    assert!(!others.contains(&tag));
    chs[0].view[63] ^= 1;
    assert_ne!(tag, chs[0].tag(b"a", 0, 1, b"x"));
    let keys = chs[0].session_keys().to_vec();
    assert!(
        keys[..64] == chs[1].session_keys()[..64]
            && keys[..64] != keys[64..]
            && keys[..64] != chs[0].pair_keys[64..128]
    );
    chs[0].session[0] ^= 1;
    chs[0].derive_session_keys();
    assert!(keys[..64] != chs[0].session_keys()[..64]);
}

#[test]
fn dealt_points_travel_under_a_pad() {
    let (group, deal) = (group(&[1, 2, 3, 4], 1, 0, 0), Deal { kept: true, counts: [16, 16] });
    let ch = &channels(&group)[0];
    // Party 1 draws its points at 2 and 3 from streams, so its point at 4 is twice the second less the first.
    let mut due = vec![Fp::ZERO; 8];
    for (label, j, adds) in [(POINT, 2, true), (POINT, 2, true), (POINT, 1, false)] {
        ch.draw(label, b"kept", &[[0, j]], adds, 8, &mut due, &[0]);
    }
    let sent = read_values::<Fp>(&deal.send(ch).1[..44]);
    assert!((0..8).all(|k| sent[k] != due[k]));
    ch.draw(DEAL, b"kept", &[[0, 3]], true, 8, &mut due, &[0]);
    assert_eq!(sent, due);
}

#[test]
fn rounding_takes_both_pads_and_a_dither_for_each_candidate() {
    let (group, count) = (group(&[1, 2, 3], 1, 0, 0), dist::COORDINATES);
    let (ch, mut task) = (&channels(&group)[1], moulin_majority::committee::Task::keygen(&committee(3)));
    task.group = group;
    let errors = |salt: u8, seed: u8| {
        let mut dithers = Dithers::new(&task, [0; 64]);
        dithers.salt = vec![salt; 64];
        let told = dithers
            .round(ch, &PARAMS, &[seed; 128], &vec![Fp::ZERO; 2 * count], &vec![Fq::ZERO; 2 * count], 2)
            .1;
        let (mut pad, mut pad_q) = (vec![Fp::ZERO; 2 * count], vec![Fq::ZERO; 2 * count]);
        ch.pad(ROUND_PAD, 0, &[0, 1, 2], &mut pad);
        ch.pad(FIELD_PAD, 0, &[0, 1, 2], &mut pad_q);
        let plain = [
            rounded(&PARAMS, &pad[..count], &[0; 2_816]).to_vec(),
            rounded(&PARAMS, &pad[count..], &[0; 2_816]).to_vec(),
        ]
        .concat();
        let error =
            |(k, y): (usize, Fq)| (y - pad_q[k] - plain[k] + Fq::from_i64(100_000)).value() as i64 - 100_000;
        Vec::from_iter(read_values::<Fq>(&told).into_iter().enumerate().map(error))
    };
    let first = errors(0, 0);
    assert!(
        first.iter().all(|e| e.abs() < 70_000) && first.iter().any(|e| e.abs() > 15_000),
        "only the dither is left"
    );
    let apart = |a: &[i64], b: &[i64]| a.iter().zip(b).filter(|(x, y)| (*x - *y).abs() < 3).count() < 30;
    assert!(
        apart(&first[..count], &first[count..])
            && apart(&first, &errors(1, 0))
            && apart(&first, &errors(0, 1))
    );
}

#[test]
fn a_sum_for_the_test_of_degrees_weighs_each_value_and_adds_a_blind() {
    let mut rng = Rng::new(8);
    let (r, values) = (element(&mut rng), random(&mut rng, 300));
    let (head, blind) = values.split_at(300 - moulin_majority::suite::D);
    let due = head.iter().rev().fold(K::ZERO, |sum, &x| (sum + K::of(x)) * r) + K::at(blind, 0);
    assert!(K::at(&fit_sum(r, &values[..70], &values[70..]), 0) == due);
    assert!(r * r.inv() == K::ONE);
}

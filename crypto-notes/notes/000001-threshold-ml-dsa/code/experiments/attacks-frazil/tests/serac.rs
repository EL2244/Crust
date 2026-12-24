//! Copies of signers of Serac, after the message.
mod serac_rig;

use attacks_frazil::{each, forges, inverse, outcome, quotient};
use harness::Meter;
use mldsa::{Poly, Q, Set::MlDsa65, ring};
use seed_engine::program::members;
use seed_engine::{Set, fq, prime, wire};
use serac::coordinator::{Turn, Want};
use serac::key::Group;
use serac::party::START;
use serac::profile::{Kind, Profile};
use serac::{Abort, Party, rule};
use serac_rig::common::{World, copies, hand};
use serac_rig::{Cell, Gap, Id, Rig, Shown, entry, generated, least, name, row, through_t, whole};

/// All signers open one attempt on a false top. Then they run again as copies, on another false top and on old or new
/// bytes for the noise. It says whether the key signs.
fn one_resumption(cell: Cell, noise: Option<u64>) -> bool {
    let mut x = Rig::filled(&row(cell, 2), "replays", 1);
    let (item, mut all) = (x.ready()[0], x.originals());
    let first = x.lead(&mut all, b"approved", item, (0, 2, 0)).unwrap();
    let again = x.lead(&mut x.copies(&x.w.signers, noise), b"approved", item, (1, 2, 0)).unwrap();
    whole(x.group(), &[x.gap(&first, &again, x.signers())]).1
}

fn signers((t, n, _): Cell) -> Set {
    ((1 << t) - 1) << (n - t)
}

#[test]
fn the_first_kind_falls_after_one_resumption() {
    let play = |&cell: &Cell| {
        format!(
            "{}, all signers corrupt or copied, one resumption, no release: the key on old noise bytes {}, on new ones {}",
            name(cell),
            one_resumption(cell, None),
            one_resumption(cell, Some(1))
        )
    };
    outcome("serac-first-kind", &each(&[(2, 3, 1), (3, 5, 2), (5, 9, 4)], play));
}

/// The term of D that a signer has sent on a view.
fn term(x: &Rig, on: &Shown, j: usize) -> u64 {
    let places = x.group().profile.parts(x.signers()).iter().filter(|y| y.2 >> j & 1 == 1).map(|y| y.1).sum();
    prime::take(&on.sent.last().unwrap().1[j].as_ref().unwrap()[wire::bytes(places, 23)..][..7], 1).unwrap()
        [0]
}

/// The size, the stages, the cheaters, the copied signer, and whether its noise is new.
type Roles = (Cell, usize, Set, usize, bool);

/// One signer is copied, f holders cheat, and the other signers are good, so they refuse to start again. On blocks that
/// it opens with good signers alone, two messages of the copy differ by its points of a multiple of s_2, which the points
/// of the cheaters complete. It counts the polynomials of s_2 that show after six resumptions, and says whether two
/// terms of D show a gap of its points.
fn beside_good((cell, stages, cheaters, j, noise): Roles, rules: u64) -> (usize, bool) {
    let mut x = Rig::filled(&row(cell, stages), "replays", 1);
    let (item, mut all, p) = (x.ready()[0], x.originals(), x.group().profile);
    all.iter_mut().for_each(|y| y.1.leave_out(rules));
    let first = x.lead(&mut all, b"approved", item, (0, stages, 0)).unwrap();
    let point =
        |y: &Party| prime::mul(y.attempt(item.0).unwrap().1.unwrap().1, prime::lagrange(x.signers(), j));
    let (before, known, mut bare) = (point(&all[j + cell.0 - cell.1].1), cheaters | 1 << j, true);
    for y in all.iter_mut().filter(|y| known >> y.0 & 1 == 0) {
        assert_eq!(y.1.sign(&x.approval(b"approved"), &entry(START, item.0, &[])), Err(Abort::Order));
    }
    let mut again = |i: u64| {
        let mut copy = x.copies(&[j], noise.then_some(i));
        copy[0].1.leave_out(rules);
        let view = x.lead(&mut copy, b"approved", item, (i, stages, 0)).unwrap();
        bare &= prime::sub(term(&x, &view, j), term(&x, &first, j)) == prime::sub(point(&copy[0].1), before);
        let by: Poly = core::array::from_fn(|i| ring::mul(Q - 16, ring::sub(view.c[i], first.c[i])));
        let mut rest = vec![0; 1536];
        for l in members(cheaters) {
            let mut points = x.w.parties[l].secrets().0.points().1.to_vec();
            ring::vector_intt(&mut points, 6);
            let shifted = points.iter().flat_map(|y| ring::multiply(&by, y));
            rest.iter_mut()
                .zip(shifted)
                .for_each(|(s, v)| *s = ring::add(*s, ring::mul(v, fq::lagrange(known, l))));
        }
        let alone = |v: &Shown| x.sums(&v.of(1 << j), &v.of(1 << j), Set::MAX);
        let opens =
            |l: usize| p.parts(x.signers()).into_iter().find(|y| l % p.cores.block() < y.0 + y.1).unwrap().2;
        let value = |((l, a), (_, b)): ((usize, u32), (usize, u32))| {
            let weight = ring::mul(fq::lagrange(known, j), inverse(fq::lagrange(opens(l), j)));
            (l, ring::add(rest[l], ring::mul(ring::sub(a, b), weight)))
        };
        let own = alone(&view).into_iter().zip(alone(&first)).filter(|y| opens(y.0.0) & known == 1 << j);
        Gap::new((&first.c, &view.c), own.map(value).collect())
    };
    let gaps: Vec<_> = (1..=6).map(&mut again).collect();
    (whole(x.group(), &gaps).0, bare)
}

#[test]
fn pads_with_good_signers_hide_the_messages_of_a_copy() {
    let play = |&roles: &Roles| {
        let (built, bare) = (beside_good(roles, 0), beside_good(roles, rule::PADS));
        format!(
            "{}, {} stages, cheaters {:?}, a copy of {} on {} noise bytes, six resumptions: {} polynomials of s2 show, \
             and its points of D {}; with no pads after the message {} and {}",
            name(roles.0),
            roles.1,
            members(roles.2),
            roles.3,
            if roles.4 { "new" } else { "old" },
            built.0,
            built.1,
            bare.0,
            bare.1
        )
    };
    let first = [((2, 3, 1), 2, 1, 2, false), ((3, 5, 2), 2, 3, 4, true)];
    let second = [
        ((3, 4, 1), 2, 1, 3, true),
        ((3, 3, 1), 3, 1, 1, false),
        ((5, 5, 2), 3, 3, 3, false),
        ((5, 7, 2), 3, 3, 4, false),
    ];
    outcome("serac-good-signers", &each(&[&first[..], &second].concat(), play));
}

/// The signers with the numbers b to b + f, which open block b.
fn run(cell: Cell, b: usize) -> Set {
    let all = members(signers(cell));
    (b..=b + cell.2).fold(0, |s, i| s | 1 << all[i % cell.0])
}

/// The message of a copy does not depend on who else runs again. So copies of all signers run once for each replay, and
/// each choice of roles reads the messages of its cheaters and its copy alone.
fn second_kind(cell: Cell, stages: usize, most: usize) -> Vec<String> {
    let mut x = Rig::filled(&row(cell, stages), "replays", 1);
    let (item, mut all) = (x.ready()[0], x.originals());
    let first = x.lead(&mut all, b"approved", item, (0, stages, 0)).unwrap();
    let again = |i| x.lead(&mut x.copies(&x.w.signers, None), b"approved", item, (i, stages, 0)).unwrap();
    let (views, g): (Vec<_>, _) = ((1..=most as u64).map(again).collect(), x.group());
    let gaps = |who, openers| views.iter().map(|v| x.gap(&first, &v.of(who), openers)).collect::<Vec<_>>();
    let one = |b: usize| {
        let gaps = gaps(run(cell, b), run(cell, b));
        let (five, with_t) =
            (least(most, |&k| whole(g, &gaps[..k]).1), least(most, |&k| through_t(g, &gaps[..k])));
        format!(
            "{}, {stages} stages, f cheaters and one copy open block {b}: {} polynomials of s2 show; replays for the \
             key by whole polynomials {five}, by equations on s1 {with_t}",
            name(cell),
            whole(g, &gaps).0
        )
    };
    (0..cell.0).map(one).collect()
}

#[test]
fn blocks_of_the_second_kind_open_again() {
    let all = [((5, 5, 2), 3, 7), ((5, 7, 2), 3, 7), ((5, 5, 2), 2, 7), ((3, 3, 1), 3, 5), ((3, 3, 1), 2, 5)];
    outcome(
        "serac-second-kind",
        &each(&all, |&(cell, stages, most)| second_kind(cell, stages, most)).concat(),
    );
}

#[test]
fn a_copy_with_several_attempts_takes_one_resumption() {
    let play = |&(cell, b, most): &(Cell, usize, usize)| {
        let (mut x, openers) = (Rig::filled(&row(cell, 3), "several", most + 1), run(cell, b));
        let (items, mut all, mut copies) = (x.ready(), x.originals(), x.copies(&members(openers), None));
        let mut one = |k: usize| {
            let first = x.lead(&mut all, b"approved", items[k], (2 * k as u64, 3, 0)).unwrap();
            x.gap(
                &first,
                &x.lead(&mut copies, b"approved", items[k], (2 * k as u64 + 1, 3, 0)).unwrap(),
                openers,
            )
        };
        let (gaps, g): (Vec<_>, _) = ((0..most).map(&mut one).collect(), x.group());
        let (five, with_t) =
            (least(most, |&k| whole(g, &gaps[..k]).1), least(most, |&k| through_t(g, &gaps[..k])));
        format!(
            "{}, 3 stages, block {b}, one resumption and one approval: ready attempts for the key by whole \
             polynomials {five}, by equations on s1 {with_t}",
            name(cell)
        )
    };
    outcome(
        "serac-several-attempts",
        &each(&[((3, 3, 1), 1, 5), ((3, 3, 1), 0, 5), ((5, 5, 2), 2, 7), ((5, 7, 2), 2, 7)], play),
    );
}

#[test]
fn copies_of_all_signers_open_all_blocks_on_new_noise() {
    let play = |&cell: &Cell| {
        let key = one_resumption(cell, Some(1));
        format!("{}, all signers copied, new noise bytes, one resumption of each: the key {key}", name(cell))
    };
    outcome("serac-new-noise-all", &each(&[(3, 3, 1), (3, 4, 1), (5, 5, 2), (5, 7, 2)], play));
}

/// Whether s_1 signs beside the public key alone: s_2 is any short vector that meets the high bits of t.
fn signs_in_public(g: &Group, s: &[u32]) -> bool {
    let (mut t, high) = ([[0; 256]; 6], |x| mldsa::round::power2round(x).0);
    g.matrix().times(s.as_chunks().0, &mut t);
    for (x, y) in t.as_flattened_mut().iter_mut().zip(g.t().as_flattened()) {
        let near = [0, 1, -1, 2, -2, 3, -3, 4, -4].map(|k| ring::add(*x, ring::from_signed(k)));
        *x = near.into_iter().find(|&v| high(v) == high(*y)).unwrap_or(*x);
    }
    forges(g.pk(), &t, s)
}

#[test]
#[ignore = "about two minutes of processor time"]
fn two_signatures_of_a_copied_group_give_the_key() {
    const LABELS: [&str; 16] =
        ["0", "1", "2", "3", "4", "5", "6", "7", "8", "9", "a", "b", "c", "d", "e", "f"];
    let group = |&(cell, label): &(Cell, &'static str)| {
        let first = generated(&row(cell, 2), label);
        let (shares, keys) = (0..cell.1).map(|j| copies::store(&first, j)).unzip();
        let mut second = World::of(shares, keys, first.seeds);
        second.coordinator.look_ahead = false;
        let sign = |mut w: World, message: &[u8]| {
            let sig = w.sign(&mut Meter::new(cell.1), b"", message, [6, 6, 12]).unwrap();
            let (mut z, mut hints) = ([[0; 256]; 5], [[false; 256]; 6]);
            assert!(mldsa::encode::sig_decode(MlDsa65, &sig, &mut z, &mut hints));
            (z, mldsa::sample::challenge(MlDsa65, &sig), w.coordinator.counts.tried)
        };
        let g = first.parties[0].group().clone();
        let (a, b) = (sign(first, b"first"), sign(second, b"second"));
        let found = quotient(a.0.as_flattened(), b.0.as_flattened(), &a.1, &b.1);
        (a.2 == b.2, found.is_some_and(|s| signs_in_public(&g, &s)))
    };
    let line = |cell: Cell| {
        let ends = each(&LABELS.map(|label| (cell, label)), group);
        let count = |same, key: bool| ends.iter().filter(|x| x.0 == same && (x.1 || !key)).count();
        format!(
            "{}, 16 groups run twice on the same bytes: {} signed two messages on one attempt, and {} of these pairs \
             give the key; {} of the {} other pairs do",
            name(cell),
            count(true, false),
            count(true, true),
            count(false, true),
            count(false, false)
        )
    };
    outcome("serac-two-signatures", &[(2, 3, 1), (3, 3, 1)].map(line));
}

/// All holders run again on the same salts under an honest coordinator, for another message, on old or new noise bytes.
#[test]
fn new_noise_on_old_salts_signs_twice_on_one_nonce() {
    let run = |&(noise, message): &(u64, &[u8])| {
        let (mut x, mut signed) = (Rig::new(&row((3, 3, 1), 2), "salts"), Vec::new());
        for (want, count) in [(Want::Kits, 48), (Want::Nonces, 24), (Want::Attempts, 24)] {
            x.batch(want, count, noise);
        }
        let mut turn = x.w.coordinator.begin(b"", message).unwrap();
        while let Turn::Send(entries) = turn {
            let (nonce, c) = x.w.coordinator.current().map(|y| (y.4[0], y.3.c)).unwrap();
            let sent = hand::answers(&mut x.w, message, &entries).unwrap();
            turn = x.w.coordinator.round(&sent).unwrap();
            if let Turn::Signed(sig) = &turn {
                let (mut z, mut hints) = ([[0; 256]; 5], [[false; 256]; 6]);
                assert!(mldsa::encode::sig_decode(MlDsa65, sig, &mut z, &mut hints));
                signed.push((nonce, c, z));
                turn = x.w.coordinator.begin(b"", message).unwrap();
            }
        }
        (x.group().clone(), signed)
    };
    let runs = each(&[(0, &b"first"[..]), (1, b"second"), (0, b"second")], run);
    let line = |other: usize, bytes: &str| {
        let pairs = runs[0].1.iter().flat_map(|a| runs[other].1.iter().map(move |b| (a, b)));
        let (mut squares, mut count, mut keys) = ([0.0; 2], [0; 2], 0);
        for (a, b) in pairs {
            let (one, gap) = ((a.0 == b.0) as usize, a.2.as_flattened().iter().zip(b.2.as_flattened()));
            squares[one] +=
                gap.map(|(x, y)| (ring::centre(ring::sub(*x, *y)) as f64).powi(2) / 1280.0).sum::<f64>();
            count[one] += 1;
            let found = quotient(a.2.as_flattened(), b.2.as_flattened(), &a.1, &b.1);
            keys += found.is_some_and(|s| signs_in_public(&runs[0].0, &s)) as usize;
        }
        let thousands = |i: usize| (squares[i] / count[i] as f64).sqrt() / 1000.0;
        format!(
            "3 of 3, {bytes} noise bytes: {} pairs of signatures on one nonce differ with a deviation of {:.0} thousand, \
             {} pairs on two nonces with {:.0} thousand; {keys} pairs give the key by division",
            count[1],
            thousands(1),
            count[0],
            thousands(0)
        )
    };
    outcome("serac-one-nonce", &[line(1, "new"), line(2, "old")]);
}

/// The noise of signer j in an attempt, up to the rounding of its centre.
fn noise(x: &Party, id: Id, nonce: &serac::order::Name) -> Vec<i32> {
    let (y, a) = (&x.attempt(id).unwrap().0.y, &x.nonce(nonce).unwrap().share);
    let centre = |l: usize| ((Q as u64 * a[l] as u64 + 65536) >> 17) as u32 % Q;
    (0..1280).map(|l| ring::centre(ring::sub(y[l], centre(l)))).collect()
}

#[test]
#[ignore = "about two minutes of processor time"]
fn releases_on_new_noise_share_their_masks() {
    let play = |&(cell, p): &(Cell, Profile)| {
        let (mut x, j, last) =
            (Rig::filled(&p, "noise", 16), cell.1 - 1, 3 + (p.kind == Kind::First) as usize);
        let (a, mut turn) = (x.approval(b"approved"), x.w.coordinator.begin(b"", b"approved").unwrap());
        let (mut entries, mut truth) = (Vec::new(), Vec::new());
        let own = loop {
            let Turn::Send(now) = turn else { panic!("no release") };
            let (id, step, nonce) = x.w.coordinator.current().map(|y| (y.0, y.1, y.4[0])).unwrap();
            if step == 3 {
                truth = noise(&x.w.parties[j], id, &nonce);
            }
            let mut sent = hand::answers(&mut x.w, b"approved", &now).unwrap();
            entries.push(now[cell.0 - 1].clone());
            if step == last {
                break sent.remove(cell.0 - 1);
            }
            turn = x.w.coordinator.round(&sent).unwrap();
        };
        let again = |bytes| {
            let mut copy = x.copy_with(j, bytes).0;
            entries.iter().map(|e| copy.sign(&a, e).unwrap()).last().unwrap()
        };
        let response = |m: &[u8]| wire::take_residues(&m[m.len() - 3680..], 1280).unwrap();
        let (first, mut left) = (response(&own), truth.iter().map(|&v| v as f64).collect::<Vec<_>>());
        let size = |v: &[f64]| v.iter().map(|e| e * e).sum::<f64>().sqrt();
        let whole = size(&left);
        for other in (1..=16).map(|i| response(&again(Some(i)))) {
            (0..1280).for_each(|l| left[l] -= ring::centre(ring::sub(first[l], other[l])) as f64 / 16.0);
        }
        format!(
            "{}{}, one copy beside good signers, 16 releases on the true view and new noise bytes: {:.2} of its noise is \
             left; on the old bytes it repeats its release: {}",
            name(cell),
            if p.sealed { ", sealed" } else { "" },
            size(&left) / whole,
            again(None) == own
        )
    };
    let all = [(2, 3, 1), (3, 5, 2), (3, 3, 1), (5, 5, 2)].map(|cell| (cell, row(cell, 2)));
    let sealed = ((3, 3, 1), row((3, 3, 1), 2).sealed());
    outcome("serac-new-noise-one", &each(&[&all[..], &[sealed]].concat(), play));
}

#[test]
fn copies_of_all_signers_mask_twice_with_one_kit() {
    let play = |&cell: &Cell| {
        let gap = |other: usize| {
            let mut x = Rig::filled(&row(cell, 2), "mask", 1);
            let (id, kits, mut all) = (x.ready()[0].0, x.w.coordinator.free(0).1, x.originals());
            let (first, mut copies) = (
                x.lead(&mut all, b"approved", (id, kits[0]), (0, 2, 0)).unwrap(),
                x.copies(&x.w.signers, None),
            );
            let second = x.lead(&mut copies, b"approved", (id, kits[other]), (1, 2, 0)).unwrap();
            let sum = |on| x.w.signers.iter().map(|&j| term(&x, on, j)).fold(0, prime::add);
            // The number T of a view, from the points of D less those of the mask.
            let point = |y: &(usize, Party)| {
                let (kit, d) = y.1.attempt(id).unwrap().1.unwrap();
                prime::mul(prime::lagrange(x.signers(), y.0), prime::sub(d, kit.mask))
            };
            let number = |who: &[(usize, Party)]| who.iter().map(point).fold(0, prime::add);
            prime::sub(sum(&first), sum(&second)) == prime::sub(number(&all), number(&copies))
        };
        format!(
            "{}, all signers corrupt or copied: two values of D differ by two numbers T with no mask on one kit {}, on \
             two kits {}",
            name(cell),
            gap(0),
            gap(1)
        )
    };
    outcome("serac-mask-twice", &each(&[(2, 3, 1), (3, 5, 2), (3, 3, 1), (5, 5, 2)], play));
}

/// variants/serac-noise-batch.toml and serac-noise-attempt.toml take one name out of the seed.
#[test]
fn the_seed_of_the_noise_names_batch_and_attempt() {
    let play = |&cell: &Cell| {
        let mut x = Rig::new(&row(cell, 2), "bytes");
        for (want, count) in [(Want::Kits, 8), (Want::Nonces, 4), (Want::Attempts, 2), (Want::Attempts, 2)] {
            x.batch(want, count, 0);
        }
        let (ready, j) = (x.w.coordinator.ready(), cell.1 - 1);
        let all: Vec<_> = ready.iter().map(|y| (y.0, noise(&x.w.parties[j], y.0, &y.1[0]))).collect();
        let near = |a: &[i32], b: &[i32]| a.iter().zip(b).filter(|y| (y.0 - y.1).abs() <= 1).count();
        let other = |test: fn(&Id, &Id) -> bool| {
            near(&all[0].1, &all.iter().find(|y| test(&y.0, &all[0].0)).unwrap().1)
        };
        format!(
            "{}, the same 48 bytes in two batches: of 1280 places of noise an attempt shares {} with the other one of \
             its batch, and {} with the one of its number in the other batch",
            name(cell),
            other(|a, b| a.0 == b.0 && a.1 != b.1),
            other(|a, b| a.0 != b.0 && a.1 == b.1)
        )
    };
    outcome("serac-noise-seed", &each(&[(2, 3, 1), (3, 4, 1)], play));
}

#[test]
fn a_copy_of_a_helper_repeats_its_deposits() {
    let deposits = |&cell: &Cell| {
        let x = Rig::filled(&row(cell, 2), "deposits", 2);
        let (again, first) = (x.copy_with(0, Some(1)).1, x.answers.iter().map(|y| &y[0]));
        let bytes: usize = again.iter().map(Vec::len).sum();
        format!(
            "{}, a copy of a helper repeats its {bytes} bytes of deposits: {}",
            name(cell),
            again.iter().eq(first)
        )
    };
    outcome("serac-deposits", &each(&[(2, 3, 1), (3, 5, 2)], deposits));
}

//! Keys: shares, seeds, the key check and the nonce's shape.
#[allow(dead_code)]
#[path = "common/keys.rs"]
mod keys;

use glaze::draw::Draw;
use glaze::key::KeyCheck;
use harness::seed::Seeds;
use harness::{Meter, Phase};
use mldsa::keccak::Xof;
use mldsa::ring;
use pingo::key::{self, Group};
use pingo::params::{Derived, ROWS, Row, derive, row};
use pingo::ramp::Ramp;
use pingo::{Abort, ext, hash, keygen, nonce, shape};

fn spread(row: &Row) -> Vec<usize> {
    (0..row.t).map(|p| p * row.n / row.t).collect()
}

#[test]
fn each_place_of_a_certificate_takes_its_own_key() {
    let row = ROWS.iter().min_by_key(|r| r.n).unwrap();
    let own: Vec<_> = (1..=row.n).map(|i| [i as u8; 64]).collect();
    let description = keygen::describe(row, &own.iter().map(keygen::enrol).collect::<Vec<_>>()).unwrap();
    let sign = |by: usize, place: usize| {
        let mut seed = [0; 32];
        Xof::labelled(b"pingo/enrol-identity").with(&own[by]).finish().squeeze(&mut seed);
        ext::sign(&seed, b"pingo/certify", &[&[7; 64][..], &hash::number(place)].concat(), &[0; 32]).unwrap()
    };
    let second = |by: usize| {
        let all: Vec<_> = (0..row.n).flat_map(|j| sign(if j == 1 { by } else { j }, j)).collect();
        keygen::certified(&description, &[7; 64], &all).err()
    };
    assert_eq!([second(1), second(0)], [None, Some(Abort::Test)]);
}

#[test]
fn shares_of_each_turn_sum_to_the_key_and_its_fraction() {
    for row in ROWS.iter().filter(|r| r.n <= 13) {
        let set = spread(row);
        let dealt = keys::pieces(row, &[], &[1; 64]).unwrap();
        let (g, keys) = keys::deal(row, &set, &[1; 64]).unwrap();
        for turn in 0..row.turns() {
            let mut sum = vec![[0; 256]; 5];
            for p in row.actives(turn) {
                let share = &keys[p].turns[turn].as_ref().unwrap().share;
                (0..5).for_each(|j| ring::add_assign(&mut sum[j], &share[j]));
            }
            assert_eq!(keys.iter().filter(|k| k.turns[turn].is_some()).count(), row.active);
            for c in 0..1280 {
                let secret = ring::reduce_signed(dealt.total[c] >> 10);
                assert_eq!(ring::sub(sum[c / 256][c % 256], g.fraction[c / 256][c % 256]), secret);
            }
        }
        let secret: Vec<[i64; 256]> =
            dealt.total.chunks(256).map(|p| core::array::from_fn(|i| p[i] >> 10)).collect();
        assert_eq!(
            glaze::fips::Public::of_key(glaze::params::Format::MlDsa65, g.public.rho, &secret).pk,
            g.public.pk
        );
    }
}

#[test]
fn holders_of_a_group_derive_one_seed_and_a_store_gives_the_dealt_key() {
    for (t, n, active) in [(5, 7, 3), (7, 10, 4), (7, 10, 7)] {
        let row = row(t, n, active).unwrap();
        let set = spread(&row);
        let (_, keys) = keys::deal(&row, &set, &[2; 64]).unwrap();
        let mut seen = std::collections::HashMap::new();
        for k in &keys {
            let sets = k.seeds.groups.iter().copied().zip(&k.seeds.seeds);
            let pairs = (0..t).map(|p| (k.pair(p), &k.pairs[p]));
            sets.chain(pairs).for_each(|(group, seed)| assert_eq!(*seen.entry(group).or_insert(seed), seed));
        }
        let distinct: std::collections::HashSet<_> = seen.values().collect();
        assert_eq!(distinct.len(), seen.len());
        let dealt = keys::pieces(&row, &[], &[2; 64]).unwrap();
        for k in &keys {
            let own = dealt.store(set[k.place()]).key(&set).unwrap();
            assert!(own.pairs == k.pairs && own.seeds.seeds == k.seeds.seeds);
            // The own seed is that of the group of one, whose root hashes all seeds of the party.
            let (g, alone, store) = (&dealt.group, 1u64 << set[k.place()], dealt.store(set[k.place()]));
            let root = pingo::ramp::root(&g.sid, alone).with(store.bytes()).digest64();
            let sigma =
                mldsa::keccak::Xof::labelled(b"pingo/key-sigma").with(&g.kid).with(&alone.to_le_bytes());
            assert_eq!(own.pairs[k.place()], sigma.with(&root).digest32());
            for (a, b) in own.turns.iter().zip(&k.turns) {
                let parts = |x: &Option<Box<pingo::key::Turn>>| {
                    x.as_ref().map(|x| (x.share.clone(), x.shape.rest.clone(), x.shape.kappa, x.shape.phi))
                };
                assert_eq!(parts(a), parts(b));
            }
        }
    }
}

fn words(label: &[u8], count: usize) -> Vec<i128> {
    let mut bytes = vec![0; 16 * count];
    Xof::shake256().with(label).finish().squeeze(&mut bytes);
    bytes.chunks(16).map(|b| i128::from_le_bytes(b.try_into().unwrap())).collect()
}

fn digest(values: impl Iterator<Item = i128>) -> String {
    let bytes: Vec<u8> = values.flat_map(i128::to_le_bytes).collect();
    Xof::shake256().with(&bytes).digest32()[..16].iter().map(|b| format!("{b:02x}")).collect()
}

fn polys(values: &[i128], each: impl Fn(usize, i128) -> i128) -> Vec<[i64; 256]> {
    (0..11).map(|j| core::array::from_fn(|i| each(usize::from(j >= 5), values[256 * j + i]) as i64)).collect()
}

#[test]
fn vectors_of_shape_and_centre() {
    let mut seen = 0;
    for line in include_str!("../vectors/shape.txt").lines().filter(|l| !l.starts_with('#')) {
        let w: Vec<&str> = line.split(' ').collect();
        let n: Vec<usize> = w[..5].iter().map(|x| x.parse().unwrap()).collect();
        let row = row(n[0], n[1], n[2]).unwrap();
        let bound = |part: usize| n[3 + part] as i128;
        let drawn = words(format!("rest{}", n[0]).as_bytes(), 2816);
        let rest = polys(&drawn, |part, v| v.rem_euclid(2 * bound(part) + 1) - bound(part));
        let made = shape::shape(&derive(&row), &rest, Ramp::new(&row).unwrap().scale());
        seen += 1;
        let Ok(s) = made else {
            assert_eq!((w[5], made.err()), ("fails", Some(KeyCheck::Pad)));
            continue;
        };
        let g: Vec<i128> = words(b"g", 256).iter().map(|v| v >> 46).collect();
        let n0 = polys(&words(b"n0", 2816), |part, v| v >> (110 + 3 * part));
        let c = nonce::centres(&s, &shape::variances(&row), &g, &n0);
        let got = [
            digest(s.kappa.iter().map(|&x| x as i128)),
            digest(s.inverse.into_iter()),
            digest(s.phi.into_iter()),
            digest(c.iter().flatten().copied()),
        ];
        assert_eq!(got, w[5..]);
    }
    assert_eq!(seen, 4);
}

/// A rest at the edge of its range fails the check with no overflow, one step further it is refused first, and a rest
/// of zero passes on the floor of kappa.
#[test]
fn the_check_bears_extreme_rests() {
    for row in &ROWS {
        let (d, scale) = (derive(row), Ramp::new(row).unwrap().scale());
        let edge = |more: i64| -> Vec<[i64; 256]> {
            (0..11).map(|j| [if j < 5 { 128 * scale } else { -32 * scale - more }; 256]).collect()
        };
        let first = if row.active > 4 { KeyCheck::Range } else { KeyCheck::Pad };
        assert_eq!(shape::check(&d, &edge(0), scale), Err(first), "{row:?}");
        assert_eq!(shape::check(&d, &edge(1), scale), Err(KeyCheck::Range));
        let floor = shape::shape(&d, &[[0; 256]; 11], scale).unwrap();
        assert!(floor.kappa[0] == 5910 && floor.kappa[1..] == [0; 255]);
    }
}

/// A rest with one coefficient in each polynomial has a flat spectrum, so that only the sign of R refuses it. Under a
/// large B, only the range of kappa refuses a long rest.
#[test]
fn the_check_tests_the_sign_of_the_room_and_the_range_of_kappa() {
    let row = row(5, 7, 5).unwrap();
    let (mut d, scale) = (derive(&row), Ramp::new(&row).unwrap().scale());
    let most = |j: usize| if j < 5 { 128 * scale } else { 32 * scale };
    let flat =
        |cut: i64| (0..11).map(|j| core::array::from_fn(|i| most(j) / cut * (i == 0) as i64)).collect();
    let signs = words(b"signs", 2816);
    let long = |cut: i64| polys(&signs, |part, v| (most(5 * part) / cut) as i128 * v.signum());
    let check = |d: &Derived, rest: Vec<[i64; 256]>| shape::check(d, &rest, scale);
    assert_eq!((check(&d, flat(2)), check(&d, flat(1))), (Ok(()), Err(KeyCheck::Pad)));
    d.b = 1 << 23;
    assert_eq!((check(&d, long(7)), check(&d, long(2))), (Ok(()), Err(KeyCheck::Range)));
}

#[test]
fn a_store_tests_signer_sets_and_active_sets() {
    let store = keys::pieces(&row(5, 7, 3).unwrap(), &[], &[3; 64]).unwrap().store(2);
    assert!(store.group_seeds(&[0, 1, 2, 3, 6]).is_ok() && store.shares(&[0b100_0101]).is_ok());
    let sets = [&[0, 1, 2, 3][..], &[0, 1, 2, 3, 7], &[1, 0, 2, 3, 4], &[0, 2, 2, 3, 4], &[0, 1, 3, 4, 5]];
    for set in sets.into_iter().chain([&[0, 1, 2, 3, 4, 5][..]]) {
        assert_eq!(store.key(set).err(), Some(Abort::Refused));
        assert_eq!(store.group_seeds(set).err(), Some(Abort::Refused));
    }
    assert!(store.group().admits(&[0, 1, 2, 3, 4]) && !store.group().admits(&[0, 1, 2, 3, 4, 5]));
    for active in [0b1000_0101, 0b100_1001, 0b100_0100, 0b100_0111] {
        assert_eq!(store.shares(&[0b111, active]).err(), Some(Abort::Refused));
    }
}

/// The rest is the share less the weighed estimates, each formed here as the sum of the pieces of its group and its
/// noise.
#[test]
fn a_rest_subtracts_the_estimates() {
    let row = row(7, 10, 4).unwrap();
    let dealt = keys::pieces(&row, &[], &[3; 64]).unwrap();
    let (g, party, active) = (&dealt.group, 2, 0b10_0010_0101u64);
    let both = dealt.store(party).shares(&[active]).unwrap().remove(0);
    let (mut share, mut known) = (vec![0i64; 2816], vec![0i64; 2816]);
    let beta = [41_652, 10_773, 12_274, 9_964];
    let noises = dealt.noises(1 << party).unwrap();
    let weight = |group: u64| beta[(group & active).count_ones() as usize - 1];
    for (group, noise) in &noises {
        known.iter_mut().zip(noise.as_flattened()).for_each(|(x, &y)| *x += weight(*group) * y as i64);
    }
    for (&u, seed) in dealt.holders.iter().zip(&dealt.seeds).filter(|(u, _)| (*u >> party) & 1 == 1) {
        let mut piece = vec![[0; 256]; 11];
        assert!(g.ramp.piece(&g.sid, &g.salt, u, seed, &mut piece));
        let sum: i64 = noises.iter().filter(|x| x.0 & u == x.0).map(|x| weight(x.0)).sum();
        for (c, &y) in piece.as_flattened().iter().enumerate() {
            share[c] += 12 / (u & active).count_ones() as i64 * y as i64;
            known[c] += sum * y as i64;
        }
    }
    let rest: Vec<i64> = (0..2816).map(|c| share[c] - ((12 * known[c] + (1 << 19)) >> 20)).collect();
    assert!(both.0.as_flattened() == share && both.1.as_flattened() == rest);
}

/// For a standard normal latent the nonce has the variance of its draw along the shift c x, and for a latent of zero
/// the variance that is left.
#[test]
fn the_nonce_keeps_its_variance_along_the_shift() {
    let row = row(17, 25, 17).unwrap();
    let v = shape::variances(&row).map(|x| x as f64);
    let scale = Ramp::new(&row).unwrap().scale();
    let bound = [11_354_112, 2_322_432];
    let rest = polys(&words(b"rest17", 2816), |p, x| x.rem_euclid(2 * bound[p] + 1) - bound[p]);
    let s = shape::shape(&derive(&row), &rest, scale).unwrap();
    let sampler = gauss::Shape::new((v[0] as u64, 1), (v[1] as u64, 1), 5, 6);
    let along = |y: &dyn Fn(usize, usize) -> f64| -> f64 {
        (0..11)
            .map(|j| (0..256).map(|i| y(j, i) * rest[j][i] as f64).sum::<f64>() / v[usize::from(j >= 5)])
            .sum()
    };
    let energy = along(&|j, i| rest[j][i] as f64);
    let (mut r, count) = (Draw::new("pingo/test", &[b"nonce"]), 1500);
    let (mut with, mut without) = (0.0, 0.0);
    for _ in 0..count {
        let mut blocks = vec![[0; 136]; sampler.blocks()];
        blocks.iter_mut().for_each(|b| r.fill(b));
        let mut n0 = vec![[0; 256]; 11];
        let (one, two) = n0.split_at_mut(5);
        assert!(sampler.sample(&blocks, one, two));
        let n0: Vec<[i64; 256]> = n0.iter().map(|p| p.map(i64::from)).collect();
        let g = glaze::normal::vector_wide(&mut r, 256);
        for (g, sum) in [(&g, &mut with), (&vec![0; 256], &mut without)] {
            let c = nonce::centres(&s, &shape::variances(&row), g, &n0);
            *sum += along(&|j, i| c[j][i] as f64 / 2f64.powi(64)).powi(2) / energy / count as f64;
        }
    }
    // With the latent left out, almost nothing of the variance stays in this direction.
    assert!((with - 1.0).abs() < 0.15 && without < 0.1, "{with} {without}");
}

/// The first try on this seed has a coefficient q - 1 in its image, which would give the cell 1024.
#[test]
fn a_nonce_is_drawn_again_at_the_last_value() {
    let (g, keys) = keys::deal(&row(5, 7, 3).unwrap(), &[0, 1, 2, 3, 4], &[2; 64]).unwrap();
    let turn = keys[0].turns[0].as_ref().unwrap();
    let mut r = Draw::new("pingo/test", &[b"again", &2965u32.to_le_bytes()]);
    let nonce = nonce::build(&mut r, &g, turn, &[0; 256]);
    assert!(nonce.cells.as_flattened().iter().all(|&x| x < 1024));
}

#[test]
fn the_relay_refuses_a_long_list() {
    let row = row(5, 5, 3).unwrap();
    let own: Vec<[u8; 64]> = (0..5).map(|i| [i; 64]).collect();
    let description = keygen::describe(&row, &own.iter().map(keygen::enrol).collect::<Vec<_>>()).unwrap();
    let start = |i: usize| {
        keygen::KeyGen::start(&own[i], &keygen::digest(&description), i, &description, &[9; 64]).unwrap().1
    };
    let (mut relay, mut sent): (_, Vec<_>) =
        (keygen::Relay::new(&description).unwrap(), (0..5).map(start).collect());
    sent.push(sent[4].clone());
    assert_eq!(relay.round(&sent).err(), Some(Abort::Refused));
    assert!(relay.round(&sent[..5]).is_ok());
}

#[test]
fn key_generation_gives_stores_that_fit_one_key() {
    for (t, n, active) in [(5, 7, 3), (7, 10, 4)] {
        let row = row(t, n, active).unwrap();
        let mut meter = Meter::new(n);
        let made = (0..5).find_map(|run| keys::generate(&mut meter, &row, Seeds::Fixed("keygen"), run).ok());
        let (g, stores) = made.unwrap();
        let set = spread(&row);
        let keys: Vec<_> = set.iter().map(|&i| stores[i].key(&set).unwrap()).collect();
        // The shares of a turn, less the fraction, have t less a short vector as their image.
        let mut sum = vec![[0; 256]; 11];
        for p in row.actives(1) {
            let share = &keys[p].turns[1].as_ref().unwrap().share;
            (0..5).for_each(|j| ring::add_assign(&mut sum[j], &share[j]));
        }
        (0..5).for_each(|j| ring::sub_assign(&mut sum[j], &g.fraction[j]));
        let image = keygen::image_of(&g.public.rho, &sum);
        for c in 0..1536 {
            let (j, i) = (c / 256, c % 256);
            let t = ring::reduce_signed(((g.public.t1[j][i] as i64) << 13) + g.public.t0[j][i]);
            assert!(ring::centre(ring::sub(t, image[j][i])).abs() < 400);
        }
        assert_eq!(keys[0].pairs[1], keys[1].pairs[0]);
    }
}

/// Each byte of each reply is bound: one changed bit in any part of a reply ends the run, at the receiver's next test
/// or, for a padded value of another party, at the load. The twin with no change passes.
#[test]
fn a_changed_reply_ends_the_run() {
    let row = row(5, 5, 3).unwrap();
    // The last step at which party 2 sent a message.
    let last = std::rc::Rc::new(std::cell::Cell::new(0));
    let run = |step: usize, at: isize| {
        let (mut meter, seen) = (Meter::new(5), last.clone());
        meter.tamper(move |hop, mut bytes| {
            if hop.phase == Phase::Keygen && hop.step == step && hop.party == 2 && !hop.from_party {
                let place = at.rem_euclid(bytes.len() as isize) as usize;
                bytes[place] ^= 1;
            }
            if hop.party == 2 && hop.from_party {
                seen.set(hop.step);
            }
            Some(bytes)
        });
        keys::generate(&mut meter, &row, Seeds::Fixed("changed"), 0).err()
    };
    let (test, refused) = (Some("Aborted(Test)".to_string()), Some("Aborted(Refused)".to_string()));
    assert_eq!(run(9, 0), None);
    // Another's cm, the own cm, a ciphertext, a sealed seed and a tag.
    for (at, why) in [(0, &test), (128, &refused), (320, &test), (320 + 1568, &test), (-1, &test)] {
        assert_eq!(&run(1, at), why, "{at}");
    }
    // A coin and a same; another's com, padded fraction and padded image; the first, the own and the last sd; a
    // signature. A padded value of another party moves the record of this one, so the certificate fails.
    let later = [(2, 0), (2, -1), (3, 0), (3, 64), (3, 3584), (4, 0), (4, 128), (4, -1), (5, 0), (5, -100)];
    for (step, at) in later {
        assert_eq!(run(step, at), test, "{step} {at}");
        // The party signs only where the change passes its own tests.
        let signs = step == 5 || (step == 3 && at > 0);
        assert_eq!(last.get() == 4, signs, "{step} {at}");
    }
    // The own com, and both ends of the own padded value.
    for at in [16_000, 16_063, 16_064, 23_999] {
        assert_eq!(run(3, at), refused, "{at}");
    }
}

/// The tests (G0), (G2), (G3) and (G4) at each pair and place.
#[test]
fn the_tests_reach_each_place() {
    let row = row(5, 5, 3).unwrap();
    let run = |step: usize, only: Option<usize>, at: usize| {
        let mut meter = Meter::new(5);
        meter.tamper(move |hop, mut bytes| {
            let here = only.is_none_or(|p| p == hop.party);
            if hop.phase == Phase::Keygen && hop.step == step && here && !hop.from_party {
                bytes[at] ^= 1;
            }
            Some(bytes)
        });
        keys::generate(&mut meter, &row, Seeds::Fixed("each"), 0).err()
    };
    let test = Some("Aborted(Test)".to_string());
    let holders = pingo::ramp::subsets(5, 3);
    let dealer = |m: usize| (0..5).filter(|p| (holders[m] >> p) & 1 == 1).nth(m % 3).unwrap();
    for to in [0, 2] {
        let mut end = 320;
        for (a, j) in (0..5).filter(|&j| j != to).enumerate() {
            let count = (0..holders.len()).filter(|&m| dealer(m) == j && (holders[m] >> to) & 1 == 1).count();
            end += 1568 + 32 * count + 32;
            assert_eq!(run(1, Some(to), end - 1), test, "tag {to} {j}");
            assert_eq!(run(2, Some(to), 320 + 32 * a), test, "same {to} {j}");
        }
    }
    let keys: Vec<_> = (0..5).map(|i| keygen::enrol(&[i; 64])).collect();
    for j in 0..5 {
        assert_eq!(run(2, None, 64 * j), test, "coin {j}");
        for l in (0..5).filter(|&l| l != j) {
            for part in [0..2592, 2592..4160] {
                let mut other = keys.clone();
                other[j][part.clone()].copy_from_slice(&keys[l][part]);
                let read = keygen::Relay::new(&keygen::describe(&row, &other).unwrap());
                assert_eq!(read.err(), Some(Abort::Refused), "keys {j} {l}");
            }
        }
    }
}

/// The same tests at the parties past T, on a row with N above T. A change in a list goes to all parties alike, so that
/// only the named test can stop the run.
#[test]
fn the_tests_reach_the_last_parties() {
    let row = row(5, 7, 3).unwrap();
    let run = |step: usize, only: Option<usize>, at: isize| {
        let mut meter = Meter::new(7);
        meter.tamper(move |hop, mut bytes| {
            let here = only.is_none_or(|p| p == hop.party);
            if hop.phase == Phase::Keygen && hop.step == step && here && !hop.from_party {
                let place = at.rem_euclid(bytes.len() as isize) as usize;
                bytes[place] ^= 1;
            }
            Some(bytes)
        });
        keys::generate(&mut meter, &row, Seeds::Fixed("last"), 0).err()
    };
    let (test, refused) = (Some("Aborted(Test)".to_string()), Some("Aborted(Refused)".to_string()));
    assert_eq!(run(9, None, 0), None);
    for j in [5, 6] {
        // A coin, the end of sd and a signature of j.
        for (step, at) in [(2, 64 * j), (4, 64 * j + 63), (5, 4627 * j + 100)] {
            assert_eq!(run(step, None, at), test, "{step} {j}");
        }
        // The own cm, the own com and the own padded value of j.
        for (step, at) in [(1, 64 * j), (3, 8000 * j), (3, 8000 * j + 7999)] {
            assert_eq!(run(step, Some(j as usize), at), refused, "{step} {j}");
        }
    }
    // The last tag and the last same come from party 6, and at party 6 from party 5.
    for (step, to) in [(1, 0), (1, 6), (2, 0), (2, 6)] {
        assert_eq!(run(step, Some(to), -1), test, "{step} {to}");
    }
    let keys: Vec<_> = (0..7).map(|i| keygen::enrol(&[i; 64])).collect();
    let read = |change: &dyn Fn(&mut [Vec<u8>])| {
        let mut keys = keys.clone();
        change(&mut keys);
        keygen::Relay::new(&keygen::describe(&row, &keys).unwrap()).err()
    };
    assert_eq!(read(&|_| {}), None);
    assert_eq!(read(&|k| k[6][..2592].copy_from_slice(&keys[5][..2592])), Some(Abort::Refused));
    assert_eq!(read(&|k| k[6][2592..].copy_from_slice(&keys[5][2592..])), Some(Abort::Refused));
    assert_eq!(read(&|k| k[6][2592..2594].fill(0xff)), Some(Abort::Refused));
}

#[test]
fn a_store_names_a_party_and_has_its_length() {
    let g = keys::pieces(&row(5, 7, 3).unwrap(), &[], &[2; 64]).unwrap().group;
    let new = |party, count: usize| key::Store::dealt(g.clone(), party, vec![0; 32 * count]).err();
    assert_eq!((new(6, 15), new(7, 15)), (None, Some(Abort::Refused)));
    assert_eq!((new(6, 14), new(6, 16)), (Some(Abort::Malformed), Some(Abort::Malformed)));
}

/// The coordinator shows all parties one false coin. They would agree on its toss, so only the test of cm stops it.
#[test]
fn a_coin_must_open_its_commitment() {
    let row = row(5, 5, 3).unwrap();
    let run = |flip: u8| {
        let mut meter = Meter::new(5);
        meter.tamper(move |hop, mut bytes| {
            if hop.phase == Phase::Keygen && hop.step == 2 && !hop.from_party {
                bytes[0] ^= flip;
            }
            Some(bytes)
        });
        keys::generate(&mut meter, &row, Seeds::Fixed("changed"), 0).err()
    };
    assert_eq!(run(0), None);
    for flip in [1, 2, 4] {
        assert_eq!(run(flip), Some("Aborted(Test)".to_string()));
    }
}

/// A party holds 924 seeds on this row, so an index that is cut short repeats a seed.
#[test]
fn all_dealt_seeds_differ() {
    let (row, mut meter) = (row(9, 13, 7).unwrap(), Meter::new(13));
    let made = (0..3).find_map(|run| keys::generate(&mut meter, &row, Seeds::Fixed("many"), run).ok());
    let stores = made.unwrap().1;
    let all: std::collections::HashSet<_> = stores.iter().flat_map(|s| s.bytes().chunks(32)).collect();
    assert_eq!((stores[0].bytes().len() / 32, all.len()), (924, 1716));
}

/// The coordinator changes each party's own sd in the list that this party gets.
#[test]
fn the_own_sd_is_tested() {
    let row = row(5, 5, 3).unwrap();
    let run = |flip: u8| {
        let mut meter = Meter::new(5);
        meter.tamper(move |hop, mut bytes| {
            if hop.phase == Phase::Keygen && hop.step == 4 && !hop.from_party {
                bytes[64 * hop.party] ^= flip;
            }
            Some(bytes)
        });
        keys::generate(&mut meter, &row, Seeds::Fixed("changed"), 0).err()
    };
    assert_eq!(run(0), None);
    assert_eq!(run(1), Some("Aborted(Test)".to_string()));
}

#[test]
fn a_record_names_its_description() {
    let (row, did) = (row(5, 5, 3).unwrap(), [1; 64]);
    let record = |t| key::record([&did, &[2; 64], &[3; 64], &[4; 64]], &[5; 32], &[0; 2816], &[[t; 256]; 6]);
    assert!(Group::dealt(&row, &did, &record(ring::Q - 1)).is_ok());
    assert_eq!(Group::dealt(&row, &[6; 64], &record(0)).err(), Some(Abort::Refused));
    assert_eq!(Group::dealt(&row, &did, &record(ring::Q)).err(), Some(Abort::Malformed));
}

/// Two runs on one description certify two keys, and a verifier takes the one whose kid it is given.
#[test]
fn a_verifier_takes_the_named_key_alone() {
    let row = row(5, 5, 3).unwrap();
    let mut made =
        (0..8).filter_map(|run| keys::make(&mut Meter::new(5), &row, Seeds::Fixed("two"), run).ok());
    let (one, two) = (made.next().unwrap(), made.next().unwrap());
    let verify = |kid, m: &keys::Made| keygen::verify(&one.description, kid, &m.record, &m.certificate).err();
    assert_eq!([verify(&one.group.kid, &one), verify(&two.group.kid, &two)], [None; 2]);
    assert_eq!([verify(&one.group.kid, &two), verify(&two.group.kid, &one)], [Some(Abort::Refused); 2]);
    for at in [0, 63] {
        let mut other = one.group.kid;
        other[at] ^= 1;
        let got = keygen::verify(&one.description, &other, &one.record, &one.certificate);
        assert_eq!(got.err(), Some(Abort::Refused));
    }
}

#[test]
fn descriptions_are_tested() {
    let row = row(5, 5, 3).unwrap();
    let own: Vec<[u8; 64]> = (0..5).map(|i| [i; 64]).collect();
    let keys: Vec<_> = own.iter().map(keygen::enrol).collect();
    let start = |keys: &[Vec<u8>], i: usize| {
        let d = keygen::describe(&row, keys).unwrap();
        keygen::KeyGen::start(&own[i], &keygen::digest(&d), i, &d, &[9; 64]).err()
    };
    assert_eq!(start(&keys, 1), None);
    let change = |f: &dyn Fn(&mut Vec<Vec<u8>>)| {
        let mut other = keys.clone();
        f(&mut other);
        start(&other, 1)
    };
    assert_eq!(change(&|k| k.swap(1, 2)), Some(Abort::Refused));
    assert_eq!(change(&|k| k[3][..2592].copy_from_slice(&keys[4][..2592])), Some(Abort::Refused));
    assert_eq!(change(&|k| k[3][2592..].copy_from_slice(&keys[4][2592..])), Some(Abort::Refused));
    assert_eq!(change(&|k| k[3][2592..2594].fill(0xff)), Some(Abort::Refused));
    assert_eq!(
        change(&|k| k[1][2592..].copy_from_slice(&keygen::enrol(&[7; 64])[2592..])),
        Some(Abort::Refused)
    );
    assert_eq!(change(&|k| drop(k.pop())), Some(Abort::Malformed));
    // The version, each number of the row and each number of its ramp.
    let good = keygen::describe(&row, &keys).unwrap();
    let read = |d: &[u8]| {
        (
            keygen::KeyGen::start(&own[1], &keygen::digest(d), 1, d, &[9; 64]).err(),
            keygen::Relay::new(d).err(),
        )
    };
    assert_eq!(read(&good), (None, None));
    for at in (0..21).map(|x| 8 * x) {
        let mut other = good.clone();
        other[at] ^= 1;
        assert_eq!(read(&other), (Some(Abort::Malformed), Some(Abort::Malformed)), "{at}");
    }
    // A reader that makes no encapsulation tests the keys too.
    let mut other = good.clone();
    other[161 + 3 * 4160 + 2592..][..2].fill(0xff);
    assert_eq!(read(&other).1, Some(Abort::Refused));
}

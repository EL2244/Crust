//! Load on changed secrets and public data, and the rates of the key checks.
use super::*;
use crate::lab::{deal, description};
use crate::switch::{Rare, failing, forcing, skipped, without};
use crate::{Form, KeyGen, Keying, Relay, Row, describe, identity_key};
use harness::seed::fixed;

/// The description, the recovery data and the seeds of a key.
fn key(form: Form, row: u8, n: u64, team: Parties) -> (Vec<u8>, Vec<u8>, Vec<Key>) {
    let seeds: Vec<Key> = (0..n).map(|i| fixed("load/seed", i)).collect();
    let keys: Vec<_> = seeds.iter().map(|s| identity_key(s).unwrap()).collect();
    let d = describe(form, &Row::find(row).unwrap(), 2, team, b"", &keys);
    let start =
        |s: &Key| KeyGen::start(s, &d, &fixed("load/run", 0)).map(|(run, m)| (Some(Box::new(run)), m));
    let (mut runs, mut sent): (Vec<_>, Vec<_>) = seeds.iter().map(|s| start(s).unwrap()).unzip();
    let mut relay = Relay::new(&d).unwrap();
    for _ in 0..4 {
        let step = |(run, m): (Option<Box<KeyGen>>, Vec<u8>)| match run.unwrap().reply(&m).unwrap() {
            Keying::Round(run, m) => (Some(run), m),
            Keying::Certified(m) => (None, m),
        };
        (runs, sent) = runs.into_iter().zip(relay.round(&sent).unwrap()).map(step).unzip();
    }
    let data = relay.finish(&sent).unwrap();
    (d, data, seeds)
}

#[test]
fn load_tests_identifiers_and_images() {
    for (form, row, n, team) in [(Form::Three, 2, 4, 0), (Form::Pairs, 13, 4, 3)] {
        let (d, data, seeds) = key(form, row, n, team);
        let with = |public: &dyn Fn(&mut Group), secret: &dyn Fn(&mut [u8])| {
            let mut c = check(&d, &data).unwrap();
            let mut x = open_box(&seeds[1], &c.g.gid, 2, &c.boxes[1]).unwrap();
            public(&mut c.g);
            secret(&mut x.0);
            load(c.g, 2, &x.0).err()
        };
        assert_eq!(with(&|_| (), &|_| ()), None);
        // An identifier that party 1 listed for party 2: of the seed of block 3, or of their pair key.
        assert_eq!(with(&|g| g.ids[0][64] ^= 1, &|_| ()), Some(Abort::Nobody));
        assert_eq!(without(Rule::Identifier, || with(&|g| g.ids[0][64] ^= 1, &|_| ())), None);
        let held = if form == Form::Three { 2 } else { 1 };
        assert_eq!(with(&|g| g.images[held][5][255] ^= 1, &|_| ()), Some(Abort::Nobody));
        assert_eq!(with(&|g| g.images[held ^ 1 ^ (held & 2)][0][0] ^= 1, &|_| ()), None);
        // Each part of the secret counts: changed, zeroed, or in the place of another.
        let len = crate::record::secret_len(&check(&d, &data).unwrap().g.terms, 2);
        for at in (0..len).step_by(32) {
            assert_eq!(with(&|_| (), &|x| x[at] ^= 1), Some(Abort::Nobody));
            assert_eq!(with(&|_| (), &|x| x[at..at + 32].fill(0)), Some(Abort::Nobody));
        }
        assert_eq!(with(&|_| (), &|x| x[32..96].rotate_left(32)), Some(Abort::Nobody));
        let last = |x: &mut [u8]| x[len - 1] ^= 1;
        assert_eq!(without(Rule::Identifier, || with(&|_| (), &last)), Some(Abort::Nobody));
    }
}

#[test]
fn a_signer_has_no_padding_beside_its_group() {
    let (d, data, seeds) = key(Form::Pairs, 13, 4, 3);
    let Signer { g, i, keys, held, seeds, pieces, _fill } = &Signer::recover(&seeds[0], &d, &data).unwrap();
    let lists = size_of_val(keys) + size_of_val(held) + size_of_val(seeds) + size_of_val(pieces);
    assert_eq!(size_of_val(g) + size_of_val(i) + lists + size_of_val(_fill), size_of::<Signer>());
    assert_eq!(*_fill, [0; _]);
}

#[test]
fn recover_refuses_a_failed_piece() {
    for (form, row, n, team, pieces) in [(Form::Three, 5, 4, 0, 3), (Form::Slots, 13, 4, 3, 1)] {
        let (d, data, seeds) = key(form, row, n, team);
        for at in 0..=pieces {
            let s = failing(at..at + 1, || Signer::recover(&seeds[1], &d, &data));
            assert_eq!(s.err(), (at < pieces).then_some(Abort::Nobody));
        }
    }
}

#[test]
fn check_and_recover_refuse_a_short_matrix() {
    let (d, data, seeds) = key(Form::Pairs, 13, 4, 3);
    assert_eq!(forcing(Rare::Matrix, || crate::group(&d, &data)).err(), Some(Abort::Nobody));
    assert_eq!(forcing(Rare::Matrix, || Signer::recover(&seeds[0], &d, &data)).err(), Some(Abort::Nobody));
    assert!(crate::group(&d, &data).is_ok());
}

#[test]
fn both_holders_derive_one_pair_key_and_one_share() {
    for (form, row, n, team) in [(Form::Three, 3, 5, 0), (Form::Slots, 14, 5, 0b10011)] {
        let (d, data, seeds) = key(form, row, n, team);
        let all: Vec<_> = seeds.iter().map(|s| Signer::recover(s, &d, &data).unwrap()).collect();
        let mut seen = std::collections::HashSet::new();
        for i in 1..6u16 {
            for l in i..6 {
                let (a, b) = (&all[usize::from(i) - 1], &all[usize::from(l) - 1]);
                assert!(a.key(l) == b.key(i) && seen.insert(*a.key(l)));
            }
        }
        if form == Form::Three {
            // In the set of 1, 2 and 4 the three shares add up to three times the key.
            let (x, y) = (all[0].triple(0b1011, 4), all[1].triple(0b1011, 4));
            assert!(x.one() == y.one() && x.two() == y.two());
            let parts = [x, all[0].triple(0b1011, 2), all[1].triple(0b1011, 1)];
            let piece = |u: usize| &all[usize::from(u == 0)].pieces[u - usize::from(u > 0)];
            for p in 0..256 {
                let key: i32 = (0..5).map(|u| piece(u).two()[3][p]).sum();
                assert_eq!(parts.iter().map(|x| x.two()[3][p]).sum::<i32>(), 3 * key);
            }
        }
    }
}

#[test]
fn few_keys_fail_the_check() {
    let rate = |row: u8| {
        let three = row < 13;
        let (form, n) = if three { (Form::Three, 3 + usize::from(row - 1) % 3) } else { (Form::Pairs, 4) };
        let d = description(form, row, 2, n, if three { 0 } else { 3 });
        let (_, mut signers) = deal(&d, "rates");
        let fails = (0..300).filter(|&k| {
            let draw =
                |c: Parties| piece(&d.terms, &fixed::<32>("rates", 100 * k + u64::from(c)), &[0; 64], c);
            let all: Vec<_> = d.terms.blocks.iter().map(|&c| draw(c).unwrap()).collect();
            for s in &mut signers {
                for (x, &c) in s.pieces.iter_mut().zip(&s.held) {
                    let from = &all[sets::index(&d.terms.blocks, c)];
                    x.parts().0.copy_from_slice(from.one());
                    x.parts().1.copy_from_slice(from.two());
                }
            }
            !signers.iter().all(short)
        });
        fails.count()
    };
    std::thread::scope(|scope| {
        let all: Vec<_> = (1..17).map(|row| scope.spawn(move || (row, rate(row)))).collect();
        for (row, fails) in all.into_iter().map(|x| x.join().unwrap()) {
            println!("row {row}: {fails} of 300 keys fail");
            assert!(if row == 14 || row == 16 { 30..=70 } else { 1..=15 }.contains(&fails));
        }
    });
}

#[test]
fn a_box_opens_only_under_its_mac() {
    let (seed, gid, secret) = ([1; 32], [2; 64], [3; 96]);
    let boxed = close_box(&seed, &gid, 2, &secret);
    assert!(open_box(&seed, &gid, 2, &boxed).unwrap().0[..] == secret);
    for at in [0, 95, 96, 159] {
        let mut changed = boxed.clone();
        changed[at] ^= 1;
        assert_eq!(open_box(&seed, &gid, 2, &changed).err(), Some(Abort::Nobody));
    }
    for (seed, gid, i) in [([9; 32], gid, 2), (seed, [9; 64], 2), (seed, gid, 3)] {
        assert_eq!(open_box(&seed, &gid, i, &boxed).err(), Some(Abort::Nobody));
    }
}

#[test]
fn a_box_and_its_mac_need_the_seed() {
    let (seed, gid, secret) = ([1; 32], [2; 64], [3; 96]);
    let mac: Digest = hk(b"mac").part(&seed).part(&gid).word(2).part(&secret).public();
    let mut hidden = hk(b"box").part(&seed).part(&mac).stream(96);
    xor(&mut hidden.0, &secret);
    assert!(close_box(&seed, &gid, 2, &secret) == join(&hidden.0, &mac));
}

/// Party 1 of four holds the seeds of the blocks of 2, 3 and 4, in this order.
#[test]
fn a_key_from_seeds_reads_each_seed_that_both_hold() {
    let (mut g, s) = deal(&description(Form::Three, 2, 2, 4, 0), "seeds");
    let key = |g: &Group, l, at: usize| {
        let mut seeds = [0; 128];
        seeds[32 * at + 31] = 1;
        *seeded_key(g, 1, l, &s[0].held, &seeds[..96]).0
    };
    for (l, at) in (1..5).flat_map(|l| (0..3).map(move |at| (l, at))) {
        assert_eq!(key(&g, l, at) == key(&g, l, 3), usize::from(l) == at + 2);
    }
    let all = [1, 2, 3, 4].map(|l| key(&g, l, 3));
    g.sid[63] ^= 1;
    assert!(crate::lab::distinct(&all) && key(&g, 2, 3) != all[1]);
}

/// The data with each box signed anew, for boxes of len bytes.
fn signed(d: &[u8], data: &[u8], seeds: &[Key], len: usize) -> Vec<u8> {
    let (at, each) = (4 + d.len(), len + crate::ext::SIGNATURE);
    let end = data.len() - seeds.len() * each;
    let view = data[at..at + 64].try_into().unwrap();
    let gid = crate::record::key_name(&crate::describe::description_id(d), view, &data[at + 64..end]);
    let sign = |(j, x): (usize, &[u8])| {
        let message = crate::record::certified(&gid, j as Party + 1, &x[..len]);
        join(&x[..len], &crate::describe::identity_sign(&seeds[j], b"certify", &message, &[0; 32]).unwrap())
    };
    join(&data[..end], &data[end..].chunks(each).enumerate().flat_map(sign).collect::<Vec<_>>())
}

/// The last byte before the mac lies in the seed of the piece, which has no identifier among two pairs.
#[test]
fn recover_draws_no_piece_from_a_box_with_a_false_mac() {
    let (d, mut data, seeds) = key(Form::Pairs, 13, 4, 3);
    let draws = |data: &[u8]| failing(9..10, || (Signer::recover(&seeds[3], &d, data).err(), 9 - skipped()));
    assert_eq!(draws(&signed(&d, &data, &seeds, 224)), (None, 1));
    let at = data.len() - crate::ext::SIGNATURE - 65;
    data[at] ^= 1;
    assert_eq!([draws(&data), draws(&signed(&d, &data, &seeds, 224))], [(Some(Abort::Nobody), 0); 2]);
}

#[test]
fn check_reads_the_signatures_first_and_refuses_a_signed_image_at_q() {
    let (d, data, seeds) = key(Form::Three, 1, 3, 0);
    let end = data.len() - 3 * (64 + 64 + crate::ext::SIGNATURE);
    for image in 1..4 {
        for (value, due) in [(mldsa::Q, Some(Abort::Malformed)), (mldsa::Q - 1, None)] {
            let (mut changed, at) = (data.clone(), end - crate::piece::IMAGE * image);
            let kept = u32::from(changed[at + 2] & 128) << 16;
            changed[at..at + 3].copy_from_slice(&(kept | value).to_le_bytes()[..3]);
            assert_eq!(check(&d, &changed).err(), Some(Abort::Nobody));
            assert_eq!(check(&d, &signed(&d, &changed, &seeds, 128)).err(), due);
        }
    }
    assert!(check(&d, &data).is_ok());
}

/// The weights 2 on the piece of m and 1 on the pieces outside the set make this share the longest of all.
#[test]
fn the_check_reads_each_share_of_each_set() {
    for (row, n, bnd) in [(1, 3, 781.0), (2, 4, 832.0), (3, 5, 877.0)] {
        let most = (288.0 * bnd * bnd * (129.6e6 - 1183.0 * 1183.0) / 49e8f64).sqrt() as i32 / (n as i32 + 3);
        for mut s in deal(&description(Form::Three, row, 2, n, 0), "sets").1 {
            for set in sets::sets(n as u16, 3).into_iter().filter(|&set| sets::has(set, s.i)) {
                for m in sets::members(set & !sets::only(s.i)) {
                    for (size, due) in [(most, true), (most + 1, false)] {
                        for (x, &c) in s.pieces.iter_mut().zip(&s.held) {
                            *x = Vector::zero(65);
                            x.parts().0[0][0] =
                                size * (i32::from(c & set == 0) + 2 * i32::from(c == sets::only(m)));
                        }
                        assert_eq!(short(&s), due, "{row} {set} {m}");
                    }
                }
            }
        }
    }
}

#[test]
fn load_refuses_a_key_that_fails_in_the_last_set_alone() {
    let d = description(Form::Three, 3, 2, 5, 0);
    let (terms, sid, rho) = (&d.terms, [0; 64], [0; 32]);
    let seed = |k: u64, c: Parties| fixed::<32>("last", 100 * k + u64::from(c));
    let a = crate::group::matrix(&rho).unwrap();
    let loaded = |k: u64| {
        let listed = |j| {
            sets::dealt(&terms.blocks, j).iter().flat_map(|&c| seed_id(terms, &seed(k, c), &sid, c)).collect()
        };
        let images =
            terms.blocks.iter().map(|&c| image(&a, &piece(terms, &seed(k, c), &sid, c).unwrap()).0.to_vec());
        let g =
            Group::new(terms, &d.did, &[1; 64], &rho, &sid, (1..6).map(listed).collect(), images.collect());
        load(g.unwrap(), 5, &terms.blocks[..4].iter().flat_map(|&c| seed(k, c)).collect::<Vec<_>>())
    };
    let mut s = loaded(0).unwrap();
    let found = (FROM..FROM + 20_000).find(|&k| {
        s.pieces = s.held.iter().map(|&c| piece(terms, &seed(k, c), &sid, c).unwrap()).collect();
        !short_in(&s, 0b11100) && sets::sets(5, 3)[..9].iter().all(|&set| short_in(&s, set))
    });
    assert_eq!(loaded(found.unwrap()).err(), Some(Abort::KeyCheck));
}
/// The first number of seeds that gives such a key.
const FROM: u64 = 5168;

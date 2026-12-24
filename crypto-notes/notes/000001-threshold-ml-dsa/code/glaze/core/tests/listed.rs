//! Keys with a list of rows: whole runs on centred rows, and each refusal beside a twin that passes.
#[allow(dead_code)]
mod common;
use common::{Fail, Listed, REDUCED};
use glaze::centred::{self, Refused};
use glaze::dealer::{self, Dealing};
use glaze::key::{self, KeyCheck, Rest};
use glaze::list::{self, List, Load};
use glaze::params;
use glaze::session::{self, Group, Key, Signer};
use harness::Meter;
use harness::seed::Seeds;
use std::sync::Arc;

const SEEDS: Seeds = Seeds::Fixed("glaze/listed");

fn deal(numbers: &[u8]) -> Listed {
    (0..8).find_map(|s| Listed::deal(numbers, s, 2).ok()).expect("a key").under_reduced()
}

/// Another file: the same basis, with its row 120 in the place of v0.
fn other_file() -> Vec<u8> {
    let (mut b, at) = (REDUCED.to_vec(), 225_088 + 768 * 120);
    b.copy_within(at..at + 768, 618_304);
    b
}

fn group(key: &Listed, number: u8, file: &[u8]) -> Group {
    let file = (number < 100).then_some((file, key.assumed(number, file)));
    key.group(number, file).expect("a group")
}

/// Blocks of two attempts that pass the window. Each signer takes its group by place, and coins that name its file.
fn short(groups: Vec<Arc<Group>>, keys: Vec<Key>, blocks: usize) -> Result<Vec<u8>, Fail> {
    let (g, set) = (groups[0].clone(), keys[0].set.clone());
    let mut signers: Vec<Signer> =
        keys.into_iter().zip(&groups).map(|(k, g)| Signer::new(g.clone(), k)).collect();
    let mut coins = common::deal_coins(&[3; 32], &g, 2 * blocks);
    common::into_window(&mut coins);
    for place in 0..set.len() {
        coins.name = groups[place].name();
        signers[place].take_coins(coins.coins([6; 32], &set, place));
    }
    let mut meter = Meter::new(set.len());
    let pre = common::pool_rounds(&mut meter, &mut signers, &set, [6; 32], blocks, SEEDS, 0)
        .map_err(|why| Fail::Party(0, format!("in the pool: {why:?}")))?;
    let sig = common::sign(&mut meter, &g, &mut signers, &set, &pre, &mut 0, b"m", SEEDS, 0)?;
    harness::stock::assert_verifies(&g.public().pk, &[], b"m", &sig);
    Ok(sig)
}

fn two(mut g: Group) -> Arc<Group> {
    *g.parts().per_block = 2;
    Arc::new(g)
}

fn says(r: Result<Vec<u8>, Fail>, word: &str) -> bool {
    matches!(r, Err(Fail::Party(_, why)) if why.contains(word))
}

#[test]
fn eight_of_eight_signs_on_its_centred_row_and_on_its_plain_row() {
    let key = deal(&[17, 112]);
    for number in [17, 112] {
        let g = Arc::new(group(&key, number, REDUCED));
        let mut signers: Vec<Signer> =
            key.keys(number).into_iter().map(|k| Signer::new(g.clone(), k)).collect();
        let (mut meter, set): (Meter, Vec<usize>) = (Meter::new(8), (0..8).collect());
        let pre = common::prepare(&mut meter, &g, &mut signers, &set, 12, SEEDS, 0).expect("a pool");
        let sig =
            common::sign(&mut meter, &g, &mut signers, &set, &pre, &mut 0, b"m", SEEDS, 0).expect("signed");
        harness::stock::assert_verifies(&g.public().pk, &[], b"m", &sig);
    }
}

#[test]
fn five_of_seven_and_seventeen_on_ml_dsa_87_sign() {
    for number in [1, 28] {
        let key = deal(&[number]);
        let (g, keys) = (two(group(&key, number, REDUCED)), key.keys(number));
        short(vec![g; keys.len()], keys, 3).expect("signed");
    }
}

#[test]
fn install_refuses_and_keeps_a_pass_for_its_own_bytes() {
    let key = deal(&[17, 112]);
    let install = |number, file: &[u8], kept| {
        centred::install(&key.public(), &key.list, number, file, kept).map(|i| (i.name(), i.passed()))
    };
    let kept = key.assumed(17, REDUCED);
    assert_eq!(install(17, &REDUCED[1..], kept), Err(Refused::Length));
    for number in [0, 18, 112] {
        assert_eq!(install(number, REDUCED, key.assumed(number, REDUCED)), Err(Refused::Row), "{number}");
    }
    let wide = glaze::fips::Public::of_key(params::Format::MlDsa87, [1; 32], &vec![[0; 256]; 15]);
    assert_eq!(centred::install(&wide, &key.list, 17, REDUCED, kept).map(drop), Err(Refused::Row));
    assert_eq!(install(17, &[REDUCED, &[0]].concat(), kept), Err(Refused::Length));
    // A pass of other bytes or of another row does not stand in for the test, which a file of zeros fails.
    let zeros = vec![0; centred::FILE_BYTES];
    assert_eq!(install(17, &zeros, kept), Err(Refused::Rate));
    assert_eq!(install(17, &zeros, key.assumed(18, &zeros)), Err(Refused::Rate));
    assert!(install(17, &zeros, key.assumed(17, &zeros)).is_ok());
    // The true file passes, and its pass gives the same name with no second run.
    let tested = centred::install(&key.public(), &key.list, 17, REDUCED, None).expect("the file passes");
    let (name, passed) = (tested.name(), tested.passed());
    assert_eq!(install(17, REDUCED, Some(passed)), Ok((name, passed)));
    assert!(install(17, REDUCED, kept).unwrap().0 != name, "the name reads the picks");
    // After the test the tables hold the key's t0 again.
    let proof = glaze_proof::Params::level192();
    let tested = dealer::group_listed(17, proof, key.public(), None, Some(tested)).expect("a group");
    let (kept, cells) = (group(&key, 17, REDUCED), vec![[7; 256]; 6]);
    let pick =
        |g: &Group, mu| glaze::steer::steer(g.steering(), &[mu; 64], &cells, 8).expect("a pick").c_tilde;
    assert!((0..32).all(|mu| pick(&tested, mu) == pick(&kept, mu)));
}

#[test]
fn a_group_takes_the_tables_of_its_own_key_and_row() {
    let (key, other) = (deal(&[17, 112]), Listed::deal(&[17], 9, 1).expect("a key").under_reduced());
    let proof = glaze_proof::Params::level192();
    let tables =
        |k: &Listed| centred::install(&k.public(), &k.list, 17, REDUCED, k.assumed(17, REDUCED)).ok();
    let made = |number, tables| dealer::group_listed(number, proof, key.public(), None, tables).map(drop);
    assert_eq!(made(17, tables(&key)), Ok(()));
    assert_eq!(made(112, None), Ok(()));
    for (number, tables) in [(17, None), (17, tables(&other)), (112, tables(&key)), (0, None)] {
        assert_eq!(made(number, tables), Err(Dealing::Unsupported), "{number}");
    }
    // tr does not cover t0.
    let mut moved = key.public();
    moved.t0[5][255] ^= 1;
    let taken = dealer::group_listed(17, proof, moved, None, tables(&key));
    assert_eq!(taken.map(drop), Err(Dealing::Unsupported));
    let weak = glaze_proof::Params { queries: proof.queries - 1, ..proof };
    assert_eq!(
        dealer::group_listed(112, weak, key.public(), None, None).map(drop),
        Err(Dealing::Unsupported)
    );
    // The calls for keys with no list take no listed row.
    for number in [17, 112] {
        let row = list::row(number).unwrap();
        assert_eq!(dealer::any::deal_for(row, proof, &[1; 32]).map(drop), Err(Dealing::Unsupported));
        let (d, k) = (params::derive(&row), key.keys(number).remove(0));
        let half = std::array::from_fn(|t| k.tested.kappa[t]);
        let rest = Rest { x: k.tested.rest.x.clone(), scale: 1 };
        let taken =
            key::from_dealer(&row, &d, rest, &half, k.tested.variances, k.tested.bound, list::VERSION);
        assert_eq!(taken.map(drop), Err(KeyCheck::Length));
    }
    let bare = params::Row { number: 0, ..list::row(17).unwrap() };
    assert_eq!(dealer::any::deal_for(bare, proof, &[1; 32]).map(drop), Err(Dealing::Unsupported));
}

#[test]
fn an_entry_loads_whole_or_not_at_all() {
    let key = deal(&[1, 101]);
    let g = session::key_name(&key.public());
    let entry = || key.entries(1).expect("entries").remove(1);
    assert!(list::load(&g, &key.list, entry()).is_ok());
    let faults: [fn(&mut list::Entry); 12] = [
        |e| e.kappa[5] ^= i32::MIN,
        |e| e.id = 0,
        |e| e.row = 101,
        |e| e.share[10][255] ^= 1,
        |e| e.rest[10][255] ^= 1,
        |e| e.kappa[127] ^= 1,
        |e| e.pairs[0][0] ^= 1,
        |e| e.pairs[4][31] ^= 1,
        |e| e.pairs[e.id][16] ^= 1,
        |e| e.digest[63] ^= 1,
        |e| e.digest[0] ^= 1,
        |e| e.digest[1..3].iter_mut().for_each(|x| *x ^= 1),
    ];
    for (i, fault) in faults.iter().enumerate() {
        let mut e = entry();
        fault(&mut e);
        assert_eq!(list::load(&g, &key.list, e).map(drop), Err(Load::Damaged), "{i}");
    }
    assert_eq!(list::load(&[0; 64], &key.list, entry()).map(drop), Err(Load::Damaged));
    let open = List::new(&list::row(1).unwrap(), &[1, 101], &[]).unwrap();
    let mut moved = entry();
    (moved.set[4], moved.pairs[5]) = (5, moved.pairs[4]);
    assert_eq!(list::load(&g, &open, moved).map(drop), Err(Load::Damaged), "the digest names the set");
    let unlisted: [fn(&mut list::Entry); 9] = [
        |e| e.row = 2,
        |e| e.row = 0,
        |e| e.set[4] = 5,
        |e| e.set.swap(0, 1),
        |e| e.id = 5,
        |e| e.pairs.truncate(6),
        |e| e.share.truncate(10),
        |e| e.rest.truncate(10),
        |e| e.scale = 3,
    ];
    for (i, fault) in unlisted.iter().enumerate() {
        let mut e = entry();
        fault(&mut e);
        assert_eq!(list::load(&g, &key.list, e).map(drop), Err(Load::Unlisted), "{i}");
    }
}

/// The digest of section 3, formed again.
fn seal(g: &[u8; 64], e: &mut list::Entry) {
    let wide = |x: &[[i64; 256]]| -> Vec<u8> { x.iter().flatten().flat_map(|v| v.to_le_bytes()).collect() };
    let kappa: Vec<u8> = e.kappa.iter().flat_map(|v| v.to_le_bytes()).collect();
    let pairs: Vec<u8> = e.set.iter().flat_map(|&j| e.pairs[j]).collect();
    let (set, scale) = (list::mask(&e.set).to_le_bytes(), (e.scale as u32).to_le_bytes());
    let (share, rest) = (wide(&e.share), wide(&e.rest));
    let parts: [&[u8]; 10] =
        [g, &[e.version], &[e.id as u8], &[e.row], &set, &scale, &share, &rest, &kappa, &pairs];
    glaze::draw::Draw::new("glaze/entry", &parts).fill(&mut e.digest[..]);
}

#[test]
fn load_refuses_false_values_under_a_true_digest() {
    let key = deal(&[1, 101]);
    let g = session::key_name(&key.public());
    let entry = |change: fn(&mut list::Entry)| {
        let mut e = key.entries(1).expect("entries").remove(2);
        let made = *e.digest;
        seal(&g, &mut e);
        assert!(*e.digest == made, "the digest is the specification's");
        change(&mut e);
        seal(&g, &mut e);
        e
    };
    let changes: [fn(&mut list::Entry); 8] = [
        |e| e.kappa[0] += 1,
        |e| e.kappa[127] += 1,
        |e| e.rest.iter_mut().flatten().for_each(|x| *x *= 2),
        |e| e.rest[10][255] = i64::MIN,
        |e| *e.kappa = std::array::from_fn(|t| [5, 3].get(t).copied().unwrap_or(0)),
        |e| e.share[0][0] = 1 << 40,
        |e| e.share[10][255] = -(1 << 40),
        |e| e.share[5][7] = i64::MIN,
    ];
    for (i, change) in changes.into_iter().enumerate() {
        assert_eq!(list::load(&g, &key.list, entry(change)).map(drop), Err(Load::Faulty), "{i}");
    }
    // Another version is refused before digest, share and check, so a build with another check writes no stop.
    for (i, change) in changes.into_iter().chain([(|_| {}) as fn(&mut list::Entry)]).enumerate() {
        for (version, sealed) in [(0, true), (2, true), (0, false)] {
            let mut e = entry(change);
            e.version = version;
            if sealed {
                seal(&g, &mut e);
            }
            assert_eq!(list::load(&g, &key.list, e).map(drop), Err(Load::Unlisted), "{i} {version}");
        }
    }
    // The twins: at N > T no test reads the values of a share below the bound.
    assert!(list::load(&g, &key.list, entry(|e| e.share[0][0] = (1 << 40) - 1)).is_ok());
    assert!(list::load(&g, &key.list, entry(|e| e.share[10][255] = 1 - (1 << 40))).is_ok());
    // With no listed sets, a set still has the row's size and lies below N, and the scale has its cap.
    let open = List::new(&list::row(1).unwrap(), &[1, 101], &[]).unwrap();
    assert!(list::load(&g, &open, entry(|e| e.set[4] = 6)).is_ok());
    let outside: [fn(&mut list::Entry); 3] = [|e| e.set.truncate(4), |e| e.set.push(5), |e| e.scale = 2521];
    for (i, change) in outside.into_iter().enumerate() {
        assert_eq!(list::load(&g, &open, entry(change)).map(drop), Err(Load::Unlisted), "{i}");
    }
    let mut beyond = entry(|_| {});
    beyond.set[4] = 7;
    assert_eq!(list::load(&g, &open, beyond).map(drop), Err(Load::Unlisted));
}

#[test]
fn load_refuses_a_share_other_than_the_rest_where_all_parties_sign() {
    let key = deal(&[17]);
    let g = session::key_name(&key.public());
    let loaded = |places: &[(usize, usize)]| {
        let mut e = key.entries(17).expect("entries").remove(2);
        places.iter().for_each(|&(j, i)| e.share[j][i] ^= 1);
        seal(&g, &mut e);
        list::load(&g, &key.list, e).map(drop)
    };
    assert_eq!(loaded(&[]), Ok(()));
    for places in [&[(0, 0)][..], &[(10, 255)], &[(5, 7), (5, 8)], &[(2, 3), (4, 3)]] {
        assert_eq!(loaded(places), Err(Load::Faulty), "{places:?}");
    }
}

#[test]
fn the_dealer_checks_listed_sets_at_listed_rows() {
    let key = deal(&[1, 101]);
    let members = |ids: [usize; 5], times: i64| -> Vec<dealer::Member> {
        let member = |(e, id): (&list::Entry, usize)| dealer::Member {
            id,
            share: e.share.clone(),
            rest: e.rest.iter().map(|p| p.map(|x| times * x)).collect(),
            scale: e.scale,
            pairs: e.pairs.clone(),
        };
        key.entries(1).expect("entries").iter().zip(ids).map(member).collect()
    };
    let made = |number, ids, times| {
        dealer::entries(&key.list, number, &key.public(), None, &members(ids, times)).map(drop)
    };
    assert_eq!(made(1, [0, 1, 2, 3, 4], 1), Ok(()));
    assert!(matches!(made(1, [0, 1, 2, 3, 4], 2), Err(Dealing::Check(_))));
    for (number, ids) in [(2, [0, 1, 2, 3, 4]), (1, [0, 1, 2, 3, 5]), (1, [1, 0, 2, 3, 4])] {
        assert_eq!(made(number, ids, 1), Err(Dealing::Unsupported));
    }
    // A key of the other format, a party beyond N and a member that lacks a pair key are refused too.
    let open = List::new(&list::row(1).unwrap(), &[1, 101], &[]).unwrap();
    let wide = glaze::fips::Public::of_key(params::Format::MlDsa87, [1; 32], &vec![[0; 256]; 15]);
    let mut short = members([0, 1, 2, 3, 4], 1);
    short[4].pairs.truncate(6);
    let mut moved = members([0, 1, 2, 3, 6], 1);
    moved.iter_mut().for_each(|m| m.pairs.swap(4, 6));
    assert!(dealer::entries(&open, 1, &key.public(), None, &moved).is_ok());
    for (public, m) in [
        (wide, members([0, 1, 2, 3, 4], 1)),
        (key.public(), members([0, 1, 2, 3, 7], 1)),
        (key.public(), short),
    ] {
        assert_eq!(dealer::entries(&open, 1, &public, None, &m).map(drop), Err(Dealing::Unsupported));
    }
    // Shares that do not add up to the key, or lie on another scale, and weak pair keys get no entry.
    let changes: [fn(&mut dealer::Member); 5] = [
        |m| m.share[10][255] += 1,
        |m| m.scale = 12,
        |m| m.pairs[3] = [0; 32],
        |m| m.pairs[3] = m.pairs[0],
        |m| m.pairs[4] = [0; 32],
    ];
    for change in changes {
        let mut changed = members([0, 1, 2, 3, 4], 1);
        change(&mut changed[4]);
        let made = dealer::entries(&key.list, 1, &key.public(), None, &changed);
        assert_eq!(made.map(drop), Err(Dealing::Unsupported));
    }
    // At N = T a share is its rest.
    let whole = deal(&[17]);
    let member = |e: &list::Entry| dealer::Member {
        id: e.id,
        share: e.share.clone(),
        rest: e.rest.clone(),
        scale: 1,
        pairs: e.pairs.clone(),
    };
    let mut members: Vec<_> = whole.entries(17).expect("entries").iter().map(member).collect();
    assert!(dealer::entries(&whole.list, 17, &whole.public(), None, &members).is_ok());
    members[7].rest[10][255] ^= 1;
    let made = dealer::entries(&whole.list, 17, &whole.public(), None, &members);
    assert_eq!(made.map(drop), Err(Dealing::Unsupported));
    members[7].rest.truncate(10);
    let made = dealer::entries(&whole.list, 17, &whole.public(), None, &members);
    assert_eq!(made.map(drop), Err(Dealing::Unsupported));
    // The seed of the deal reads the list.
    let (one, both) =
        (Listed::deal(&[17], 1, 1).expect("a key"), Listed::deal(&[17, 112], 1, 1).expect("a key"));
    assert!(one.public().pk != both.public().pk);
}

/// At 13 of 19 the shares add up to D (s + u_0). One member holds the whole sum here, and the rests are small.
#[test]
fn the_shares_of_a_recentred_key_add_up_with_its_u0() {
    let row = list::row(25).unwrap();
    let (list, scale) = (List::new(&row, &[25], &[]).unwrap(), list::scale(&row));
    let (s, u) = (vec![[1; 256]; 15], vec![[7; 256]; 15]);
    let public = glaze::fips::Public::of_key(row.format, [1; 32], &s);
    let members = |polys: usize| -> Vec<dealer::Member> {
        let member = |id: usize| dealer::Member {
            id,
            share: vec![[if id == 0 { 8 * scale } else { 0 }; 256]; if id == 12 { polys } else { 15 }],
            rest: vec![[1; 256]; 15],
            scale,
            pairs: (0..19)
                .map(|j| std::array::from_fn(|b| 1 + [id.min(j), id.max(j)][b & 1] as u8))
                .collect(),
        };
        (0..13).map(member).collect()
    };
    let made =
        |u: Option<&[[i64; 256]]>, polys| dealer::entries(&list, 25, &public, u, &members(polys)).map(drop);
    assert_eq!((scale, made(Some(&u), 15)), (420, Ok(())));
    let mut other = u.clone();
    other[14][255] += 1;
    for (u, polys) in [(Some(&other[..]), 15), (Some(&u[..14]), 15), (None, 15), (Some(&u[..]), 14)] {
        assert_eq!(made(u, polys), Err(Dealing::Unsupported));
    }
    // A key with no u_0 behind it is refused at this row, though its shares add up, and so is a weaker argument.
    let whole = glaze::fips::Public::of_key(row.format, [1; 32], &vec![[8; 256]; 15]);
    assert_eq!(dealer::entries(&list, 25, &whole, None, &members(15)).map(drop), Err(Dealing::Unsupported));
    let mut weak = glaze_proof::Params::level192();
    weak.queries -= 1;
    let eight = List::new(&list::row(17).unwrap(), &[17], &[]).unwrap();
    assert_eq!(dealer::deal_listed(&eight, weak, &[1; 32]).map(drop), Err(Dealing::Unsupported));
}

#[test]
fn a_pool_refuses_other_rows_files_and_lists() {
    let key = deal(&[17, 112]);
    let (centred, plain) = (two(group(&key, 17, REDUCED)), two(group(&key, 112, REDUCED)));
    let starts = |g: &Arc<Group>, mut k: Vec<Key>, change: &dyn Fn(&mut Key), name| {
        change(&mut k[0]);
        let mut coins = common::deal_coins(&[3; 32], g, 2);
        coins.name = name;
        let mut signer = Signer::new(g.clone(), k.remove(0));
        signer.take_coins(coins.coins([6; 32], &[0, 1, 2, 3, 4, 5, 6, 7], 0));
        let numbers = [8].into_iter().chain(0..8).chain([1]).flat_map(u16::to_le_bytes);
        let request: Vec<u8> = [6; 32].into_iter().chain(numbers).collect();
        signer.pool_start(&request, &[1; 32]).is_ok()
    };
    assert!(starts(&centred, key.keys(17), &|_| {}, centred.name()));
    assert!(starts(&plain, key.keys(112), &|_| {}, None));
    // (B5) The coins name the installed file, or none on a plain row.
    let other = group(&key, 17, &other_file()).name();
    assert!(
        !starts(&centred, key.keys(17), &|_| {}, other) && !starts(&centred, key.keys(17), &|_| {}, None)
    );
    assert!(!starts(&plain, key.keys(112), &|_| {}, centred.name()));
    // (B6) The tested values are those of this row, and the list holds it.
    assert!(
        !starts(&centred, key.keys(112), &|_| {}, centred.name())
            && !starts(&plain, key.keys(17), &|_| {}, None)
    );
    let only = List::new(centred.row(), &[17], &[]).map(Box::new);
    assert!(starts(&centred, key.keys(17), &|k| k.list = only.clone(), centred.name()));
    assert!(!starts(&plain, key.keys(112), &|k| k.list = only.clone(), None));
    assert!(!starts(&centred, key.keys(17), &|k| k.list = None, centred.name()));
    assert!(!starts(&centred, key.keys(17), &|k| k.tested.row = 112, centred.name()));
    assert!(!starts(&centred, key.keys(17), &|k| k.tested.wide = k.tested.variances[1], centred.name()));
    let elsewhere = |k: &mut Key| k.list = List::new(&list::row(1).unwrap(), &[1], &[]).map(Box::new);
    assert!(!starts(&centred, key.keys(17), &elsewhere, centred.name()));
    let mut bare = group(&key, 17, REDUCED);
    let parts = bare.parts();
    (*parts.name, *parts.per_block) = (None, 2);
    assert!(!starts(&Arc::new(bare), key.keys(17), &|_| {}, None), "a centred row has its file");
}

#[test]
fn two_files_end_the_pool_and_two_picks_end_the_block() {
    let key = deal(&[17]);
    let (one, other) = (two(group(&key, 17, REDUCED)), two(group(&key, 17, &other_file())));
    short(vec![other.clone(); 8], key.keys(17), 3).expect("the other file serves too");
    let mut mixed = vec![one.clone(); 8];
    mixed[7] = other;
    let ended = short(mixed.clone(), key.keys(17), 1);
    assert!(says(ended, "in the pool"), "two names give two tosses");
    // A build that picks otherwise under one name shows another view, which names nobody.
    let mut split = group(&key, 17, &other_file());
    *split.parts().name = one.name();
    mixed[7] = two(split);
    let ended = short(mixed, key.keys(17), 1);
    assert!(matches!(ended, Err(Fail::Party(_, why)) if why.contains("Nobody") && !why.contains("pool")));
}

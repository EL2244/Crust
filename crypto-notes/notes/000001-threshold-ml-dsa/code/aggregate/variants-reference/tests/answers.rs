//! The keys of all systems, the loader, Register and the known answers of the specifications.
mod common;
use aggregate_variants_reference::any::{self, records};
use aggregate_variants_reference::header::Version;
use aggregate_variants_reference::inner_hash::cleared;
use aggregate_variants_reference::message::is_pair_list;
use aggregate_variants_reference::outer::nonce_bits;
use aggregate_variants_reference::register::*;
use aggregate_variants_reference::system::{pinned, systems};
use aggregate_variants_reference::tables::{load, parse};
use aggregate_vectors::{Json, cases, file, listed_from, signer};
use common::*;
use harness::hex;
use harness::stock::{Set, Signer};
use shared::{bytes_of, mldsa::h, words_of};

fn begins(words: &[u64]) -> String {
    hex(&bytes_of(&words[..1]))
}

/// keys.txt repeats the printed keys.
#[test]
fn the_printed_keys() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../specs/aggregate-pinned-values.md");
    let text = std::fs::read_to_string(path).unwrap();
    let printed: Vec<Vec<&str>> = text.lines().map(|l| l.split_whitespace().collect()).collect();
    let ours = include_str!("../src/keys.txt").lines();
    assert_eq!(ours.filter(|l| printed.contains(&l.split(' ').collect())).count(), 47);
}

/// Each of the 25 term lists gives the keys of its systems, on the parameters that this crate holds.
#[test]
fn each_key_follows_from_its_list() {
    let (all, each) = (systems(), one_for_each_list());
    let keys = spread(4, each.len(), |i| load(&term_list(&each[i])).unwrap().keys().to_vec());
    assert_eq!((each.len(), keys.concat()), (25, all.iter().map(|s| s.key()).collect()));
    assert!(all.iter().filter(|s| s.gm.is_some()).all(|s| (4000..5000).contains(&nonce_bits(s))));
}

/// The loader takes no changed file: it refuses its shape, or it finds no key.
#[test]
fn changed_lists() {
    let list = term_list(&systems()[26]);
    assert!(load(&list).is_some() && parse(&list[..list.len() - 1]).is_none());
    assert!(parse(&[&list[..], &[0]].concat()).is_none());
    let changed = |i: usize| {
        let (mut other, at) = (list.clone(), if i < 16 { i } else { (i - 16) * (list.len() / 24) });
        other[at] ^= if i.is_multiple_of(2) { 1 } else { 0x40 };
        // The bits and rb of table 0 and of the unused table 1 enter no key.
        load(&other).is_none() || (7..13).contains(&at)
    };
    assert!(spread(8, 40, changed).into_iter().all(|refused| refused));
    // MU with a needless byte.
    assert!(parse(&[&list[..4], &[list[4] | 0x80, 0], &list[5..]].concat()).is_none());
}

/// Each test of the loader, on a small file beside a twin that passes it.
#[test]
fn the_tests_of_the_loader() {
    // MU, MR, lty; two tables; no value; one template with one entry; one term.
    const TWIN: [u64; 24] =
        [18, 17, 1, 8, 7, 5, 18, 17, 5, 0, 1, 5, 1, 3 << 12 | 31 << 6 | 63, 0, 1, 0, 0, 1, 2, 0, 3, 2, 0];
    let passes = |changes: &[(usize, u64)]| {
        let (mut numbers, mut file) = (TWIN, b"TRW1".to_vec());
        changes.iter().for_each(|&(at, value)| numbers[at] = value);
        for mut x in numbers {
            while x >= 128 {
                file.push(x as u8 | 128);
                x >>= 7
            }
            file.push(x as u8)
        }
        parse(&file).is_some()
    };
    assert!(passes(&[]) && passes(&[(11, 6), (13, 63 << 6), (18, 0), (19, 1)]));
    let refused =
        [(0, 23), (1, 22), (6, 19), (7, 18), (11, 4), (11, 7), (13, 4 << 12), (13, 32 << 6), (14, 1)];
    let more = [(16, 2), (17, 1), (18, 2), (19, 3), (20, 1), (21, 4), (23, 1), (19, u64::MAX)];
    assert!(refused.into_iter().chain(more).all(|change| !passes(&[change])));
    let long = |len| passes(&[(19, 0), (21, 0), (22, len)]);
    assert!(long(1 << 24) && !long((1 << 24) + 1));
}

/// The hashed salt of scheme 12, under the byte of the main form.
#[test]
fn a_hashed_salt() {
    let tr = |x: u64| h(&[&(0..1944).map(|i| i as u8).chain(x.to_le_bytes()).collect::<Vec<u8>>()]);
    assert_eq!(begins(&hashed_salt(0x7d, &(0..4033).map(tr).collect::<Vec<_>>())), "b56faef8768847b3");
}

#[test]
fn three_keys() {
    let keys: Vec<Vec<u8>> = (0..3).map(|i| Signer::from_seed(Set::MlDsa65, &[i; 32]).public_key()).collect();
    let stream = key_stream(&h(&[&keys[0]]));
    let kept = draws(&stream);
    assert_eq!(hex(&stream[..8]), "1e79962df5e82c4a");
    assert_eq!((kept.len(), kept[0], kept[8191]), (8439, 45_033_496_934_686, 63_716_363_293_281));
    let (header, id) = register(Version::Ring, &slices(&keys), &[1; 3], Some(counting())).unwrap();
    assert_eq!([hex(&header[8..16]), hex(&id[..8])], ["dc69468ba86bf442", "717c4b410e61cb3e"]);
    for (version, begins_with) in [(0x6b, "81abc47bdf2bc8b6"), (0x6f, "4dd1b89118cb641d")] {
        let other = words_of(&[&[version], &header[1..]].concat());
        assert_eq!(begins(&aggregate_variants_reference::header::identifier(&other)), begins_with)
    }
    let list = records(&[(&keys[0], &[0, 0])]);
    let (salt, u) = (any::salt(&list), point(1, 2)[0]);
    assert_eq!((list[0].key[4], any::pv(u, 6, &list).words()[0]), (0x363af06772565371, 0xfe3842ece6c287bc));
    let [kd, md] = [any::kd(&cleared(&salt), &list[0]), any::md(&cleared(&salt), &list)];
    let all = [begins(&salt), begins(&kd), begins(&md), begins(&any::identifier(&[salt]))];
    assert_eq!(all, ["94aa7550f871a46f", "2fd509b7164e904e", "f81c273cc970abd2", "07dcd57782f5dc03"]);
}

/// Register gives the stored header of this form and name.
fn header(form: &str, c: &Json) {
    let (n, seed, name) = (c.get("n").index(), cases(form).get("key_seed").index(), c.get("name").text());
    let keys = spread(64, n, |i| signer(seed as u64, i).public_key());
    let weights: Vec<u64> =
        c.get("weights").list().iter().cycle().take(n).map(|w| w.index() as u64).collect();
    let made = register(version(form), &slices(&keys), &weights, Some(seven(&c.get("salt_bytes").bytes())));
    assert_eq!(made, Ok((file(form, "header", name), file(form, "id", name))), "{form} {name}");
}

/// A header with weights, and the least constant of unregistered keys, which follows from its pair table.
#[test]
fn one_header_and_one_constant() {
    header("tree", &cases("tree").get("headers").list()[1]);
    assert_eq!((constant_salt()[0], constant_top(6)), (0x61cfff9516c302be, pinned("nu = 6:")));
}

#[test]
#[ignore = "thirteen tables of 2^22 rows"]
fn all_headers_and_constants() {
    let each = |form: &&str| cases(form).get("headers").list().iter().map(|c| header(form, c)).count();
    assert_eq!(FORMS[..3].iter().map(each).sum::<usize>(), 8);
    assert!([8, 10].iter().all(|&nu| constant_top(nu) == pinned(&format!("nu = {nu}:"))));
}

#[test]
fn lists_that_register_refuses() {
    let all = cases("ring");
    let seeded = spread(64, 16_321, |i| signer(all.get("key_seed").index() as u64, i).public_key());
    for c in all.get("registrations").list() {
        let keys = listed_from(&seeded, c);
        let weights = vec![c.get("weight").text().parse().unwrap(); keys.len()];
        let refusal = check_list(Version::Ring, &slices(&keys), &weights, true).unwrap_err();
        assert_eq!(format!("{refusal:?}"), c.get("verdict").text())
    }
    let refusal =
        |version, n: usize, hashed| check_list(version, &slices(&seeded[..n]), &vec![1; n], hashed).err();
    let level3 =
        [(0, true), (1025, true), (1025, false), (9, false)].map(|(n, h)| refusal(Version::Level3, n, h));
    assert_eq!(format!("{level3:?}"), "[Some(Empty), Some(SaltKind), Some(TooMany), None]");
    for c in all.get("index_lists").list() {
        let list: Vec<(usize, &[u8])> =
            c.get("signers").list().iter().map(|i| (i.index(), &[0, 0][..])).collect();
        let taken = is_pair_list(&list) && list.iter().all(|p| p.0 < Version::Ring.most());
        assert_eq!(taken, c.get("verdict").text() == "accept")
    }
}

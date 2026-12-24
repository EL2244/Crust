//! Register and Rebuild: the known answers of section 12, the refusals, and the lists of the vectors.
mod common;
use aggregate_reference::Refusal;
use aggregate_reference::inner_hash::SaltWords;
use aggregate_reference::register::{
    Registration, Salt, ShardTable, address, com_of_rows, matrix_draws, matrix_stream, rebuild,
    register_with, row_digests, salt_words,
};
use aggregate_vectors::{Json, cases, listed_keys};
use common::{FORM, file};
use harness::unhex;

/// The ML-DSA-65 public key of a 32-byte seed.
fn key(seed: [u8; 32]) -> [u8; 1952] {
    let mut pk = [0u8; 1952];
    let mut sk = vec![0u8; mldsa::Set::MlDsa65.sk_len()];
    assert!(mldsa::keygen(mldsa::Set::MlDsa65, &seed, &mut pk, &mut sk));
    pk
}

/// K(x): the 1,944 bytes b mod 256, then the eight bytes of x.
fn counted(x: [u8; 8]) -> [u8; 1952] {
    let mut pk = [0u8; 1952];
    for b in 0..1944 {
        pk[b] = b as u8;
    }
    pk[1944..].copy_from_slice(&x);
    pk
}

/// The 56 bytes 0 to 55.
fn bytes_0_to_55() -> [u8; 56] {
    let mut s = [0u8; 56];
    for i in 0..56 {
        s[i] = i as u8;
    }
    s
}

/// The first eight bytes, as the answers print them.
fn head(b: &[u8]) -> String {
    b[..8].iter().map(|x| format!("{x:02x}")).collect()
}

/// The first eight bytes of a word list, little-endian.
fn head_words(w: &[u64]) -> String {
    head(&w[0].to_le_bytes())
}

/// com_sh with the rows of the cosets split across threads; it must equal commit_shard.
fn commit_threaded(table: &ShardTable, salt: &SaltWords) -> Vec<u64> {
    let threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4).clamp(1, 16);
    let mut rows = vec![[0u64; 7]; 1 << 22];
    std::thread::scope(|s| {
        let mut parts = Vec::new();
        for t in 0..threads {
            let ks = 512 * t / threads..512 * (t + 1) / threads;
            parts.push(s.spawn(move || row_digests(table, salt, ks)));
        }
        for p in parts {
            for (index, d) in p.join().expect("a thread of rows") {
                rows[index] = d;
            }
        }
    });
    com_of_rows(table.nu, table.keys.len(), salt, rows)
}

/// A commitment that is not computed: for lists that are meant to pass the checks of steps 1 to 5 alone.
fn no_commit(_: &ShardTable, _: &SaltWords) -> Vec<u64> {
    Vec::new()
}

/// Registers a list of (key, weight), by reference.
fn run(
    keys: &[[u8; 1952]],
    weights: &[u64],
    salt: Salt,
    commit: &aggregate_reference::register::Commit,
) -> Result<Registration, Refusal> {
    let list: Vec<(&[u8; 1952], u64)> = keys.iter().zip(weights.iter()).map(|(k, &w)| (k, w)).collect();
    register_with(&list, salt, commit)
}

#[test]
fn matrix_answers() {
    let pk = key([0; 32]);
    let a = address(&mldsa::hash::tr(&pk));
    assert_eq!(head(&a), "119c7cbe3b3b489f");
    assert_eq!(head(&matrix_stream(&a)), "c9140367d3e2370a");
    let kept = matrix_draws(&a);
    assert_eq!(kept.len(), 9_480);
    assert_eq!(kept[0], 38_291_361_699_017);
    assert_eq!(kept[9_215], 28_141_307_598_136);
    let other = matrix_draws(&address(&mldsa::hash::tr(&key([1; 32]))));
    assert_ne!(other[0], kept[0], "control: another key draws another matrix");
}

#[test]
fn refusals_with_twins() {
    let keys: Vec<[u8; 1952]> = (0..7).map(|i| counted((i as u64).to_le_bytes())).collect();
    let ones = vec![1u64; 7];
    let salt = Salt::Drawn(bytes_0_to_55());
    assert_eq!(run(&[], &[], salt, &no_commit).err(), Some(Refusal::Empty));
    assert!(run(&keys[..1], &ones[..1], salt, &no_commit).is_ok(), "twin of Empty");
    // Duplicate: index 5 repeats 0 and index 3 repeats 2, so the least index that repeats is 3.
    let mut dup = keys.clone();
    dup[5] = keys[0];
    dup[3] = keys[2];
    assert_eq!(run(&dup, &ones, salt, &no_commit).err(), Some(Refusal::Duplicate(2, 3)));
    assert!(run(&keys, &ones, salt, &no_commit).is_ok(), "twin of Duplicate");
    // Weights: a zero weight, or a total of 2^64.
    let mut zero = ones.clone();
    zero[6] = 0;
    assert_eq!(run(&keys, &zero, salt, &no_commit).err(), Some(Refusal::Weights));
    assert_eq!(run(&keys[..2], &[1 << 63, 1 << 63], salt, &no_commit).err(), Some(Refusal::Weights));
    assert!(run(&keys[..2], &[1 << 63, (1 << 63) - 1], salt, &no_commit).is_ok(), "twin of Weights");
    // SameAddress: these two keys share an address.
    let (x, y) = (
        counted(unhex("b56118de5d3bed49").try_into().unwrap()),
        counted(unhex("89643473c646456a").try_into().unwrap()),
    );
    let mut twins = keys.clone();
    twins[6] = x;
    twins[0] = y;
    assert_eq!(run(&twins, &ones, salt, &no_commit).err(), Some(Refusal::SameAddress(0, 6)));
    twins[0] = keys[0];
    assert!(run(&twins, &ones, salt, &no_commit).is_ok(), "twin of SameAddress");
}

#[test]
fn too_many_keys() {
    let keys: Vec<[u8; 1952]> = (0..16_129).map(|i| counted((i as u64).to_le_bytes())).collect();
    let ones = vec![1u64; 16_129];
    let salt = Salt::Drawn(bytes_0_to_55());
    assert_eq!(run(&keys, &ones, salt, &no_commit).err(), Some(Refusal::TooMany));
    assert!(run(&keys[..16_128], &ones[..16_128], salt, &no_commit).is_ok(), "twin of TooMany");
}

/// Section 12: the three keys from seeds 0, 1 and 2 under the salt of bytes 0 to 55; then Rebuild, with its refusals.
#[test]
fn three_keys_answer() {
    let keys = [key([0; 32]), key([1; 32]), key([2; 32])];
    let list: Vec<(&[u8; 1952], u64)> = keys.iter().map(|k| (k, 1)).collect();
    let r = register_with(&list, Salt::Drawn(bytes_0_to_55()), &commit_threaded).expect("registers");
    assert_eq!(head(&r.header[8..16]), "6a4160d19d490aff", "top");
    assert_eq!(head(&r.id), "2cedd44a14d29754", "id");
    assert_eq!(r.header.len(), 120, "15 words with unit weights");
    assert!(rebuild(&list, &r.header, &commit_threaded).is_ok(), "Rebuild gives the header back");
    let mut changed = r.header.clone();
    changed[64] ^= 1;
    assert_eq!(rebuild(&list, &changed, &commit_threaded).err(), Some(Refusal::OtherHeader), "another salt");
    let swapped: Vec<(&[u8; 1952], u64)> = vec![list[1], list[0], list[2]];
    assert_eq!(
        rebuild(&swapped, &r.header, &commit_threaded).err(),
        Some(Refusal::OtherHeader),
        "another order"
    );
    // These three are refused before any commitment.
    let never = |_: &ShardTable, _: &SaltWords| -> Vec<u64> { panic!("a commitment") };
    for wrong in [&r.header[..112], &[0xff; 120][..], &[&r.header[..], &[1; 8]].concat()] {
        assert_eq!(rebuild(&list, wrong, &never).err(), Some(Refusal::OtherHeader));
    }
}

/// Section 12: the hashed salt of K(0), ..., K(4032), which needs no commitment.
#[test]
fn hashed_salt_answer() {
    let trs: Vec<[u8; 64]> = (0..4033u64).map(|i| mldsa::hash::tr(&counted(i.to_le_bytes()))).collect();
    assert_eq!(head(&aggregate_reference::register::salt_of_list(&trs)), "b56faef8768847b3");
    assert_ne!(head(&aggregate_reference::register::salt_of_list(&trs[1..])), "b56faef8768847b3", "control");
}

/// Section 12: K(0), ..., K(4032) with a hashed salt.
#[test]
#[ignore = "heavy: two shards at nu = 12; run by hand"]
fn counted_keys_answer() {
    let keys: Vec<[u8; 1952]> = (0..4033).map(|i| counted((i as u64).to_le_bytes())).collect();
    let r = run(&keys, &vec![1; 4033], Salt::Hashed, &commit_threaded).expect("registers");
    let sigma: Vec<u64> =
        (0..7).map(|i| u64::from_le_bytes(r.header[64 + 8 * i..72 + 8 * i].try_into().unwrap())).collect();
    let salt = salt_words(&sigma.try_into().unwrap());
    let d0 = aggregate_reference::register::descriptor(12, &r.coms[0], &salt);
    let d1 = aggregate_reference::register::descriptor(12, &r.coms[1], &salt);
    assert_eq!(head(&r.header[64..72]), "b56faef8768847b3", "salt");
    assert_eq!(
        (head_words(&d0), head_words(&d1)),
        ("ce98a2adc34269d7".to_string(), "0eda8a82fee272e9".to_string())
    );
    assert_eq!(head(&r.header[8..16]), "eff4b575ffe2afb9", "top");
    assert_eq!(head(&r.id), "4e7c0cd2355c3b41", "id");
    assert_eq!(
        r.header[64..120],
        aggregate_reference::register::salt_of_list(
            &keys.iter().map(|k| mldsa::hash::tr(k)).collect::<Vec<_>>()
        )[..]
    );
}

/// The keys of a case.
fn keys_of(seed: usize, c: &Json) -> Vec<[u8; 1952]> {
    listed_keys(seed as u64, c).into_iter().map(|k| k.try_into().unwrap()).collect()
}

/// Registers the named list of the vectors, and compares its header and identifier with the files.
fn registers(name: &str) -> Registration {
    let all = cases(FORM);
    let c = all.get("headers").list().iter().find(|c| c.get("name").text() == name).unwrap();
    let (keys, w) = (keys_of(all.get("key_seed").index(), c), c.get("weights").list());
    let weights: Vec<u64> = (0..keys.len()).map(|i| w[i % w.len()].index() as u64).collect();
    let salt = Salt::Drawn(c.get("salt_bytes").bytes().try_into().unwrap());
    let r = run(&keys, &weights, salt, &commit_threaded).unwrap();
    assert_eq!((&r.header, &r.id[..]), (&file("header", name), &file("id", name)[..]), "{name}");
    r
}

/// The list of 253 weighted keys, whose commitment stands in the inner proof after the shard's byte and the bitmap.
#[test]
fn the_list_of_the_inner_proof() {
    let com = aggregate_reference::words_of(&file("inner", "253")[33..33 + 8 * 113]);
    assert_eq!(registers("253").coms, [com]);
}

#[test]
#[ignore = "takes minutes of one core: three shards at 2^8 slots, one at 2^10 and four at 2^12"]
fn the_other_lists() {
    for name in ["256", "253-weights", "253-salt", "1024", "16128"] {
        registers(name);
    }
}

/// The refusals of the cases, in their order and under both kinds of salt. Their twins are the tests above.
#[test]
fn cases_of_register() {
    let all = cases(FORM);
    assert_eq!(all.get("registrations").list().len(), 12);
    for c in all.get("registrations").list() {
        let keys = keys_of(all.get("key_seed").index(), c);
        let weights = vec![c.get("weight").text().parse().unwrap(); keys.len()];
        for salt in [Salt::Drawn(bytes_0_to_55()), Salt::Hashed] {
            let got = run(&keys, &weights, salt, &no_commit).err().map(|r| format!("{r:?}"));
            assert_eq!(got.as_deref(), Some(c.get("verdict").text()), "{}", c.get("case").text());
        }
    }
}

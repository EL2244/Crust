//! Known answers for the parts of the protocol that a second program, written from the specification alone, must
//! reproduce. Each value has its inputs beside it, or a fixed seed from harness::seed::fixed. Long values are pinned
//! by their digest (the first 32 bytes of SHAKE256). WRITE_VECTORS=1 writes the files anew.
mod common;

use common::clear::{self, Clear};
use graupel::Abort;
use graupel::coordinator;
use graupel::dealer::{
    ERROR, GAMMA_ROUNDING, GAMMA_WEIGHT, SEED_VALUE, Secrets, correlate, deal_with, key_passes,
};
use graupel::engine::{block_hash, ciphertext_hash};
use graupel::fips::{LEN_K, LEN_L, Q, challenge};
use graupel::gate::{BOUND_BYTES, CELLS, P, P4, bounds_pass, range, refused_cells};
use graupel::hash;
use graupel::lock::{self, Layout, MODULUS};
use graupel::pads::Pads;
use graupel::party::{self, Batch};
use graupel::pick::cosines::COSINES;
use graupel::pick::{Offsets, admissible, autocorrelation, pick, round_w};
use graupel::sampler::{self, DITHER_Y, DITHER_Y_PRIME, FLOOD, LOCK_NOISE, gauss, round_noisily};
use graupel::session::{V_SHARE, Z_SHARE, formatted};
use graupel::sharing::{self, Weighted, lagrange};
use graupel::table::{Table, table_hash, uniform_half, write_row};
use graupel::wire::{self, Parts};
use graupel_fhe::opening::{Ciphertext, DEGREE, LIMBS, PRIMES, Ring};
use graupel_fhe::table::{Row, RowKind, lock_rows, main_rows, small_row};
use harness::seed::fixed;
use harness::stock::assert_verifies;
use harness::vectors::Vectors;
use mldsa::Xof;

const HEAD: &str =
    "Known answers of the parts of Graupel, written by tests/vectors.rs. README.md gives the form.";

const RUN_HEAD: &str = "One run of Graupel at 2 of 3 on the engine in the clear, written by tests/vectors.rs. README.md gives the form.";

fn path(name: &str) -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("vectors").join(name)
}

fn seed<const N: usize>(label: &str) -> [u8; N] {
    fixed(label, 0)
}

/// count values below a modulus: SHAKE256 on the label, read in words of 8 bytes, each reduced.
fn values(label: &str, count: usize, modulus: u64) -> Vec<u64> {
    let mut bytes = vec![0; 8 * count];
    Xof::shake256().with(label.as_bytes()).finish().squeeze(&mut bytes);
    bytes.as_chunks().0.iter().map(|&word| u64::from_le_bytes(word) % modulus).collect()
}

fn u64s(values: &[u64]) -> Vec<u8> {
    values.iter().flat_map(|x| x.to_le_bytes()).collect()
}

fn i64s(values: &[i64]) -> Vec<u8> {
    values.iter().flat_map(|x| x.to_le_bytes()).collect()
}

fn u128s(values: &[u128]) -> Vec<u8> {
    values.iter().flat_map(|x| x.to_le_bytes()).collect()
}

fn numbers(values: &[u64]) -> String {
    values.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ")
}

fn signed(values: &[i64]) -> String {
    values.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ")
}

/// Encodings and every oracle, each on fixed inputs.
fn oracles(v: &mut Vectors) {
    let mut parts = Parts::new();
    parts.part(b"");
    parts.part(b"ab");
    parts.number(513);
    parts.part(&[7; 40]);
    v.bytes("parts of \"\", \"ab\", the number 513 and 40 bytes of 7", parts.bytes());
    for modulus in [3, 1 << 11, 1 << 14, Q, P4, V_SHARE] {
        let (written, mut bytes) = (values("written", 5, modulus), Vec::new());
        wire::write(&mut bytes, &written, modulus);
        assert_eq!(wire::read(&bytes, 5, modulus).unwrap()[..], written[..]);
        v.bytes(&format!("5 values of \"written\" below {modulus}, packed"), &bytes);
    }
    let residues: Vec<u32> =
        (0..LIMBS).flat_map(|i| values("residues", 2, PRIMES[i])).map(|x| x as u32).collect();
    v.bytes("2 values of \"residues\" below each prime of Q, packed", &sharing::write(&residues));
    v.text("Lagrange weight of 40 at 0 among 2, 40, 128", &numbers(&lagrange(&[2, 40, 128], 0, 40)));
    v.bytes("the message \"m\" under the context \"ctx\"", &formatted(b"ctx", b"m").unwrap());

    let (a, b, c): ([u8; 64], [u8; 64], [u8; 64]) = (seed("digest a"), seed("digest b"), seed("digest c"));
    let opener: [u8; 48] = seed("opener");
    let long: Vec<u8> = (0..(1usize << 20) + 100).map(|k| (k * 7 % 251) as u8).collect();
    v.bytes("key id of \"key\"", &hash::key_id(b"key"));
    v.bytes("table of 100 bytes", &hash::table(&long[..100]));
    v.bytes("table of 2^20 + 100 bytes", &hash::table(&long));
    v.bytes("task of \"task\"", &hash::task(b"task"));
    v.bytes("session of a, [1, 3], \"list\", b", &hash::session(&a, &[1, 3], b"list", &b));
    v.bytes("batch of a, [b, c]", &hash::batch(&a, &[b, c]));
    v.bytes("view bodies of a, [1, 3], \"reply\"", &hash::view_bodies(&a, &[1, 3], b"reply"));
    v.bytes("opening view of a, [1, 4], b", &hash::opening_view(&a, &[1, 4], &b));
    v.bytes(
        "view openers of a, [1, 4], [1, 3], \"openers\"",
        &hash::view_openers(&a, &[1, 4], &[1, 3], b"openers"),
    );
    v.bytes("view values of a, [4], \"values\"", &hash::view_values(&a, &[4], b"values"));
    v.bytes("ciphertext of \"c0\", \"c1\"", &hash::ciphertext(b"c0", b"c1"));
    v.bytes("ciphertexts of a, \"bounds\"", &hash::ciphertexts(&a, b"bounds"));
    v.bytes(
        "committee of 2, order 9, keys \"x\", \"y\"",
        &hash::committee(2, 9, &[b"x".to_vec(), b"y".to_vec()]),
    );
    v.bytes("report of \"report\"", &hash::report(b"report"));
    v.bytes("key file form of \"report\"", &graupel::session::key_file_form(b"report"));
    v.bytes("mark under the first half of c, of a, b, 3", &hash::mark(&c[..32], &a, &b, 3));
    v.bytes("sealed \"record\"", &graupel::stored::seal(b"record"));
    v.bytes("commit coin of a, 3, opener", &hash::commit_coin(&a, 3, &opener));
    v.bytes("coin piece of a, 3, opener", &hash::coin_piece(&a, 3, &opener));
    v.bytes("coin of a, [1, 3], b, c", &hash::coin(&a, &[1, 3], &b, &c));
    v.bytes("block id of a, 5", &hash::block_id(&a, 5));
    let (commitment, hiding) = hash::commit_w(&a, 9, 2, &opener);
    v.bytes("commit w of a, 9, 2, opener", &commitment);
    v.text("hiding values, first 8", &numbers(&hiding[..8]));
    v.digest("hiding values, all 1,536", &u64s(&hiding));
    let half = hash::uniform_half(&a, b"zero", 1, PRIMES[0], 16);
    v.text("uniform half of a, \"zero\", 1, first prime, 16 values", &numbers(&half));
    let matrix = hash::lock_matrix(&a, 9, &opener, 2, Some(700), 1024);
    v.text("lock matrix of a, 9, opener, 2, digit 700, first 8", &numbers(&matrix[..8]));
    v.digest("lock matrix, all 1,024", &u64s(&matrix));
    let matrix = hash::lock_matrix(&a, 9, &opener, 4, None, 1024);
    v.digest("lock matrix of a, 9, opener, 4, no digit, all 1,024", &u64s(&matrix));
    let mask = hash::mask_z(&a, 9, 2, &[5; 32], Z_SHARE);
    v.text("mask z of a, 9, 2, [5; 32], first 8", &numbers(&mask[..8]));
    v.digest("mask z, all 1,280", &u64s(&mask));
    v.bytes("view mask of a, 2, [6; 32], 9", &hash::view_mask(&a, 2, &[6; 32], 9));
    let id: [u8; 48] = seed("block id");
    let streams = hash::streams(&id, 2, 1, 2);
    v.text(
        "streams of a block id, 2 outputs, 1 step, 2 rows, first 8",
        &numbers(&streams.iter().map(|&x| x as u64).collect::<Vec<_>>()[..8]),
    );
    v.digest("streams, all 2,048", &streams.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>());
    let coin_key: [u8; 32] = seed("coin key");
    let fresh: [u8; 48] = seed("fresh");
    v.bytes(
        "draw of 3, fresh, \"y\", 9, a, none, 48 bytes",
        &hash::draw(&coin_key, 3, &fresh, b"y", 9, &a, None, 48),
    );
    v.bytes(
        "draw of 3, fresh, \"v\", 9, a, b, 48 bytes",
        &hash::draw(&coin_key, 3, &fresh, b"v", 9, &a, Some(&b), 48),
    );
    let pair_key: [u8; 32] = seed("pair key");
    let pad = hash::pad(&pair_key, hash::label::PAD_W, 1, 3, &a, 9, None, 8, Q);
    v.text("pad w of 1, 3, a, 9, none, 8 values below q", &numbers(&pad));
    let pad = hash::pad(&pair_key, hash::label::PAD_LOCK, 1, 3, &a, 9, Some(&b), 8, MODULUS);
    v.text("pad lock of 1, 3, a, 9, b, 8 values below 2^11", &numbers(&pad));
    let pad = hash::pad(&pair_key, hash::label::PAD_V, 1, 3, &a, 9, Some(&b), 8, V_SHARE);
    v.text("pad v of 1, 3, a, 9, b, 8 values below 2^8 p^4", &numbers(&pad));
    let pad = hash::pad(&pair_key, hash::label::PAD_Z, 1, 3, &a, 9, Some(&b), 8, Z_SHARE);
    v.text("pad z of 1, 3, a, 9, b, 8 values below 2^8 q", &numbers(&pad));
    v.bytes("view key of 1, 3, a, to 3", &hash::view_key(&pair_key, 1, 3, &a, 3));

    // The signers 1, 2 and 4 of four parties, where the parties i < j share the seed "pair" at index 16 i + j.
    let keys = |i: u64| -> Vec<u8> {
        let key = |j: u64| if i == j { [0; 32] } else { fixed("pair", 16 * i.min(j) + i.max(j)) };
        (1..=4).flat_map(key).collect()
    };
    let (signers, mut total) = ([1u8, 2, 4], vec![0; 4]);
    for place in 0..3 {
        let (pads, mut sum) = (Pads::new(&keys(signers[place] as u64), &signers, place), vec![0; 4]);
        pads.add(hash::label::PAD_W, &a, 9, None, &mut sum, Q);
        pads.add(hash::label::PAD_W, &a, 9, None, &mut total, Q);
        v.text(&format!("all pads w of party {} on a, 9, none, 4 values", signers[place]), &numbers(&sum));
        v.bytes(&format!("gate key of party {} on a", signers[place]), &pads.gate_key(&a)[..]);
    }
    assert_eq!(total, [0; 4]);
}

/// The Gaussian table, single draws, and each noisy conversion.
fn sampling(v: &mut Vectors) {
    let table = sampler::table::TABLE;
    v.text("gaussian table, entries", &table.len().to_string());
    v.bytes("gaussian table, first entry", &table[0].to_le_bytes());
    v.bytes("gaussian table, last entry", &table[table.len() - 1].to_le_bytes());
    v.digest("gaussian table, all entries", &u128s(&table));
    // A draw passes entry k exactly if its upper 127 bits lie below the entry.
    for k in 0..table.len() {
        let (at, size) = (table[k] << 1, k as i64);
        let draws = [at - 2, at - 1, at, at + 1].map(|x| gauss(x.to_le_bytes()));
        assert_eq!(draws, [size + 1, -size - 1, size, -size]);
    }
    let draws: Vec<i64> = (0..16).map(|k| gauss(fixed("gauss", k))).collect();
    v.text("draws on \"gauss\" at the indexes 0 to 15", &signed(&draws));
    let mut fractions = vec![0, 1, 1 << 127, u128::MAX];
    fractions.extend((4..NOISY).map(|k| u128::from_le_bytes(fixed("fraction", k))));
    let laws = [
        ("dither y", DITHER_Y, Q),
        ("dither y'", DITHER_Y_PRIME, Q),
        ("flood v", FLOOD, V_SHARE),
        ("flood z", FLOOD, Z_SHARE),
        ("lock", LOCK_NOISE, MODULUS),
    ];
    for (name, noise, modulus) in laws {
        let bytes: Vec<u8> = (0..NOISY).flat_map(|k| fixed::<{ sampler::BYTES }>(name, k)).collect();
        let rounded = round_noisily(&bytes, noise, &fractions, modulus);
        v.text(&format!("{name}: noisy rounding, first 8"), &numbers(&rounded[..8]));
        v.digest(&format!("{name}: noisy rounding, all"), &u64s(&rounded));
    }
}

/// The values that each noisy conversion rounds.
const NOISY: u64 = 2_048;

/// The dealer's key, its test and Gamma.
fn keys(v: &mut Vectors) -> Secrets {
    // The first key of this seed fails the test, so the dealer draws a second one.
    let dealer: [u8; 64] = fixed("dealer", 92);
    let mut parts = Parts::new();
    parts.part(&dealer);
    parts.part(b"signing key");
    parts.number(0);
    let mut xi = [[0; 32]; 2];
    Xof::labelled(b"graupel/dealer").with(parts.bytes()).finish().squeeze(xi.as_flattened_mut());
    let secrets = Secrets::draw(&dealer);
    assert_eq!(secrets.xi, xi[1]);
    v.bytes("stock key, the first xi, whose key fails the test", &xi[0]);
    v.bytes("stock key, xi", &secrets.xi);
    v.digest("stock key, public key", &secrets.public_key);
    v.digest("stock key, s1 and s2", &i64s(&secrets.signing));
    v.text("key test of the stock key", &key_passes(&secrets.signing).to_string());
    // One large value has no correlation with its shifts, so the first term alone refuses it.
    let one = |value: i64| Vec::from_iter((0..secrets.signing.len()).map(|k| if k == 0 { value } else { 0 }));
    assert!(key_passes(&one(754)) && !key_passes(&one(755)));
    // The edge of the test: coefficients rise to 4 one by one, first in s2 and then, in finer steps, in s1.
    let (mut key, mut coarse, mut fine) = (secrets.signing.clone(), 0, 0);
    while key_passes(&key) {
        key[LEN_L + coarse] = 4 * key[LEN_L + coarse].signum();
        coarse += 1;
    }
    key[LEN_L + coarse - 1] = secrets.signing[LEN_L + coarse - 1];
    while key_passes(&key) {
        key[fine] = 4 * key[fine].signum();
        fine += 1;
    }
    v.text(
        "key test: the first count of values of s2, set to 4 times their sign, that fails",
        &coarse.to_string(),
    );
    v.text(
        "key test: with one value of s2 fewer, the first such count of values of s1 that fails",
        &fine.to_string(),
    );
    let g = correlate(&secrets.signing, &secrets.signing, 36);
    v.text("weighted autocorrelation G_0 to G_3", &signed(&g[..4]));
    v.digest("weighted autocorrelation, 256 values", &i64s(&g));
    let centre = |k: usize| GAMMA_WEIGHT * if k == 0 { 49 } else { 2 } * g[k] as i128;
    let centres: Vec<i64> = (0..128).map(|k| (centre(k) >> 64) as i64).collect();
    assert!((0..128).all(|k| (-26..=27).contains(&(secrets.gamma[k] - centres[k]))));
    v.text("centres of Gamma, rounded down, first 8", &signed(&centres[..8]));
    v.digest("centres of Gamma, rounded down, 128 values", &i64s(&centres));
    v.text("Gamma, first 8", &signed(&secrets.gamma[..8]));
    v.digest("Gamma, 128 values", &i64s(&secrets.gamma));
    v.digest("evaluation key", &i64s(&secrets.main));
    v.digest("opening key", &i64s(&secrets.opening));
    v.digest("lock keys", &i64s(&secrets.lock_keys));
    v.digest("values of the seed rows", &i64s(&secrets.seed_values.concat()));
    secrets
}

/// The offset pick and its filters.
fn picks(v: &mut Vectors, secrets: &Secrets) {
    let edges = [0, 255, 256, 767, 768, Q - 257, Q - 256, Q - 1];
    v.text(
        "rounded w at 0, 255, 256, 767, 768, q - 257, q - 256, q - 1",
        &numbers(&edges.map(|w| round_w(w) as u64)),
    );
    let offsets = Offsets::new(&secrets.public_key());
    // The picks 232 and 233 change if the margin of the score moves by one, up or down.
    for k in [0, 1, 232, 233] {
        let mu: [u8; 64] = fixed("mu", k);
        let w: Vec<u16> =
            values(&format!("rounded w {k}"), LEN_K, 1 << 14).iter().map(|&x| x as u16).collect();
        let pick = pick(&offsets, &mu, &w).expect("a pick exists");
        v.text(&format!("pick {k}: offset"), &pick.offset.to_string());
        v.bytes(&format!("pick {k}: commitment hash"), &pick.c_tilde);
        v.digest(&format!("pick {k}: w1"), &i64s(&pick.w1));
        v.digest(&format!("pick {k}: challenge"), &i64s(&pick.c));
        v.digest(&format!("pick {k}: shift of z"), &i64s(&pick.shift()));
    }
    // Among these challenges each filter refuses some that the other two admit.
    let (mut verdicts, mut alone) = (Vec::new(), [0u64; 3]);
    for k in 0..CHALLENGES {
        let c = challenge(&fixed("challenge", k));
        let e = autocorrelation(&c);
        let energy = e[1..].iter().map(|x| x * x).sum::<i64>() <= 1_250;
        let small = e.iter().all(|x| x.abs() <= 12);
        let verdict = admissible(&c);
        alone[0] += (!energy && small) as u64;
        alone[1] += (energy && !small) as u64;
        alone[2] += (energy && small && !verdict) as u64;
        verdicts.push(verdict as u8);
    }
    // The peaks of these two challenges are 391.96 and 392.003, and both pass the other filters.
    let edge = [333_393, 398_183].map(|k| admissible(&challenge(&fixed("challenge", k))));
    assert_eq!(edge, [true, false]);
    v.text("verdicts on the challenges 333,393 and 398,183", &format!("{} {}", edge[0], edge[1]));
    let e = autocorrelation(&challenge(&seed("challenge")));
    v.digest("weights on Gamma for challenge 0", &i64s(&e));
    v.text("challenges admitted", &verdicts.iter().filter(|&&x| x == 1).count().to_string());
    v.text("challenges over the energy alone, the largest value alone, and the peak alone", &numbers(&alone));
    v.digest("verdict on each challenge, one byte each", &verdicts);
    v.digest("the 512 cosines of the test on the peak", &i64s(&COSINES));
}

/// The challenges that the filters judge.
const CHALLENGES: u64 = 4_096;

/// The window, and the test on a block's bounds.
fn gates(v: &mut Vectors) {
    let mask = |value: u64| -> u32 {
        let refused = refused_cells(value);
        (0..CELLS).map(|i| (refused[i] as u32) << i).sum()
    };
    for value in [0, P * P * P - 1, 25 * P * P * P - 1, 25 * P * P * P, 123_456_789_012, P4 - 1] {
        v.text(
            &format!("range and refused cells (bit i for cell i) at {value}"),
            &format!("{} {:08x}", range(value), mask(value)),
        );
    }
    let all: Vec<u8> = (0..P).flat_map(|digit| mask(digit * P * P * P).to_le_bytes()).collect();
    v.digest("refused cells at each top digit, 4 bytes each", &all);
    // All bounds are 0 but one of the last attempt, which has these bits and then one more.
    let passes = |place: usize, bits: u64| {
        let mut bounds = vec![0; BOUND_BYTES];
        let at = BOUND_BYTES - 8 * (14 - place);
        bounds[at..at + 8].copy_from_slice(&bits.to_le_bytes());
        bounds_pass(&bounds)
    };
    let edges = [
        (0, 0x3969_fdf8_bcce_533d),
        (1, 0x3866_a09e_667f_3bcc),
        (2, 0x3840_0000_0000_0000),
        (13, NONCE_EDGE),
    ];
    for (place, bits) in edges {
        let verdicts = format!("{} {}", passes(place, bits), passes(place, bits + 1));
        v.text(&format!("bound {place} with the bits {bits:016x}, and with one more"), &verdicts);
        assert_eq!(verdicts, "true false");
    }
}

/// The largest binary64 number that is at most floor(2^48.5) steps of 2^-170.
const NONCE_EDGE: u64 = 0x3856_a09e_667f_3bc0;

/// A ciphertext under the opening key with fixed halves.
fn ciphertext(ring: &Ring, label: &str) -> Ciphertext {
    let residues = |half: &str| {
        let mut words = Vec::with_capacity(LIMBS * DEGREE);
        for i in 0..LIMBS {
            words.extend(values(&format!("{label} {half} {i}"), DEGREE, PRIMES[i]).iter().map(|&x| x as u32));
        }
        ring.from_residues(&words)
    };
    Ciphertext { c0: residues("c0"), c1: residues("c1") }
}

/// The lock's layout, matrices and shares, and a phase share.
fn locks(v: &mut Vectors) {
    for signers in [2, 8, 9, 32, 33, 128] {
        v.text(&format!("lock coordinates for {signers} signers"), &Layout::of(signers).count.to_string());
    }
    let key: [u8; 32] = seed("unlock key");
    for signers in [3, 9, 33] {
        let layout = Layout::of(signers);
        let mut x = vec![0; layout.count];
        layout.add_key(1, &key, &mut x);
        v.digest(&format!("the unlock key at place 1 of {signers} on zero coordinates"), &u64s(&x));
        assert_eq!(layout.read_key(1, &x), key);
        let noisy = values("lock sum", layout.count, MODULUS);
        v.bytes(
            &format!("the key at place 1 of {signers}, read from values of \"lock sum\""),
            &layout.read_key(1, &noisy),
        );
    }
    let layout = Layout::of(9);
    let context =
        lock::Context { batch: seed("batch"), attempt: 9, c_tilde: seed("c tilde"), v: 123_456_789_012 };
    let matrices = lock::matrices(&context, 2);
    let flat: Vec<i64> = matrices.iter().flatten().flatten().copied().collect();
    v.digest("lock matrices for two rows", &i64s(&flat));
    let ring = Ring::new();
    let share: Vec<u32> =
        (0..LIMBS).flat_map(|i| values(&format!("share {i}"), DEGREE, PRIMES[i])).map(|x| x as u32).collect();
    let weighted = Weighted::new(&ring, &share, &[1, 2, 3], 2);
    let c = ciphertext(&ring, "statistic");
    let phase = ring.residues(&weighted.phase(&ring, &c), DEGREE);
    v.digest("phase share of party 2 of [1, 2, 3]", &sharing::write(&phase));
    let first = Weighted::new(&ring, &share, &[1, 2, 3], 1);
    let phase = ring.residues(&first.phase(&ring, &c), DEGREE);
    v.digest("phase share of party 1 of [1, 2, 3], which adds c0", &sharing::write(&phase));
    let delta = lock::difference(&ring, &c, context.v);
    v.bytes("hash of that ciphertext less v'/p^4", &ciphertext_hash(&ring, &delta));
    let products = [0, 1, 2, 3, 4].map(|k| ciphertext(&ring, &format!("product {k}")));
    let lambda = lock::share(&ring, &weighted, &products, &context, layout.count);
    v.digest("lock share of party 2 on 774 coordinates", &u128s(&lambda));
}

/// The table's byte form.
fn tables(v: &mut Vectors) {
    let table_seed: [u8; 32] = seed("table seed");
    let half = uniform_half(&table_seed, &small_row(RowKind::Zero, 1));
    v.digest("uniform half of zero row 1", &sharing::write(&half));
    let row = Row { kind: RowKind::Lock, number: 3, primes: vec![PRIMES[0], PRIMES[5]], count: 16 };
    let half = uniform_half(&table_seed, &row);
    v.text(
        "uniform half of a lock row 3 on two primes, 16 values each",
        &numbers(&half.iter().map(|&x| x as u64).collect::<Vec<_>>()),
    );
    let mut bytes = Vec::new();
    write_row(&mut bytes, &row, &half);
    v.bytes("the same values written as a row", &bytes);
    v.bytes("table hash of those bytes", &table_hash(&bytes));
    let rows = [
        vec![small_row(RowKind::SigningKey, 0)],
        (0..3).map(|k| small_row(RowKind::Zero, k)).collect(),
        lock_rows(),
        main_rows(),
    ];
    let (mut list, mut total) = (String::new(), graupel::table::SEED);
    for row in rows.iter().flatten() {
        list += &format!("{} {} {} {:?}\n", row.kind.label(), row.number, row.count, row.primes);
        total += row.primes.iter().map(|&p| wire::length(row.count, p)).sum::<usize>();
    }
    v.digest("rows of the table, a line each", list.as_bytes());
    v.text("rows and bytes of the table", &format!("{} {total}", list.lines().count()));
}

/// Four constants of the dealer, whose low bits no draw shows, and the hash of a block of stand-in ciphertexts.
fn weights_and_block(v: &mut Vectors) {
    let weights = [ERROR, SEED_VALUE, GAMMA_ROUNDING].map(|noise| format!("{} {}", noise.last, noise.bits));
    v.text("last weight and grid for errors, seed values and Gamma", &weights.join(" "));
    v.text("weight of Gamma, times 2^64", &GAMMA_WEIGHT.to_string());
    let limb = |at: usize| values(&format!("block limb {at}"), DEGREE, PRIMES[at % LIMBS]);
    let first = Vec::from_iter((0..2 * LIMBS).map(limb));
    let words = |nonce: bool, into: &mut dyn FnMut(&[u32])| {
        for n in if nonce { 0..8 } else { 8..137 } {
            let moved = |at: usize| first[at].iter().map(move |x| ((x + n) % PRIMES[at % LIMBS]) as u32);
            into(&Vec::from_iter((0..2 * LIMBS).flat_map(moved)));
        }
    };
    let bounds = u64s(&values("block bounds", 98, 1 << 62));
    v.bytes("block hash of 137 ciphertexts and 98 bounds", &block_hash(words, &bounds));
}

#[test]
fn known_answers_of_the_parts() {
    let mut v = Vectors::open(path("parts.txt"), HEAD);
    oracles(&mut v);
    sampling(&mut v);
    let secrets = keys(&mut v);
    picks(&mut v, &secrets);
    gates(&mut v);
    locks(&mut v);
    tables(&mut v);
    weights_and_block(&mut v);
    v.finish();
}

/// Each signer's step on one message.
fn round<S, T>(
    states: Vec<S>,
    message: &[u8],
    step: impl Fn(S, &[u8]) -> Result<(T, Vec<u8>), Abort>,
) -> (Vec<T>, Vec<Vec<u8>>) {
    let (mut next, mut replies) = (Vec::new(), Vec::new());
    for state in states {
        let (state, reply) = step(state, message).unwrap();
        next.push(state);
        replies.push(reply);
    }
    (next, replies)
}

fn record(v: &mut Vectors, name: &str, messages: &[Vec<u8>]) {
    for (k, message) in messages.iter().enumerate() {
        v.digest(&format!("{name}: signer at place {k}, {} bytes", message.len()), message);
    }
}

/// One session on these attempts. It gives the batches back.
fn session(
    v: &mut Vectors,
    table: &Table<Clear>,
    public_key: &[u8],
    (parties, batch): (Vec<Batch<Clear>>, coordinator::Batch),
    attempts: &[u8],
) -> (Vec<Batch<Clear>>, coordinator::Batch) {
    let (name, message) = (format!("attempts {attempts:?}"), b"a message of the vectors");
    let (requested, request) = batch.request(attempts, b"ctx", message).unwrap();
    v.bytes(&format!("{name}: request"), &request);
    let (states, replies) = round(parties, &request, |b, r| {
        {
            let approval = common::approve(&b, b"ctx", message);
            b.open_w(r, &approval)
        }
        .map_err(|r| r.abort)
    });
    record(v, &format!("{name}: online round 1"), &replies);
    let (picked, openers) = requested.list_openers(&replies).unwrap();
    v.digest(&format!("{name}: openers"), &openers);
    let (states, replies) = round(states, &openers, |s, m| s.share_statistic(table, m));
    record(v, &format!("{name}: online round 2"), &replies);
    let (returned, values) = picked.return_v(&replies).unwrap();
    v.bytes(&format!("{name}: returned values"), &values);
    let (parties, replies) = round(states, &values, |s, m| s.respond(table, m));
    record(v, &format!("{name}: online round 3"), &replies);
    let (batch, signatures) = returned.finish(&replies).unwrap();
    v.text(&format!("{name}: signatures"), &signatures.len().to_string());
    for (k, signature) in signatures.iter().enumerate() {
        assert_verifies(public_key, b"ctx", message, signature);
        v.digest(&format!("{name}: signature {k}"), signature);
    }
    (parties, batch)
}

#[test]
fn known_answers_of_a_run() {
    let mut v = Vectors::open(path("run.txt"), RUN_HEAD);
    let dealt = deal_with(2, 3, &seed("run dealer"), &mut |secrets, table| {
        table.extend_from_slice(&clear::part(secrets))
    });
    let table = Table::load_with(&dealt.table, Clear::load).unwrap();
    v.digest("group key", &dealt.group.encode());
    v.digest("table", &dealt.table);
    for share in &dealt.shares {
        v.digest(&format!("stored share of party {}", share.party()), &share.encode());
    }
    let signers = [1u8, 3];
    let (started, task) = coordinator::start(&dealt.group, 2, &signers).unwrap();
    v.bytes("task", &task);
    let shares: Vec<_> = signers.iter().map(|&p| &dealt.shares[p as usize - 1]).collect();
    let (states, replies) = round(shares, &task, |share, task| {
        party::start(share, &table, task, &fixed("run fresh", share.party() as u64))
    });
    record(&mut v, "round 1", &replies);
    let (listed, commitments) = started.list_commitments(&replies).unwrap();
    let (states, replies) = round(states, &commitments, |s, m| s.open_coin(m));
    record(&mut v, "round 2", &replies);
    let (listed, openers) = listed.list_openers(&replies).unwrap();
    let (states, replies) = round(states, &openers, |s, m| s.commit_nonces(&table, m));
    record(&mut v, "round 3", &replies);
    let (batch, reply) = listed.collect(&replies).unwrap();
    v.digest("reply of round 3", &reply);
    let mut batches = (states.into_iter().map(|s| s.finish(&reply).unwrap()).collect(), batch);
    for attempts in [&[0][..], &[1, 13], &[2, 3, 4, 5, 6, 7, 8, 9]] {
        batches = session(&mut v, &table, &dealt.group.public_key, batches, attempts);
    }
    v.finish();
}

//! Laws that the Lean ties take as given, played against the crate. lean/LAWS.md tells what a law is.
//!
//! Expected values come from copies of the Lean definitions, here and in laws/plain.rs. The first test holds most
//! copies against values that Lean computes at fixed points (laws/values.txt, from lean/ties/test/laws/graupel.sh). The copies
//! of scaledNonce, Within and HoldsConstant, which are on real numbers, are not among them. The tests on the circuit
//! share a dealt table and two blocks, which take about a minute to make. LAW_KEYS asks for more tables than one.
#[path = "../laws/plain.rs"]
mod plain;

use graupel::dealer::{Secrets, deal, deal_with};
use graupel::engine::{Engine, Fhe, public_vectors};
use graupel::gate::bounds_pass;
use graupel::key::GroupKey;
use graupel::table::{Reader, Table, uniform_half};
use graupel_fhe::opening::{Ciphertext, DEGREE, LIMBS, PRIMES, Ring};
use graupel_fhe::table::{Row, RowKind, lock_rows, main_rows, small_row};
use graupel_fhe::{Block, Evaluator};
use harness::seed::fixed;
use mldsa::Xof;
use plain::{Field, P, P4};
use rayon::prelude::*;
use std::array::from_fn;
use std::sync::OnceLock;

/// The root of Refine.GraupelFhe.root for each prime of Q.
const ROOTS: [u64; LIMBS] = [184499015, 174522193, 105501982, 209408377, 623238, 196739033];

fn power(x: u64, e: u64, p: u64) -> u64 {
    (0..64).rev().fold(1, |y, bit| if e >> bit & 1 == 1 { y * y % p * x % p } else { y * y % p })
}

fn random(label: &str, count: usize) -> Vec<u8> {
    let mut out = vec![0; count];
    Xof::shake128().with(label.as_bytes()).finish().squeeze(&mut out);
    out
}

/// sha3 64 (hashBytes (label, parts)), on the SHA3-512 that Refine.Mldsa proves.
fn hash(label: &str, parts: &[&[u8]]) -> [u8; 64] {
    let mut input = Vec::new();
    for part in [label.as_bytes()].iter().chain(parts) {
        let bits = (8 * part.len() as u64).to_be_bytes();
        let first = bits.iter().position(|&b| b != 0).unwrap_or(7);
        input.push(8 - first as u8);
        input.extend(&bits[first..]);
        input.extend(*part);
    }
    Xof::sha3_512().with(&input).digest64()
}

/// The hash of Sha.outer.
fn outer(words: &[[Vec<u8>; 2]], bounds: &[u8]) -> [u8; 64] {
    let inner = Vec::from_iter(words.iter().flat_map(|[a, b]| hash("graupel/ciphertext", &[a, b])));
    hash("graupel/ciphertexts", &[&inner, bounds])
}

/// Values of this many bits each, low bit first, filled up to a byte.
fn pack(values: &[u32], bits: usize) -> Vec<u8> {
    let mut out = vec![0; (values.len() * bits).div_ceil(8)];
    for (n, value) in values.iter().enumerate() {
        for (i, byte) in (u64::from(*value) << (n * bits % 8)).to_le_bytes().iter().enumerate() {
            if let Some(place) = out.get_mut(n * bits / 8 + i) {
                *place |= byte;
            }
        }
    }
    out
}

#[test]
fn the_copies_give_the_values_of_lean() {
    let mixed = |n: usize| ((n * n * 40_503 + n * 2_654_435_761 + 12_345) % (1 << 32) / (1 << 16)) as i64;
    let text = |n: usize, first: usize| Vec::from_iter((0..n).map(|k| mixed(first + k) as u8));
    let small = |first: usize| Vec::from_iter((0..2_816).map(|i| mixed(first + i) % 9 - 4));
    let rows = |count: usize, second: usize| -> Vec<[Field; 256]> {
        (0..count).map(|r| from_fn(|a| [0, second].map(|at| mixed(at + 256 * r + a) % P))).collect()
    };
    let slots = plain::slot_values(&Vec::from_iter((0..4 * DEGREE).map(|n| mixed(n) - (1 << 15))));
    let (seed, streams) = (rows(180, 50_000), rows(3_072, 800_000));
    let residue = |(i, r, a)| plain::residue(&seed, &streams, i, r, a);
    let block = plain::attempts(|i, r, a| mixed(15_360 * i + 256 * r + a) % P);
    let c = Vec::from_iter((0..256).map(|i| mixed(9_000 + i) % 3 - 1));
    let gamma = Vec::from_iter((0..128).map(|i| mixed(9_500 + i)));
    let words = [[text(40, 0), text(33, 50)], [vec![], text(300, 100)]];
    let found: [(&str, Vec<i64>); 11] = [
        ("maps", (0..P).flat_map(|phi| [0, 3, 6].map(|i| plain::map(i, phi))).collect()),
        ("slots", [slots[0][0], slots[37][200]].concat()),
        ("residues", [(0, 0, 0), (3, 21, 127), (7, 59, 250)].map(residue).to_vec()),
        (
            "nonces",
            (0..77)
                .map(|n| block[n / 11].nonce[256 * (n % 11) + (37 * (n / 11) + 23 * (n % 11)) % 256])
                .collect(),
        ),
        ("masks", block.iter().flat_map(|a| [a.mask_bits, plain::mask(a.mask_bits)]).collect()),
        ("noise", block.iter().map(|a| a.noise).collect()),
        ("ratio", vec![plain::log_ratio(&small(0), &c, &small(3_000), &gamma)]),
        (
            "opened",
            (0..8)
                .map(|n| plain::opened(mixed(n) << 22, -mixed(n + 8) << 24, mixed(n + 16) % 4_096))
                .collect(),
        ),
        ("windows", (0..1_024).map(|n| plain::window(128 * (n / 32) + 77, n % 32).into()).collect()),
        ("table", hash("graupel/table", &[&text(128, 0)]).map(i64::from).to_vec()),
        ("block", outer(&words, &text(24, 500)).map(i64::from).to_vec()),
    ];
    for (line, (name, values)) in include_str!("../laws/values.txt").lines().zip(found) {
        let written = Vec::from_iter(values.iter().map(i64::to_string)).join(" ");
        assert_eq!(line, format!("{name} {written}"));
    }
    assert_eq!(include_str!("../laws/values.txt").lines().count(), 11);
}

// Loading.

/// A table for an engine with no rows: the seed, and uniform halves c0 of the row on s1 and the three zero rows.
fn short_table(label: &str) -> (Vec<u8>, Vec<Vec<u32>>) {
    let noise = random(label, 32 + 4 * 4 * LIMBS * DEGREE);
    let word = |n: usize| u32::from_le_bytes(noise[32 + 4 * n..][..4].try_into().unwrap());
    // The first values of each limb are the largest and the least.
    let value = |n: usize, p: u32| [p - 1, 0].get(n % DEGREE).copied().unwrap_or(word(n) % p);
    let values = Vec::from_iter((0..4 * LIMBS * DEGREE).map(|n| value(n, PRIMES[n / DEGREE % LIMBS] as u32)));
    (
        [&noise[..32], &pack(&values, 28)].concat(),
        values.chunks(LIMBS * DEGREE).map(<[u32]>::to_vec).collect(),
    )
}

/// Slots: word s of limb i is 2^32 times slotOf i s, here at 40 slots of each limb.
fn in_slots(words: &[u32], coefficients: &[u32]) -> bool {
    let slot = |i: usize, s: usize| {
        let (p, root) = (PRIMES[i], ROOTS[i]);
        let x = power(power(root, 385, p), 2 * u64::from((s as u8).reverse_bits()) + 1, p);
        let z = power(power(root, 28_160, p), 3u64.pow(s as u32 / 2_560), p);
        let u = power(power(root, 17_920, p), 2u64.pow(s as u32 / 256 % 10), p);
        let row = |(t, c): (u32, &[u32])| {
            let odd = power(z, 3u64.pow(t / 10), p) * power(u, 2u64.pow(t % 10), p) % p;
            c.iter().rev().fold(0, |sum, &c| (sum * x + u64::from(c)) % p) * odd % p
        };
        let sum: u64 = (0..).zip(coefficients[DEGREE * i..][..DEGREE].chunks(256)).map(row).sum();
        sum % p * ((1 << 32) % p) % p
    };
    let places = |i: usize| (0..39).map(|n| n * 397).chain([DEGREE - 1]).map(move |s| (i, s));
    words.len() == LIMBS * DEGREE
        && (0..LIMBS).flat_map(places).all(|(i, s)| u64::from(words[DEGREE * i + s]) == slot(i, s))
}

/// Refine.Graupel.Deployment, ring and signing, and zero of the tie on resharing: a loaded table holds the ring of
/// Ring::new, and each of its four small rows holds the half c0 of the bytes and the half c1 of the seed. The ring is
/// compared on each of its calls, on three tables.
#[test]
fn law_deployment_ring_signing_zero() {
    for label in ["a", "b", "c"] {
        let (bytes, rows) = short_table(label);
        let table = Table::load_with(&bytes, |_| Some(())).unwrap();
        let (row, fresh) = (table.signing_row(), Ring::new());
        let c1 = uniform_half(&bytes[..32], &small_row(RowKind::SigningKey, 0));
        assert!(in_slots(&row.c0, &rows[0]) && in_slots(&row.c1, &c1));
        assert!(*fresh.residues(&row.c0, DEGREE) == rows[0] && *fresh.residues(&row.c1, DEGREE) == c1);
        assert!(!in_slots(&row.c0, &rows[1]), "control: another row");
        for (z, zero) in table.zero_rows().iter().enumerate() {
            let c1 = uniform_half(&bytes[..32], &small_row(RowKind::Zero, z));
            assert!(in_slots(&zero.c0, &rows[1 + z]) && in_slots(&zero.c1, &c1));
        }
        let calls = |ring: &Ring| {
            let (small, k) =
                (Vec::from_iter(rows[2].iter().map(|&x| i64::from(x) - (1 << 27))), [3, 5, 7, 11, 13, 17]);
            let (mut x, mut ct) = (ring.mul(&ring.from_residues(&rows[1]), &row.c0), row.clone());
            ring.add(&mut x, &ring.from_integers(&small[..DEGREE]));
            ring.subtract(&mut x, &row.c1);
            ring.scale(&mut x, &k);
            ring.add_constant(&mut ct, 3, 769);
            let ct = ring.times_x(&from_fn(|i| small[i]), &ct);
            let matrix = [Vec::from_iter(small.chunks(256).take(4).map(<[i64]>::to_vec))];
            let lock = ring.lock_coefficients(&x);
            let columns =
                ring.multiply_columns(&ring.multipliers(&matrix, &[1, 2, 3, 4]), std::slice::from_ref(&lock));
            let words = [ring.residues(&x, DEGREE), ring.plain(&x), ring.from_plain(&x), lock];
            let both = ring.combine(&[ct.c0, ct.c1], &[k, ring.scaled(5, 769)]);
            (words, both, [ring.fractions(&x, DEGREE), ring.residue_fractions(&rows[3]), columns])
        };
        assert!(calls(table.ring()) == calls(&fresh));
    }
}

/// The string of the hashes of the pieces of a table.
fn pieces(bytes: &[u8]) -> Vec<u8> {
    bytes.chunks(1 << 20).flat_map(|piece| hash("graupel/table-piece", &[piece])).collect()
}

/// Refine.GraupelReshare.Sha.Step: the hash of a table is SHA3-512 of tableString s for a string s of under 2^61 bytes.
/// Here s has 64 bytes for each 2^20 bytes of the table. Lengths: 0 to 300, and around one to four times 2^20.
#[test]
fn law_step_table() {
    let bytes = random("table", (4 << 20) + 2);
    for length in (0..300).chain((1..5).flat_map(|n| [(n << 20) - 1, n << 20, (n << 20) + 1])) {
        let s = pieces(&bytes[..length]);
        assert_eq!(s.len(), 64 * length.div_ceil(1 << 20));
        assert_eq!(
            graupel::table::table_hash(&bytes[..length]),
            hash("graupel/table", &[&s]),
            "{length} bytes"
        );
    }
}

/// Refine.GraupelReshare.Laws.key_id, loaded: the hash of a loaded table is a function of its bytes, which are the
/// seed and the halves c0. It is the same under each engine that takes the bytes, and reads each part of them.
#[test]
fn law_key_id_loaded() {
    let (mut bytes, _) = short_table("d");
    let tail = bytes.len();
    bytes.extend(random("rest", 1_000));
    let load = |bytes: &[u8], first: usize| {
        let engine =
            |reader: &mut Reader| Some([first, 1_000 - first].map(|count| reader.bytes(count).is_some()));
        *Table::load_with(bytes, engine).unwrap().hash()
    };
    let due = |bytes: &[u8]| hash("graupel/table", &[&pieces(bytes)]);
    assert!(load(&bytes, 0) == due(&bytes) && load(&bytes, 400) == due(&bytes));
    // One bit of the seed, of the second value of each row, and of the engine's part.
    let row = (tail - 32) / 4;
    for at in [0, 31, 36, 36 + row, 36 + 2 * row, 36 + 3 * row, tail, tail + 999] {
        let mut other = bytes.clone();
        other[at] ^= 1;
        assert!(load(&other, 0) == due(&other) && due(&other) != due(&bytes), "byte {at}");
    }
}

/// Refine.GraupelReshare.Laws.dealt_id, handle: the handle of a dealt group key is the hash of its table, in the
/// public values and in each share. Here on five committees with tables for an engine with no rows, and on whole tables.
#[test]
fn law_dealt_id_handle() {
    let holds = |group: &GroupKey, table: &[u8]| {
        group.handle == group.table && group.table == hash("graupel/table", &[&pieces(table)])
    };
    for (n, [t, parties]) in (0..).zip([[2, 2], [2, 3], [3, 128], [67, 100], [128, 128]]) {
        let dealt = deal_with(t, parties, &fixed("handle", n), &mut |_, _| {});
        assert!(holds(&dealt.group, &dealt.table) && dealt.shares.iter().all(|x| *x.group() == dealt.group));
    }
    on_tables(|dealt| assert!(holds(&dealt.group, &dealt.bytes)));
}

/// The reading under which the circuit is right is a Reading, that is one to one. It is the same linear map on each
/// stream, and its matrix modulo 769 has the full rank 512.
#[test]
fn the_reading_is_one_to_one() {
    let units = Vec::from_iter((0..512 * 512).map(|n| u16::from(n / 512 == n % 512)));
    let mut rows = Vec::from_iter(plain::reading(&units).iter().map(|row| row.concat()));
    for column in 0..512 {
        let at = (column..512).find(|&r| rows[r][column] != 0).expect("full rank");
        rows.swap(column, at);
        let (done, rest) = rows.split_at_mut(column + 1);
        let (pivot, over) = (&done[column], power(done[column][column] as u64, 767, 769) as i64);
        for row in rest {
            let k = P - row[column] * over % P;
            row.iter_mut().zip(pivot).for_each(|(x, y)| *x = (*x + k * y) % P);
        }
    }
}

// The circuit.

struct Dealt {
    secrets: Secrets,
    group: GroupKey,
    bytes: Vec<u8>,
    table: Table<Fhe>,
    /// Vectors from the hash, and vectors at the edges of their range, each with its block.
    blocks: [(Vec<u16>, Block); 2],
}

fn dealt(key: u64) -> Dealt {
    let seed = fixed("laws", key);
    let graupel::dealer::Dealt { group, table: bytes, .. } = deal(2, 3, &seed);
    let table = Table::load(&bytes).unwrap();
    let hashed = public_vectors(&fixed("block", key));
    // Outputs 0 and 6 read zeros alone, so all their residues are 0, and a third of the other values are 768.
    let edge = |(n, &x): (usize, &u16)| match (n / (8 * 48 * 512), n % 3) {
        (0 | 6, _) => 0,
        (_, 0) => 768,
        _ => x,
    };
    let edges = Vec::from_iter(hashed.iter().enumerate().map(edge));
    let blocks = [hashed, edges].map(|vectors| {
        let block = table.engine().evaluate(&vectors);
        (vectors, block)
    });
    Dealt { secrets: Secrets::draw(&seed), group, bytes, table, blocks }
}

/// Runs a test on the shared table, and then on each further one.
fn on_tables(test: impl Fn(&Dealt)) {
    static FIRST: OnceLock<Dealt> = OnceLock::new();
    test(FIRST.get_or_init(|| dealt(0)));
    (1..std::env::var("LAW_KEYS").map_or(1, |count| count.parse().unwrap()))
        .for_each(|key| test(&dealt(key)));
}

impl Dealt {
    /// The two blocks, which must pass, each with generate (seedOf sk) of its streams.
    fn passing(&self) -> Vec<(&Block, Vec<plain::Attempt>)> {
        let seed = Vec::from_iter(self.secrets.seed_values.iter().flat_map(|w| plain::slot_values(w)));
        let clear = |vectors: &[u16]| {
            let streams = plain::reading(vectors);
            plain::attempts(|i, r, a| plain::residue(&seed, &streams, i, r, a))
        };
        let passes = |block: &Block| bounds_pass(&self.table.engine().bounds(block));
        assert!(self.blocks.iter().all(|x| passes(&x.1)));
        self.blocks.iter().map(|x| (&x.1, clear(&x.0))).collect()
    }

    fn phase(&self, ct: &Ciphertext) -> Vec<u32> {
        let ring = self.table.ring();
        let mut phase = ring.mul(&ct.c1, &ring.from_integers(&self.secrets.opening));
        ring.add(&mut phase, &ct.c0);
        ring.residues(&phase, DEGREE).to_vec()
    }
}

/// A value modulo Q.
type Residues = [u64; LIMBS];

fn at(limbs: &[u32], k: usize) -> Residues {
    from_fn(|i| limbs[limbs.len() / LIMBS * i + k].into())
}

fn of(x: i128) -> Residues {
    PRIMES.map(|p| x.rem_euclid(p.into()) as u64)
}

fn less(x: Residues, y: Residues) -> Residues {
    from_fn(|i| (x[i] + PRIMES[i] - y[i]) % PRIMES[i])
}

/// The integer below 2^110 in size with these residues, if there is one.
fn short(x: Residues) -> Option<i128> {
    static OVER: OnceLock<[u64; 4]> = OnceLock::new();
    let below = |i: usize| PRIMES[..i].iter().map(|&p| i128::from(p)).product::<i128>();
    let over = OVER.get_or_init(|| from_fn(|i| power(of(below(i))[i], PRIMES[i] - 2, PRIMES[i])));
    let mut value = 0;
    for i in 0..4 {
        let p = PRIMES[i];
        value += below(i) * i128::from((x[i] + p - (value % i128::from(p)) as u64) * over[i] % p);
    }
    let value = if 2 * value > below(4) { value - below(4) } else { value };
    (of(value) == x).then_some(value)
}

fn q() -> f64 {
    PRIMES.iter().map(|&p| p as f64).product()
}

/// The e with x / Q = r / m + e modulo 1, or infinity if none is small: m x = r Q + d, and e = d / (m Q).
fn error(x: Residues, r: i64, m: i64) -> f64 {
    let d = short(from_fn(|i| x[i] * (m as u64 % PRIMES[i]) % PRIMES[i]));
    let q_low = PRIMES.iter().fold(1, |q, &p| q * i128::from(p) % i128::from(m));
    d.filter(|d| (i128::from(r) * q_low + d) % i128::from(m) == 0)
        .map_or(f64::INFINITY, |d| d as f64 / m as f64 / q())
}

/// HoldsConstant: for the phase y = v + junk + e, the distance from v / Q to r / m, and the norm of e / Q over the
/// embeddings. The unit is the sum of the 60 rows' basis, so v and the junk are one value on all rows. On this basis
/// the squared norm is 256 times the form (7 I - J)(11 I - J), where J has all entries 1.
fn constant(y: &[u32], r: i64, m: i64) -> [f64; 2] {
    let column = |i: usize| {
        let values: [Residues; 60] = from_fn(|t| at(y, 256 * t + i));
        let mut common = [0; LIMBS];
        if i.is_multiple_of(16) {
            let sum = values.iter().map(|&x| short(less(x, values[0]))).sum::<Option<i128>>()?;
            common = less(values[0], of(-sum / 60));
        }
        let e = values.iter().map(|&x| Some(short(less(x, common))? as f64)).collect::<Option<Vec<_>>>()?;
        let squares = |sums: Vec<f64>| sums.iter().map(|x| x * x).sum::<f64>();
        let by_seven = squares((0..10).map(|b| e.iter().skip(b).step_by(10).sum()).collect());
        let by_eleven = squares(e.chunks(10).map(|row| row.iter().sum()).collect());
        let all = e.iter().sum::<f64>().powi(2);
        Some((common, 77.0 * squares(e) - 11.0 * by_seven - 7.0 * by_eleven + all))
    };
    let Some(columns) = (0..256).into_par_iter().map(column).collect::<Option<Vec<_>>>() else {
        return [f64::INFINITY; 2];
    };
    [error(columns[0].0, r, m).abs(), (256.0 * columns.iter().map(|x| x.1).sum::<f64>()).sqrt() / q()]
}

/// Graupel.Evaluator.Right, nonce: on a block that passes, the read-out of the phases holds the scaled nonce of each
/// attempt within 2^-121.5 in norm. NonceReader::shares on the whole key is that read-out (GraupelFhe.refines).
#[test]
fn law_right_nonce() {
    on_tables(|dealt| {
        let key = dealt.table.ring().from_integers(&dealt.secrets.opening);
        let mut most = f64::NEG_INFINITY;
        for (block, clear) in dealt.passing() {
            let read = dealt.table.engine().evaluator().nonce_shares(block, &key, true);
            for (k, clear) in clear.iter().enumerate() {
                let scaled = |n: usize| clear.nonce[n] * if n < 1_280 { 197_256 } else { 32_876 };
                let norm = |shift: i64| {
                    let squares =
                        (0..2_816).map(|n| error(at(&read, 2_816 * k + n), scaled(n) + shift, P4).powi(2));
                    squares.sum::<f64>().sqrt().log2()
                };
                most = most.max(norm(0));
                assert!(norm(0) <= -121.5, "attempt {k}");
                assert!(norm(1) > -121.5, "control: another nonce");
            }
        }
        println!("log2 of the largest error of a nonce (cap -121.5): {most:.2}");
    });
}

/// Graupel.Evaluator.Right, test: on a block that passes, the statistic holds v / P^4 at a good challenge, and the
/// reject bit holds (1 - b) / P at each of the 32 ranges, within the caps. Three good challenges for each attempt.
#[test]
fn law_right_test() {
    on_tables(|dealt| {
        let (engine, secrets) = (dealt.table.engine(), &dealt.secrets);
        let challenge = |n: u64| mldsa::sample::sample_in_ball(&fixed::<48>("challenge", n), 49);
        let mut good = (0..)
            .map(|n| challenge(n).map(|c| mldsa::ring::centre(c) as i64))
            .filter(graupel::pick::admissible);
        let mut most = [0f64; 4];
        for (block, clear) in dealt.passing() {
            let mut block = block.clone();
            for (k, clear) in clear.iter().enumerate() {
                let attempt = engine.attempt(&mut block, k);
                for c in good.by_ref().take(3) {
                    let phase = dealt.phase(&engine.statistic(&attempt, &c, &plain::autocorrelation(&c)));
                    let v = plain::value(clear, &c, &secrets.signing, &secrets.gamma);
                    let found = constant(&phase, v, P4);
                    assert!(found[0] <= (-101.49f64).exp2() - 1.0 / q(), "value of attempt {k}");
                    assert!(found[1] <= (-118.55f64).exp2(), "error of the value of attempt {k}");
                    assert!(constant(&phase, v + 1, P4)[0] > 1.0, "control: another value");
                    (most[0], most[1]) = (most[0].max(found[0]), most[1].max(found[1]));
                }
                for g in 0..32 {
                    let refused = from_fn(|cell| !plain::window(128 * cell as i64, g));
                    let phase = dealt.phase(&engine.reject_bit(&attempt, &refused));
                    let found = constant(&phase, (!plain::window(clear.mask_bits, g)).into(), P);
                    assert!(found[0] <= 24.0 * (-123f64).exp2(), "bit of attempt {k} at range {g}");
                    assert!(found[1] <= (-123.9f64).exp2(), "error of the bit of attempt {k} at range {g}");
                    (most[2], most[3]) = (most[2].max(found[0]), most[3].max(found[1]));
                }
            }
        }
        let most = most.map(f64::log2);
        println!(
            "the same for v, its error, the bit, its error (caps -101.49, -118.55, -118.42, -123.9): {most:.2?}"
        );
    });
}

/// Graupel.Luck.Passing, seldom: the block of hashed vectors passes, and each of its bounds stays a third of a bit
/// under its cap. This bounds no chance. calc/graupel/rates.out counts the refusals of many blocks.
#[test]
fn law_passing_seldom() {
    on_tables(|dealt| {
        let block = &dealt.blocks[0].1;
        assert!(bounds_pass(&dealt.table.engine().bounds(block)));
        let mut most = [f64::NEG_INFINITY; 4];
        for bounds in block.bounds() {
            let nonce = bounds[3..].iter().map(|b| b * b).sum::<f64>().sqrt();
            let found = [bounds[0], bounds[1], bounds[2], nonce].map(f64::log2);
            most = from_fn(|i| most[i].max(found[i]));
            assert!(
                found.iter().zip([-104.3, -120.5, -123.0, -121.5]).all(|(found, cap)| found + 0.33 < cap)
            );
        }
        println!("log2 of the largest bounds (caps -104.3, -120.5, -123.0, -121.5): {most:.2?}");
    });
}

fn words(evaluator: &Evaluator, block: &Block) -> Vec<Vec<u32>> {
    let mut all = Vec::new();
    for nonce in [true, false] {
        evaluator.words(block, nonce, &mut |words| all.push(words.to_vec()));
    }
    all
}

/// Refine.Graupel.Laws.readsRows, rows: an evaluator that is loaded from the same rows, with no seed, key or hash of
/// the table, on another count of threads and after other work, gives the same bounds and words.
#[test]
fn law_reads_rows() {
    on_tables(|dealt| {
        let mut rows = Vec::new();
        let mut read = |reader: &mut Reader, row: &Row| reader.row(row).map(|halves| rows.push(halves));
        let all = |reader: &mut Reader| {
            lock_rows().iter().chain(&main_rows()).try_for_each(|row| read(reader, row))
        };
        Table::load_with(&dealt.bytes, all).unwrap();
        let mut rows = rows.into_iter().skip(lock_rows().len());
        let pool = rayon::ThreadPoolBuilder::new().num_threads(rayon::current_num_threads() + 1);
        let (vectors, first) = &dealt.blocks[0];
        pool.build().unwrap().install(|| {
            let other = Evaluator::load(&mut |_| rows.next()).unwrap();
            let block = other.evaluate(vectors);
            let bits = |block: &Block| block.bounds().map(|bounds| bounds.map(f64::to_bits));
            assert!(bits(&block) == bits(first));
            assert!(words(&other, &block) == words(dealt.table.engine().evaluator(), first));
        });
    });
}

/// Refine.Graupel.Sha.Blocks, digest and short: the digest of a block is the hash of outer on the packed halves of
/// its 137 ciphertexts and on its bounds, all far below the caps on lengths.
#[test]
fn law_blocks_digest_short() {
    on_tables(|dealt| {
        let engine = dealt.table.engine();
        for (_, block) in &dealt.blocks {
            let halves = |ct: &Vec<u32>| from_fn(|h| pack(&ct[h * LIMBS * DEGREE..][..LIMBS * DEGREE], 28));
            let (words, bounds) = (words(engine.evaluator(), block), engine.bounds(block));
            assert!(words.len() == 137 && words.iter().all(|ct| ct.len() == 2 * LIMBS * DEGREE));
            let due =
                Vec::from_iter(block.bounds().as_flattened().iter().flat_map(|x| x.to_bits().to_le_bytes()));
            assert!(bounds == due && bounds.len() == 784);
            assert_eq!(engine.digest(block), outer(&Vec::from_iter(words.iter().map(halves)), &bounds));
        }
    });
}

/// Refine.Graupel.Sha.Blocks, fixes: the words are below their primes, and they give back each ciphertext that a
/// block holds: the nonce ciphertexts by HoldsNonces, and the others as the calls read them on unit vectors.
#[test]
fn law_blocks_fixes() {
    on_tables(|dealt| {
        let (evaluator, ring) = (dealt.table.engine().evaluator(), dealt.table.ring());
        let size = LIMBS * DEGREE;
        for (_, block) in &dealt.blocks {
            let words = words(evaluator, block);
            let reduced = |(n, &x): (usize, &u32)| u64::from(x) < PRIMES[n / DEGREE % LIMBS];
            assert!(words.iter().all(|ct| ct.iter().enumerate().all(reduced)));
            for (n, held) in block.nonces().chunks(DEGREE).enumerate() {
                let (ct, half, i, a) = (n / 48, n / 24 % 2, n / 4 % 6, n % 4);
                let (p, mut sum) = (PRIMES[i], vec![0; DEGREE]);
                for b in 0..4 {
                    let factor = power(power(ROOTS[i], 39_424, p), 1 << (a + b), p);
                    let slots = ring.from_residues(&words[4 * ct + b][half * size..][..size]);
                    sum.iter_mut()
                        .zip(&slots[DEGREE * i..])
                        .for_each(|(s, &x)| *s = (*s + factor * u64::from(x)) % p);
                }
                assert!(sum.iter().zip(held).all(|(&s, &x)| s == u64::from(x)), "limb {n} of the nonces");
            }
            // The words leave out the factor 2^32 of slots.
            let same = |ct: [&[u32]; 2], words: &[u32]| {
                let due = |(n, &x): (usize, &u32)| ((u64::from(x) << 32) % PRIMES[n / DEGREE % LIMBS]) as u32;
                words.iter().enumerate().map(due).eq(ct.concat())
            };
            let mut block = block.clone();
            for k in 0..7 {
                let attempt = block.take(k).unwrap();
                let head = evaluator.statistic(&attempt, &[0; 256], &[0; 128]);
                for j in 0..16 {
                    let (mut c0, mut c1) = (head.c0.clone(), head.c1.clone());
                    let unit = evaluator.statistic(&attempt, &from_fn(|i| i64::from(i == j)), &[0; 128]);
                    ring.subtract(&mut c0, &unit.c0);
                    ring.subtract(&mut c1, &unit.c1);
                    assert!(same([&c0, &c1], &words[8 + 16 * k + j]), "strand {j} of attempt {k}");
                    if k == 0 {
                        let cell = evaluator.reject_bit(&attempt, &from_fn(|i| i == j));
                        assert!(same([&cell.c0, &cell.c1], &words[120 + j]), "strand {j} of the cells");
                    }
                }
                assert!(k > 0 || same([&head.c0, &head.c1], &words[136]));
            }
        }
    });
}

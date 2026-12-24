//! Streams whose 23 bits are reduced modulo q. Values below 2^23 - q then come twice as often. The batches run on
//! members at 3 of 4, and all messages are true. The coordinator reads them, and party 4 is corrupt and only reads.
use attacks_gyre::algebra::{eliminate, inverse};
use attacks_gyre::bounds::{Fact, Sparse, solve};
use attacks_gyre::check::CHECK_VALUES;
use attacks_gyre::circuit::{Attempt, N1, SLOTS, attempt_values};
use attacks_gyre::deal::{PARCEL_HEAD, receive};
use attacks_gyre::desk::{Batch, Side, values};
use attacks_gyre::field::{is_non_residue, pow, roots};
use attacks_gyre::finish::RESPONSE_VALUES;
use attacks_gyre::ideal::Judge;
use attacks_gyre::outcome::{dropped, spread};
use attacks_gyre::switch::Switch;
use attacks_gyre::transport::{SEAL_BYTES, unseal_link};
use attacks_gyre::wire::digest_at;
use attacks_gyre::world::{Record, World};
use attacks_gyre::{Form, Kind, Sharing};
use mldsa::Q;
use mldsa::ring::{add, from_signed, mul, sub};

const ATTEMPTS: usize = 16;

/// Three bits of a coefficient of xi, which one row of the tape gives. For each of their eight values it counts the
/// hidden values of streams that would lie below 2^23 - q.
struct Row {
    place: u16,
    psi: u32,
    from: u8,
    small: [u8; 8],
}

impl Row {
    fn bits(&self, product: i32) -> usize {
        (sub(self.psi, from_signed(8 * product)) >> self.from & 7) as usize
    }
}

struct Seen<'a>(&'a Sparse, &'a Row);

impl Fact for Seen<'_> {
    fn at(&self) -> (&Sparse, usize) {
        (self.0, self.1.place as usize % 256)
    }

    fn weight(&self, product: i32) -> f64 {
        (1 << self.1.small[self.1.bits(product)]) as f64
    }
}

fn keyed() -> (World, Record, Sharing) {
    World::keyed(3, 4, 1, &[4], "reduction")
}

/// One batch. A row has three values whose squares open, so eight choices of signs are left. Each choice fixes the
/// lines of the three honest dealers through the points of party 4, and so the six streams between honest parties.
fn batch(number: u64) -> Vec<(Sparse, Vec<Row>)> {
    let (mut world, record, sharing) = keyed();
    world.lane(number + 1);
    let task = record.task(Kind::Sign, Some(&sharing), ATTEMPTS, 8);
    let mut processes = world.join_all(&record, &task);
    let batch = Batch::start(&mut world, &task, &mut processes).unwrap();
    let (own, link) = (batch.dealt(4, &world.inside(&mut processes[3]).seed, 0), world.own(&record, 4).1);
    let point = |i: u32| {
        let parcel = batch.parcel(i, 4);
        let key =
            unseal_link(&batch.shape, i, 4, &link, &parcel[..SEAL_BYTES], &digest_at(parcel, SEAL_BYTES));
        let header = &batch.header(i)[..batch.shape.header_len()];
        receive(&batch.shape, i, 4, header, parcel, &key.unwrap()).unwrap()
    };
    // Value g of a row is the sum of i^g a_i, so a_1 to a_3 are linear in the three values less 4^g a_4.
    let row =
        |g: u32| [1, 2, 3].map(|i| pow(i, g)).into_iter().chain([0, 1, 2].map(|k| (k == g) as u32)).collect();
    let mut back: Vec<Vec<u32>> = (0..3).map(row).collect();
    eliminate(&mut back, 3);
    // The stream from i to l is a_i (1 - l/4) + p_i l/4 less the item, for the point p_i of party 4.
    let mut streams = Vec::new();
    for (i, l) in [(1, 2), (1, 3), (2, 1), (2, 3), (3, 1), (3, 2)] {
        let (near, parcel, p) = (mul(l, inverse(4)), batch.parcel(i, l), point(i));
        let weights = [0, 1, 2].map(|g| mul(sub(1, near), back[i as usize - 1][3 + g]));
        let fourth = (0..3).fold(0, |sum, g| add(sum, mul(weights[g], pow(4, g as u32))));
        let item = if parcel.len() > PARCEL_HEAD { values(parcel, PARCEL_HEAD) } else { vec![0; own.len()] };
        let known: Vec<_> =
            (0..own.len()).map(|t| sub(mul(near, p.0[t]), add(mul(fourth, own[t]), item[t]))).collect();
        streams.push((weights, known));
    }

    let mut side = Side::test(&mut world, &batch, &[1, 2, 3, 4], &[1, 2, 3], processes);
    assert_eq!(side.lock(&mut world), 4);
    let (mut challenges, mut responses, mut signed) = (Vec::new(), Vec::new(), true);
    while side.first < side.d.len() {
        let shown =
            if signed { side.sign(&mut world, b"", b"approved") } else { side.finish(&mut world) }.unwrap();
        signed = shown.mask.is_some();
        challenges.extend(shown.challenges.iter().map(|challenge| Sparse::of(&challenge.c)));
        responses.extend(shown.responses);
    }
    // A void attempt or a zero among the squares moves the places, so that batch or attempt gives no row. It still counts.
    let mut out = Vec::new();
    for a in (0..ATTEMPTS).filter(|_| side.d.len() == ATTEMPTS) {
        let squares = &side.sums[0][a * Attempt::opens(Form::Short, 0)..][..23 * SLOTS];
        let kept = (0..SLOTS).filter(|&s| is_non_residue(side.sums[2][a * SLOTS + s]));
        let (base, mut rows) = (CHECK_VALUES + a * attempt_values(Form::Short), Vec::new());
        for (place, slot) in kept.take(N1).enumerate().filter(|_| !squares.contains(&0)) {
            // psi fixes bits 0 to 2 of xi, and 8 c s1 rarely changes a bit above 15.
            let root = roots(&squares[23 * slot..], 16);
            for from in (1..14).filter(|from| (base + 23 * slot + from) % 3 == 0) {
                let mut small = [0; 8];
                for (weights, known) in &streams {
                    let terms = [0, 1, 2].map(|g| mul(weights[g], root[from + g]));
                    for (bits, count) in small.iter_mut().enumerate() {
                        let signed = |v, g: usize| {
                            if bits >> g & 1 == 1 { add(v, terms[g]) } else { sub(v, terms[g]) }
                        };
                        *count +=
                            ((0..3).fold(known[(base + 23 * slot + from) / 3], signed) < (1 << 23) - Q) as u8;
                    }
                }
                if small != [0; 8] {
                    let psi = responses[a * RESPONSE_VALUES + place];
                    rows.push(Row { place: place as u16, psi, from: from as u8, small });
                }
            }
        }
        out.push((challenges[a], rows));
    }
    out
}

/// How often the one choice with a small value is the true one. With exact draws it is one row in eight, and with
/// reduced ones two in nine.
fn guesses() -> String {
    let (world, record, sharing) = keyed();
    let judge = Judge::of(&world, &record, &sharing.key);
    let seen = spread(2, batch);
    let count = |batches: &[Vec<(Sparse, Vec<Row>)>]| {
        let single = |row: &&Row| row.small.iter().sum::<u8>() == 1;
        let rows = || {
            batches.iter().flatten().flat_map(|(c, rows)| rows.iter().filter(single).map(move |row| (c, row)))
        };
        let product = |c, row: &Row| judge.product(c, row.place as usize / 256, row.place as usize % 256);
        (rows().filter(|&(c, row)| row.small[row.bits(product(c, row))] == 1).count(), rows().count())
    };
    let (half, all) = (count(&seen[..1]), count(&seen));
    let verdict = if 6 * all.0 > all.1 { "leak" } else { "chance" };
    world.outcome(&format!(
        "{verdict}: {} of {} rows right in one batch, {} of {} in two",
        half.0, half.1, all.0, all.1
    ))
}

/// The key from the first batches of a run, at each of these counts, the largest first.
fn recovery(counts: &[u64]) -> String {
    let (world, record, sharing) = keyed();
    let seen = spread(counts[0], batch);
    let at = |&count: &u64| {
        let attempts = || seen[..count as usize].iter().flatten();
        let of = |i| {
            attempts().flat_map(move |(c, rows)| {
                rows.iter().filter(move |row| row.place / 256 == i).map(move |row| Seen(c, row))
            })
        };
        let guess = spread(5, |i| solve(&of(i as u16).collect::<Vec<_>>())).concat();
        let s1: Vec<_> = guess.into_iter().map(from_signed).collect();
        let (verdict, wrong) = (world.judge(&sharing.key, &s1), world.wrong(&record, &s1));
        format!("{verdict} from {} attempts, {wrong} wrong", count as usize * ATTEMPTS)
    };
    counts.iter().map(at).collect::<Vec<_>>().join("; ")
}

#[test]
fn reduced_streams_show_bits_of_the_nonce() {
    dropped("reduction", "reduction, bits", &[Switch::Reduction], "leak", guesses);
}

#[test]
#[ignore = "minutes"]
fn reduced_streams_give_the_key() {
    dropped("reduction", "reduction, key", &[Switch::Reduction], "forgery", || recovery(&[80, 64]));
}

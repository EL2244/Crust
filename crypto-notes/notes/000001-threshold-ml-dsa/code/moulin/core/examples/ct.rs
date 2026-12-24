//! Most calls that a party makes on secrets, each on secret inputs, for ct.sh. The demo does not serve there, since it
//! holds all values in the clear.
use std::hint::black_box;

use harness::seed::fixed;
use moulin_core::dist::BLOCK;
use moulin_core::field::{F3, F4, F8, Fp, Fq, Scalar, weigh};
use moulin_core::fips::{Challenge, LEN_L, Matrix, inverse_ntt, ntt};
use moulin_core::gauss::key::DrawKey;
use moulin_core::gauss::scan::SmallScan;
use moulin_core::hash::{
    Four, Stream, draws_into, encode, g, g_under, hash, hash_encoded, prf, prf_owned, seeded, spans_as,
};
use moulin_core::pack::{Vector, fits, read_into, write_values};
use moulin_core::params::PARAM_SETS;
use moulin_core::pick::{OffsetTable, scores};
use moulin_core::shamir::{Fit, symbols};
use moulin_core::{gauss, hadamard, lift};

fn stream(number: u64) -> Stream {
    seeded(&fixed::<64>("ct", 0), &fixed::<64>("ct hedge", 0), number)
}

fn values<F: Scalar>(number: u64, count: usize) -> Vec<F> {
    let mut stream = stream(number);
    (0..count).map(|_| stream.value()).collect()
}

fn zero_shares<F: Scalar>() {
    let mut into = values::<F>(1, 600);
    draws_into((2..5).map(stream).collect(), 300, &mut into, &[0, 300, 0], &[true, false, false]);
    black_box(into);
}

fn fields<F: Scalar>() {
    let (a, b) = (values::<F>(5, 64), values::<F>(6, 64));
    let mixed: Vec<F> = a.iter().zip(&b).map(|(&a, &b)| -(a * b + a - b)).collect();
    black_box((mixed, F::dot(&a, &b), a[0].inv(), F::reduce(a[1].value() << 8)));
}

fn extensions() {
    let (a, q) = (values::<Fp>(7, 40), values::<Fq>(8, 40));
    let (x, y) = (F3::at(&a, 0), F3::at(&a, 1));
    let (u, v) = (F4::at(&a, 2), F4::at(&a, 3));
    let w = F8(core::array::from_fn(|i| q[i]));
    black_box((
        -(x * y + x - y).scale(a[0]),
        (u * v + u - v).scale(a[1]),
        u.under(&v.matrix()),
        w * w + w - w,
    ));
    black_box((weigh(x, &a, &a), weigh(u, &a, &a), weigh(w, &q, &q), a[2].centred()));
}

fn bytes<F: Scalar>() {
    let (written, mut read) = (write_values(&values::<F>(9, 101)), Vec::new());
    assert!(fits(&[Vector::of::<F>(101)], &written));
    read_into::<F>(&written, &mut read);
    let wide: Vec<u128> = read.iter().map(|x| (x.value() as u128) << 50).collect();
    let (vector, mut out) = (Vector::integers(wide.len(), 100), Vec::new());
    vector.write_wide(&mut out, &wide);
    black_box(vector.read_wide(&out));
    let words: Vec<u64> = read.iter().map(|x| x.value()).collect();
    let (vector, mut out) = (Vector::integers(words.len(), 47), Vec::new());
    vector.write_words(&mut out, &words);
    black_box(vector.read_words(&out));
}

fn sharing<F: Scalar>() {
    let parties = [1, 2, 3, 5, 8];
    let rows = symbols(&values::<F>(10, 90), &parties, 2);
    assert!(Fit::at_zero(&parties, 2).open(&rows).is_some());
    assert!(Fit::coefficients(&parties, 2).open(&rows).is_some());
    assert!(Fit::at_zero(&parties, 1).open(&rows).is_none());
}

fn main() {
    let key = fixed::<32>("ct key", 0);
    let joined = encode(&[&key, b"part"]);
    assert!(spans_as(&joined, &[32, 4]).is_some());
    black_box((
        hash("ct", &[&key]),
        prf(&key, "ct", &[b"x"]).bytes::<200>(),
        prf_owned(&key, "ct", &[key.to_vec()]).bytes::<200>(),
        g_under(&key, "ct", &[]).bytes::<8>(),
        g("ct", &[&key]).bytes::<8>(),
        hash_encoded("ct", &joined),
    ));
    black_box(stream(11).draw::<3>(1_048_573, 20));
    zero_shares::<Fp>();
    zero_shares::<Fq>();
    fields::<Fp>();
    fields::<Fq>();
    extensions();
    bytes::<Fp>();
    bytes::<Fq>();
    sharing::<Fp>();
    sharing::<Fq>();

    let draws = DrawKey::fresh(stream(12));
    assert!(!draws.empty());
    let four = |number| [0, 1, 2, 3].map(|j| gauss::stream(&draws, "ct", number, j));
    let dither = gauss::sample(four(0), PARAM_SETS[0].dithers[0], LEN_L);
    black_box(gauss::wide(&draws, "ct", 2, PARAM_SETS[1].dithers[1], 9));
    black_box(SmallScan::new(Four::new(four(3))).next());

    let mut entries: Vec<i64> = values::<Fq>(14, BLOCK).iter().map(|x| (x.value() & 255) as i64).collect();
    hadamard::mix(&mut entries);
    black_box(entries);
    let mut x = values::<Fp>(13, BLOCK);
    hadamard::on_blocks(&mut x);
    moulin_core::ntt::forward_each(&mut x);
    moulin_core::ntt::inverse_each(&mut x);
    let mut y: Vec<Fq> = x.iter().zip(dither.iter()).map(|(&x, &e)| lift::round_to_q(x, e.into())).collect();
    let matrix = Matrix::expand(&[7; 32]);
    let phases: Vec<u16> = matrix.times(&y).iter().map(|&w| lift::phase(w)).collect();
    black_box(scores(&OffsetTable::new(&matrix), 122, &phases));
    black_box((phases, Challenge::sample(&[9; 48]).times(&y)));
    ntt(&mut y[..256]);
    inverse_ntt(&mut y[..256]);
    black_box(y);
    println!("all calls ran");
}

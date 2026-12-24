//! Vectors of samples, counters, tags, keys and the store.
use glaze_lasting_samples::deal;
use glaze_lasting_samples::draws::Draws;
use glaze_lasting_samples::inner::{Label, Use, Vectors as Public, inner};
use glaze_lasting_samples::params::{COLUMNS, ERROR, Form};
use glaze_lasting_samples::samples::{self, Table};
use glaze_lasting_samples::wide::Modulus;
use glaze_lasting_samples::zq::Zq;
use harness::vectors::Vectors;
use moulin_core::field::Fp;

fn packed<M: Modulus>(x: &[M]) -> Vec<u8> {
    let mut out = Vec::new();
    M::pack(x, &mut out);
    out
}

fn digits() -> Vec<i32> {
    (0..COLUMNS as i32).map(|c| 107 * c - 1024).collect()
}

fn on<M: Modulus>(v: &mut Vectors, p: &str) -> [Table<M>; 2] {
    let own = Vec::from_iter((0..512).map(|x| x % 41 - 20));
    let long = Vec::from_iter((0..COLUMNS as i64 * 512).map(|x| (x * x % 4_000_037 - 2_000_000) as i32));
    let keys = Vec::from_iter((0..long.len()).map(|x| digits()[x / 512] * own[x % 512] - long[x]));
    let public =
        Public::new(&Label { setup: [1; 64], prover: 3, run: [2; 64], using: Use::Upload }, 2, 240, 60);
    let power = |i: usize| (0..100 + i).fold(M::small(1), |x, _| x * M::small(7));
    let (parts, values, d) =
        ([public.all()], Vec::from_iter((0..60).map(power)), Draws::new(&[3; 64], &[2; 64]));
    let sent = samples::commit(&inner(&public, &parts, &own), &values, &d.chain("er", 0, ERROR, 60));
    let (counters, tags) = samples::tags::<M>(&long, &public, &parts, &sent.rests, &d, "dt", 5);
    let keys = samples::keys::<M>(&digits(), &keys, &public, &parts, &sent.samples, &counters);
    let (mut top, mut unary) = (Vec::new(), Vec::new());
    samples::pack::<M>(&sent.samples, &mut top);
    counters.write(&mut unary);
    let lanes = [values.clone(), Vec::from_iter((60..120).map(power))];
    let opened = [M::dot(&lanes[0], &values), M::dot(&lanes[1], &values)];
    v.bytes(&format!("samples, {p}"), &top);
    v.bytes(&format!("counters, {p}"), &unary);
    v.digest(&format!("tags, {p}"), &packed(&tags.data));
    v.digest(&format!("keys, {p}"), &packed(&keys.data));
    v.digest(&format!("sums, {p}"), &packed(&keys.expected(&lanes, &digits(), &opened)));
    v.bytes(&format!("hash, {p}"), &samples::hash(&[4; 64], 3, 5, &unary, &packed(&tags.sums(&lanes))));
    [tags, keys]
}

#[test]
fn vectors() {
    let head = "glaze-lasting-samples, sections 3 and 4. Set-up sid = 64 bytes 01, run sid = 64 bytes 02, prover 3, verifier \
                5, use upload, rank 2, places 240 to 299. os_x = x mod 41 - 20, lt_x = x^2 mod 4000037 - 2000000 over \
                all columns in a row, digit c = 107 c - 1024, value i = 7^(100 + i). Draws on 64 bytes 03, named er \
                (number 0) and dt. Lane 0 weighs by the values and lane 1 by 7^(160 + i). The hash is on 64 bytes 04, \
                the counters and the sums. Stores are dealt (src/deal.rs) at 3 of 4, in the form 254, 1, 1, 6, 5.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/samples.txt"), head);
    let [tags, keys] = on::<Fp>(&mut v, "P").map(|t| samples::join_k(&t));
    let flat = |x: &[glaze_lasting_samples::field::K]| packed(&Vec::from_iter(x.iter().flat_map(|k| k.0)));
    v.bytes("joined digit, K", &flat(&[samples::digit_k(&digits())]));
    v.digest("joined tags, K", &flat(&tags));
    v.digest("joined keys, K", &flat(&keys));
    v.bytes("product of joined tag 0 and joined key 1", &flat(&[tags[0] * keys[1]]));
    let [tags, keys] = on::<Zq>(&mut v, "Q").map(|t| samples::join_q(&t));
    v.bytes("joined digit, Q", &packed(&[samples::digit_q(&digits())]));
    v.digest("joined tags, Q", &packed(&tags));
    v.digest("joined keys, Q", &packed(&keys));
    let members = deal::members(3, 4, &[1; 32]);
    let (store, marks) = deal::stores(Form::small(1, 1, [6, 5]), &members, &[2; 32]).0.remove(1).write();
    v.bytes("head of the store of party 1", &store[..200]);
    v.digest("the store", &store);
    v.bytes("its empty list of marks", &marks);
    v.finish();
}

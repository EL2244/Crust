//! Times of this crate beside three public crates, and of the parts that protocols call most.
use fips204::traits::{KeyGen, SerDes, Signer};
use harness::{Row, Setting, seed, stock};
use mldsa::{MAX_K, MAX_L, PublicKey, Set, SigningKey, Xof, encode, keccak, ring, sample};
use std::hint::black_box;

/// A call that signs 256 new messages each time, so that the time is a mean over the number of attempts.
fn counting(mut sign: impl FnMut(&[u8])) -> impl FnMut() {
    let mut next = 0u32;
    move || {
        for _ in 0..256 {
            sign(&next.to_le_bytes());
            next += 1;
        }
    }
}

fn per_message(mut row: Row) -> Row {
    (row.value, row.low, row.high, row.runs) =
        (row.value / 256.0, row.low / 256.0, row.high / 256.0, row.runs * 256);
    row
}

fn scheme(set: Set, name: usize) {
    let of = |library: &str| Setting::new(1, 1, 0).with("set", name).with_text("library", library);
    let seed = seed::fixed("mldsa/bench", 0);
    let (mut pk, mut sk, mut sig) = (vec![0; set.pk_len()], vec![0; set.sk_len()], vec![0; set.sig_len()]);
    let ours = of("mldsa");
    Row::time("mldsa", &ours, "cpu-keygen", || mldsa::keygen(set, &seed, &mut pk, &mut sk)).print();
    let key = SigningKey::expand(set, &sk).unwrap();
    let sign = counting(|m| assert!(key.sign(b"", m, &[0; 32], &mut sig)));
    per_message(Row::time("mldsa", &ours, "cpu-party", sign)).print();
    assert!(key.sign(b"", b"m", &[0; 32], &mut sig));
    stock::assert_verifies(&pk, b"", b"m", &sig);
    Row::time("mldsa", &ours, "verify-time", || assert!(mldsa::verify(set, &pk, b"", b"m", &sig))).print();
    let public = PublicKey::expand(set, &pk).unwrap();
    let kept = ours.clone().with_text("key", "expanded");
    Row::time("mldsa", &kept, "verify-time", || assert!(public.verify(b"", b"m", &sig))).print();
    let (mut z, mut h, mut w1) = ([[0; 256]; MAX_L], [[false; 256]; MAX_K], [[0; 256]; MAX_K]);
    assert!(encode::sig_decode(set, &sig, &mut z, &mut h));
    public.recompute(&sig, &z, &h, &mut w1);
    let mut again = sig.clone();
    Row::time("mldsa", &kept, "assemble-time", || assert!(public.assemble(&sig, &z, &w1, &mut again)))
        .print();

    Row::time("mldsa", &of("fips204"), "verify-time", || assert!(stock::fips204(&pk, b"", b"m", &sig)))
        .print();
    Row::time("mldsa", &of("ml-dsa"), "verify-time", || assert!(stock::ml_dsa(&pk, b"", b"m", &sig))).print();
    Row::time("mldsa", &of("aws-lc-rs"), "verify-time", || assert!(stock::aws_lc(&pk, b"m", &sig))).print();
    if set == Set::MlDsa65 {
        use fips204::ml_dsa_65::KG;
        Row::time("mldsa", &of("fips204"), "cpu-keygen", || KG::keygen_from_seed(&seed).0.into_bytes())
            .print();
        let theirs = KG::keygen_from_seed(&seed).1;
        let sign = counting(|m| assert!(black_box(theirs.try_sign_with_seed(&[0; 32], m, b"")).is_ok()));
        per_message(Row::time("mldsa", &of("fips204"), "cpu-party", sign)).print();
        let theirs = stock::Signer::from_seed(stock::Set::MlDsa65, &seed);
        per_message(Row::time("mldsa", &of("ml-dsa"), "cpu-party", counting(|m| drop(theirs.sign(b"", m)))))
            .print();
    }
}

fn parts() {
    let of = |part: &str| Setting::default().with_text("library", "mldsa").with_text("part", part);
    let time = |part: &str, call: &mut dyn FnMut()| Row::time("mldsa", &of(part), "part-time", call).print();
    let (mut a, mut state, block) = ([5; 256], [1; 25], vec![3; 1 << 16]);
    time("ntt", &mut || ring::ntt(black_box(&mut a)));
    time("intt", &mut || ring::intt(black_box(&mut a)));
    time("keccak-f", &mut || keccak::keccak_p(black_box(&mut state), 24));
    time("shake256-64KiB", &mut || state[0] ^= Xof::shake256().with(black_box(&block)).digest32()[0] as u64);
    time("expand-a-65", &mut || {
        a = black_box(sample::expand_a(Set::MlDsa65, black_box(&[1; 32]))).rows[0][0]
    });
}

fn main() {
    scheme(Set::MlDsa65, 65);
    if !harness::bench::quick() {
        scheme(Set::MlDsa44, 44);
        scheme(Set::MlDsa87, 87);
    }
    parts();
}

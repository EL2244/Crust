//! Marks secrets as undefined memory, so that Valgrind reports each branch or address that depends on them.
//! Built with --cfg valgrind and run under Valgrind, as ct.sh does.
use mldsa::{MAX_K, MAX_L, Poly, Q, Set, SigningKey, Xof, encode, hash, keccak, ring, round, sample};
use std::hint::black_box;

/// Marks a value as secret for the build that ct.sh makes.
fn taint<T: Copy>(x: &mut T) {
    *x = ct::secret(*x);
}

fn secret_poly(n: u8) -> Poly {
    let mut a = sample::uniform(&mut Xof::shake128().with(&[n]).finish());
    taint(&mut a);
    a
}

/// Every call that promises no branch and no index on its values.
fn parts(set: Set) {
    let p = set.params();
    let (mut a, b) = (secret_poly(1), secret_poly(2));
    ring::add_assign(&mut a, &b);
    ring::sub_assign(&mut a, &b);
    ring::scale(&mut a, b[0]);
    ring::add_product(&mut a, &b, &b);
    ring::sub_product(&mut a, &b, &b);
    a = ring::multiply(&a, &b);
    black_box((ring::norm(&a), ring::signed_norm(&ring::centred(&a)), ring::lifted(&ring::centred(&b))));
    black_box((
        ring::reduce((a[0] as u64).wrapping_mul(999)),
        ring::reduce_signed((a[1] as i64).wrapping_neg()),
        ring::larger(a[2], a[3]),
    ));
    let c = sample::sample_in_ball(&[3; 48], p.tau);
    black_box(ring::challenge_times(&c, &round::low_bits(set, &a)));
    black_box((round::power2rounds(&a), round::decompose(set, a[4]), round::make_hint(set, a[5], b[5])));
    let h = round::differences(&round::high_bits(set, &a), &round::high_bits(set, &b));
    black_box(encode::hint_weight(&[h; MAX_K], p.k));
    let mut out = [[0; 256]; MAX_K];
    sample::expand_a(set, &[4; 32]).times(&[a; MAX_L], &mut out);
    black_box((
        ring::vector_norm(&out, p.k),
        hash::commitment_hash(set, &[5; 64], &[round::high_bits(set, &a); MAX_K]),
    ));
    let mut bytes = [0; 1024];
    for bits in [3, 13, 23, 25, 32] {
        encode::pack(&a, 23.max(bits), &mut bytes, 0);
        black_box(encode::unpack(&bytes, 0, bits));
    }
    let mut seed = [6; 64];
    taint(&mut seed);
    let (mut s1, mut s2) = ([[0; 256]; MAX_L], [[0; 256]; MAX_K]);
    black_box(sample::expand_s(set, &seed, &mut s1, &mut s2));
    sample::expand_mask(set, &seed, 7, &mut s1);
    black_box((s1, s2));
    let mut stream = Xof::kmac256(&seed, b"x").with(&bytes[..301]).finish_kmac_xof();
    stream.squeeze(&mut bytes[..333]);
    black_box((stream.byte(), bytes));
}

fn keygen(set: Set) {
    let (mut seed, mut pk, mut sk) = ([8; 32], vec![0; set.pk_len()], vec![0; set.sk_len()]);
    taint(&mut seed);
    black_box(mldsa::keygen(set, &seed, &mut pk, &mut sk));
}

fn sign(set: Set) {
    let (mut pk, mut sk, mut sig) = (vec![0; set.pk_len()], vec![0; set.sk_len()], vec![0; set.sig_len()]);
    assert!(mldsa::keygen(set, &[9; 32], &mut pk, &mut sk));
    for i in (32..64).chain(128..sk.len()) {
        taint(&mut sk[i]);
    }
    let key = SigningKey::expand(set, &sk).unwrap();
    for i in 0..40 {
        let mut rnd = [i; 32];
        taint(&mut rnd);
        black_box(key.sign(b"", b"message", &rnd, &mut sig));
    }
}

/// The permutation (step 0) and a sponge that stays on the heap (step 1), under the count of secrets left on the stack.
fn sponge() {
    let mut state = Box::new([5; 25]);
    taint(&mut *state);
    ct::watch_stack((0, 0), || keccak::keccak_p(&mut state, 24));
    let (mut input, mut xof) = (Box::new([6; 300]), Box::new(Xof::shake256()));
    taint(&mut *input);
    ct::watch_stack((0, 1), || xof.absorb(&input[..]));
}

/// The controls: a branch and an index on a secret, which must be reported.
fn leaky() {
    let a = secret_poly(1);
    if a[0] > Q / 2 {
        println!("above");
    }
    black_box(black_box(a)[(a[1] % 256) as usize]);
}

/// With no argument it runs each group that must show no report. The argument leaky runs the controls.
fn main() {
    for set in [Set::MlDsa44, Set::MlDsa65, Set::MlDsa87] {
        if std::env::args().any(|a| a == "leaky") {
            leaky();
        } else {
            sponge();
            parts(set);
            keygen(set);
            sign(set);
        }
    }
}

//! Two parties hold additive halves of a key and of each nonce. This is no secure protocol: a trusted referee sees
//! both responses and runs the rejection test. It shows which steps are linear in the shares, and how the parts of
//! this crate turn a summed response into a stock signature.
use harness::seed::fresh;
use mldsa::{MAX_K, MAX_L, Poly, PublicKey, Set, Xof, hash, ring, round, sample, sign};

const SET: Set = Set::MlDsa65;

fn sum(a: &[Poly], b: &[Poly]) -> Vec<Poly> {
    a.iter().zip(b).map(|(x, y)| core::array::from_fn(|j| ring::add(x[j], y[j]))).collect()
}

/// A uniform vector mod q, and its difference to v.
fn share(v: &[Poly]) -> [Vec<Poly>; 2] {
    let mut stream = Xof::labelled(b"demo/share").with(&fresh::<32>()).finish();
    let a: Vec<Poly> = v.iter().map(|_| sample::uniform(&mut stream)).collect();
    let b = v.iter().zip(&a).map(|(x, y)| core::array::from_fn(|j| ring::sub(x[j], y[j]))).collect();
    [a, b]
}

fn main() {
    let p = SET.params();
    let rho = fresh::<32>();
    let a = sample::expand_a(SET, &rho);
    let (mut s1, mut s2, mut t) = ([[0; 256]; MAX_L], [[0; 256]; MAX_K], [[0; 256]; MAX_K]);
    assert!(sample::expand_s(SET, &fresh(), &mut s1, &mut s2));
    a.times(&s1, &mut t);
    let mut pk = vec![0; SET.pk_len()];
    sign::split_public(SET, &rho, &mut sum(&t, &s2), &mut pk);
    let key = PublicKey::expand(SET, &pk).unwrap();
    let key_shares = share(&s1[..p.l]);

    let message = b"a message";
    let mu = hash::mu(&key.tr, b"", message).unwrap();
    let mut sig = vec![0; SET.sig_len()];
    for attempt in 1.. {
        let (mut y, mut w) = ([[0; 256]; MAX_L], [[0; 256]; MAX_K]);
        sample::expand_mask(SET, &fresh(), 0, &mut y);
        let nonce_shares = share(&y[..p.l]);
        // Not linear, and secret: the high bits of w = A y.
        a.times(&y, &mut w);
        let w1: Vec<Poly> = w.iter().map(|row| round::high_bits(SET, row)).collect();
        let c_tilde = hash::commitment_hash(SET, &mu, &w1);
        let c = sample::challenge(SET, &c_tilde);
        // Linear: each party forms its share of z = y + c s1 alone.
        let respond = |i: usize| -> Vec<Poly> {
            let cs: Vec<Poly> = key_shares[i].iter().map(|s| ring::multiply(&c, s)).collect();
            sum(&nonce_shares[i], &cs)
        };
        let z = sum(&respond(0), &respond(1));
        // Not linear, and secret: the rejection test.
        let low = (0..p.k).map(|r| {
            ring::sub_assign(&mut w[r], &ring::multiply(&c, &s2[r]));
            ring::signed_norm(&round::low_bits(SET, &w[r]))
        });
        if low.max().unwrap() >= p.gamma2 - p.beta || ring::vector_norm(&z, p.l) >= p.gamma1 - p.beta {
            continue;
        }
        // Public: the hint and the encoding.
        if key.assemble(&c_tilde, &z, &w1, &mut sig) {
            println!("signed at attempt {attempt}");
            break;
        }
    }
    harness::stock::assert_verifies(&pk, b"", message, &sig);
    println!("three unmodified verifiers accept the signature");
}

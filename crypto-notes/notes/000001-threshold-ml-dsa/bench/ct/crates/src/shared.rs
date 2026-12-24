//! The crates in common/.
use crate::{Ops, Source};
use core::array::from_fn;
use gauss::{Planes, Shape};
use mldsa::encode::{self, SecretParts};
use mldsa::{MAX_K, MAX_L, Poly, Set, SignedPoly, SigningKey, Xof, keccak, ring, round, sample};

pub const SET: Set = Set::MlDsa65;

pub fn poly(s: &mut Source) -> Poly {
    s.array(Source::u32)
}

pub fn short(s: &mut Source) -> SignedPoly {
    s.array(Source::i32)
}

pub fn all(ops: &mut Ops) {
    let two = "X_below8380417:1024,Y_below8380417:1024";
    let c = sample::sample_in_ball(&[3; 48], SET.params().tau);
    let a = sample::expand_a(SET, &[4; 32]);
    ops.add("mldsa multiply", two, |s| (poly(s), poly(s)), |(x, y)| ring::multiply(x, y));
    ops.add("mldsa challenge_times", "X_pm524288:1024", short, move |x| ring::challenge_times(&c, x));
    ops.add("mldsa matrix", "X_below8380417:7168", |s| -> [Poly; MAX_L] { s.array(poly) }, move |x| {
        let mut out = [[0; 256]; MAX_K];
        a.times(x, &mut out);
        out
    });
    ops.add("mldsa norms", "X_below8380417:6144", |s| s.list(6, poly), |x| {
        (ring::vector_norm(x, 6), ring::lifted(&ring::centred(&x[0])))
    });
    ops.add("mldsa rounding", two, |s| (poly(s), poly(s)), |(x, y)| {
        let hint = round::differences(&round::high_bits(SET, x), &round::high_bits(SET, y));
        (round::low_bits(SET, x), round::power2rounds(y), round::weight(&hint))
    });
    ops.add("mldsa packing", "X_below8380417:1024", poly, |x| {
        let mut bytes = [0; 1024];
        encode::pack(x, 23, &mut bytes, 0);
        encode::unpack(&bytes, 0, 13)
    });
    ops.add("mldsa keccak", "State_word:200", |s| -> [u64; 25] { s.array(Source::u64) }, |x| {
        keccak::keccak_p(x, 24)
    });
    ops.add("mldsa kmac", "Key:64,Text:300", |s| (s.bytes::<64>(), s.bytes::<300>()), |(key, x)| {
        Xof::kmac256(key, b"x").with(x).finish_kmac_xof().byte()
    });
    ops.add("mldsa expand_s", "X_seed:64", |s| s.bytes::<64>(), |seed| {
        let (mut s1, mut s2) = ([[0; 256]; MAX_L], [[0; 256]; MAX_K]);
        (sample::expand_s(SET, seed, &mut s1, &mut s2), s1, s2)
    });
    ops.add("mldsa expand_mask", "X_seed:64", |s| s.bytes::<64>(), |seed| {
        let mut y = [[0; 256]; MAX_L];
        sample::expand_mask(SET, seed, 0, &mut y);
        y
    });
    signing(ops);

    for (name, one, two) in
        [("gauss shape_key", (57, 1), (2, 1)), ("gauss shape_nonce", (20_765, 1), (496 << 20, 1))]
    {
        let shape = Shape::new(one, two, 5, 6);
        let n = shape.blocks();
        ops.add(name, &format!("Coins_word:{}", 136 * n), move |s| s.list(n, |s| s.bytes::<136>()), move |blocks| {
            let (mut x, mut y) = ([[0; 256]; 5], [[0; 256]; 6]);
            (shape.sample(blocks, &mut x, &mut y), x, y)
        });
    }
    let planes = Planes::new((2_000, 3), 15);
    let n = planes.words();
    ops.add("gauss planes", &format!("Coins_word:{}", 8 * n), move |s| s.list(n, Source::u64), move |words| {
        let mut x = [[0; 256]; 15];
        (planes.sample(words, &mut x), x)
    });

    let words = |s: &mut Source| s.list(64, |s| -> clmul::Words { s.array(Source::u64) });
    let inputs = format!("X_word:{}", 64 * size_of::<clmul::Words>());
    ops.add("clmul times", &inputs, words, |x| x.iter().fold(x[0], |y, z| clmul::times(&y, z)));
    ops.add("clmul soft_times", &inputs, words, |x| x.iter().fold(x[0], |y, z| clmul::soft::times(&y, z)));

    let (set, seed) = (kem::Set::MlKem768, [5; 64]);
    let (ek, dk) = (kem::public_key(set, &seed), kem::expanded_key(set, &seed).to_vec());
    let sent = kem::encapsulate(set, &ek, &[6; 32]).unwrap().0;
    ops.add("kem encapsulate", "Coins_seed:32", |s| s.bytes::<32>(), move |coins| kem::encapsulate(set, &ek, coins));
    let (base, text) = (dk.clone(), sent.clone());
    let key = move |s: &mut Source| {
        let mut key = base.clone();
        for three in key[..1152].chunks_mut(3) {
            three.copy_from_slice(&(s.u32() | s.u32() << 12).to_le_bytes()[..3]);
        }
        let at = key.len() - 32;
        key[at..].copy_from_slice(&s.bytes::<32>());
        key
    };
    ops.add("kem decapsulate_keys", "S_below3329:3072,Z_seed:32", key, move |key| {
        kem::decapsulate_expanded(set, key, &text)
    });
    let altered = move |s: &mut Source| {
        let mut ciphertext = sent.clone();
        ciphertext[0] ^= s.bytes::<1>()[0];
        ciphertext
    };
    ops.add("kem decapsulate_altered", "Case:valid|altered", altered, move |ciphertext| {
        kem::decapsulate_expanded(set, &dk, ciphertext)
    });
}

/// Because signing opens the challenge, the verdicts and the signature, the mask stays fixed and lies so far inside
/// its bounds that each key passes at the first attempt; keys that differ only in s2 give one signature.
fn signing(ops: &mut Ops) {
    let (mut pk, mut sk) = (vec![0; SET.pk_len()], vec![0; SET.sk_len()]);
    assert!(mldsa::keygen(SET, &[7; 32], &mut pk, &mut sk));
    let parts = encode::sk_decode(SET, &sk);
    let (a, p) = (sample::expand_a(SET, &parts.rho), SET.params());
    let inside = |rnd: &[u8; 32]| {
        let (mut y, mut w) = ([[0; 256]; MAX_L], [[0; 256]; MAX_K]);
        let seed = Xof::shake256().with(&parts.key).with(rnd).with(&[8; 64]).digest64();
        sample::expand_mask(SET, &seed, 0, &mut y);
        a.times(&y, &mut w);
        let hash = mldsa::hash::commitment_hash(SET, &[8; 64], &w.map(|x| round::high_bits(SET, &x)));
        let c = sample::sample_in_ball(&hash[..48], p.tau);
        let low = |x: &[Poly; MAX_K]| ring::vector_norm(&x.map(|x| ring::lifted(&round::low_bits(SET, &x))), p.k);
        let mut moved = parts.t0.map(|t| ring::multiply(&c, &t));
        moved.iter_mut().zip(&w).for_each(|(x, w)| ring::add_assign(x, w));
        ring::vector_norm(&y, p.l) < p.gamma1 - 2 * p.beta
            && low(&w) < p.gamma2 - 2 * p.beta
            && low(&moved) < p.gamma2 - p.beta
    };
    let sign = |key: &SigningKey, rnd: &[u8; 32]| {
        let mut sig = vec![0; SET.sig_len()];
        assert!(key.sign_mu(&[8; 64], rnd, &mut sig));
        sig
    };
    let rnd: [u8; 32] = (RND..).map(|i: u16| from_fn(|j| i.to_le_bytes()[j % 2])).find(inside).unwrap();
    let sig = sign(&SigningKey::expand(SET, &sk).unwrap(), &rnd);
    let with = move |change: &mut dyn FnMut(&mut SecretParts)| {
        let (mut parts, mut bytes) = (encode::sk_decode(SET, &sk), vec![0; SET.sk_len()]);
        change(&mut parts);
        encode::sk_encode(SET, &parts, &mut bytes);
        SigningKey::expand(SET, &bytes).unwrap()
    };
    let (other, same) = (with.clone(), sig.clone());
    let fill = |s: &mut Source, x: &mut [Poly]| x.iter_mut().for_each(|x| *x = ring::lifted(&short(s)));
    ops.add("mldsa sign_s1", "S1_pm4:5120", move |s| with(&mut |p| fill(s, &mut p.s1[..5])), move |key| {
        let new = sign(key, &rnd);
        assert!(new[..48] == sig[..48]);
        new
    });
    ops.add("mldsa sign_s2", "S2_pm4:6144", move |s| other(&mut |p| fill(s, &mut p.s2[..6])), move |key| {
        let new = sign(key, &rnd);
        assert!(new == same);
        new
    });
}

/// Where the search for such a mask starts.
const RND: u16 = 0;

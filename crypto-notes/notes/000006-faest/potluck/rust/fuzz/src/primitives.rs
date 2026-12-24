//! AES, SHAKE, AES-GCM and ML-KEM against the RustCrypto crates; GF(2^128) against its definition.

use crate::{Input, gcm::Gcm};
use aes::cipher::{BlockEncrypt, KeyInit};
use aes_gcm::aead::{Aead, Payload};
use ml_kem::kem::Decapsulate;
use ml_kem::{EncapsulateDeterministic, EncodedSizeUser, KemCore, MlKem768};
use sha3::digest::{Digest, ExtendableOutput, Update};
use tf_core::aes::{Aes128, encrypt_once};
use tf_core::mlkem::{Matrix, Vector};
use tf_core::{Gf128, Prg, shake::Shake};

pub fn run(input: &mut Input) {
    match input.byte() % 6 {
        0 => aes(input),
        1 => shake::<168, sha3::Shake128>(input),
        2 => shake::<136, sha3::Shake256>(input),
        3 => gcm(input),
        4 => field(input),
        _ => ml_kem(input),
    }
}

/// Random bytes with a few edits.
fn data(input: &mut Input, bound: usize) -> Vec<u8> {
    let mut bytes = vec![0; input.length(bound)];
    Prg::new([input.byte(); 32]).fill(&mut bytes);
    input.edit(&bytes)
}

pub fn aes(input: &mut Input) {
    let (key, blocks) = (input.array(), [(); 9].map(|()| Gf128::from_bytes(input.array())));
    let theirs = blocks.map(|block| {
        let mut block = block.to_bytes().into();
        aes::Aes128::new(&key.into()).encrypt_block(&mut block);
        Gf128::from_bytes(block.into())
    });
    assert_eq!(Aes128::new(Gf128::from_bytes(key)).encrypt(blocks), theirs);
    assert_eq!(encrypt_once(Gf128::from_bytes(key), blocks), theirs);
}

pub fn shake<const RATE: usize, Theirs: Default + Update + ExtendableOutput>(input: &mut Input) {
    let theirs =
        |parts: [&[u8]; 2], length| Theirs::default().chain(parts[0]).chain(parts[1]).finalize_boxed(length);
    let (head, tails) = (data(input, 600), data(input, 8 * 400));
    let (mut sponge, mut output) = (Shake::<RATE>::new(), vec![0; input.length(600)]);
    let (first, second) = head.split_at(input.below(head.len() + 1));
    sponge.absorb(first).absorb(second);
    let (mut xof, cut) = (sponge.finish(), input.below(output.len() + 1));
    xof.fill(&mut output[..cut]);
    xof.fill(&mut output[cut..]);
    assert_eq!(*output, *theirs([first, second], output.len()));

    let length = tails.len() / 8;
    let (tails, cut): ([_; 8], _) =
        (std::array::from_fn(|i| &tails[i * length..][..length]), input.below(length + 1));
    let mut eight = sponge.times8();
    eight.absorb(tails.map(|tail| &tail[..cut])).absorb(tails.map(|tail| &tail[cut..]));
    for (output, tail) in eight.finish::<133>().iter().zip(tails) {
        assert_eq!(output[..], *theirs([&head, tail], 133));
    }
}

pub fn gcm(input: &mut Input) {
    let (key, nonce, aad, plain) = (input.array(), input.array(), data(input, 300), data(input, 1200));
    let (ours, theirs) = (Gcm::new(key), aes_gcm::Aes128Gcm::new(&key.into()));
    let mut sealed = vec![0; plain.len()];
    let tag = ours.seal(nonce, &aad, &plain, &mut sealed);
    sealed.extend(tag);
    assert_eq!(Ok(&sealed), theirs.encrypt(&nonce.into(), Payload { msg: &plain, aad: &aad }).as_ref());

    let (aad, sealed) = (input.edit(&aad), input.edit(&sealed));
    let Some((cipher, tag)) = sealed.split_last_chunk::<{ crate::gcm::TAG }>() else { return };
    let mut opened = vec![1; cipher.len()];
    let authentic = ours.open(nonce, &aad, cipher, tag, &mut opened);
    let expected = theirs.decrypt(&nonce.into(), Payload { msg: &sealed, aad: &aad });
    assert_eq!((authentic, opened), (expected.is_ok(), expected.unwrap_or(vec![0; cipher.len()])));
}

pub fn field(input: &mut Input) {
    let [a, b, c, d] = [(); 4].map(|()| Gf128::from_bytes(input.array()));
    let times_x = |a: u128| a << 1 ^ (0x87 * (a >> 127));
    let product = |a: Gf128, b: Gf128| {
        Gf128::new((0..128).rev().fold(0, |sum, i| times_x(sum) ^ (a.to_u128() * (b.to_u128() >> i & 1))))
    };
    assert_eq!(a * b, product(a, b));
    assert_eq!(Gf128::dot(&[a, c], &[b, d]), product(a, b) ^ product(c, d));
    assert_eq!(Gf128::reduce(a.partial_products(b)), product(a, b));
    let [low, high] = a.carryless_mul(b);
    assert_eq!(low ^ product(high, Gf128::new(0x87)), product(a, b));
    let words = |a: Gf128| [0, 32, 64, 96].map(|shift| (a.to_u128() >> shift) as u32);
    assert_eq!(words(a.add_words(words(b))), [0, 1, 2, 3].map(|i| words(a)[i].wrapping_add(words(b)[i])));
    assert_eq!(a.times_x64(), product(a, Gf128::new(1 << 64)));
    assert_eq!(a * a.inverse(), Gf128::new((a != Gf128::ZERO).into()));
}

pub fn ml_kem(input: &mut Input) {
    let (d, z, m): ([u8; 32], [u8; 32], [u8; 32]) = (input.array(), input.array(), input.array());
    let seeds = sha3::Sha3_512::digest([&d[..], &[3]].concat());
    let [rho, sigma] = [0, 1].map(|half| seeds.as_chunks().0[half]);
    let matrix = Matrix::expand(rho);
    let (ours, (their_secret, their_public)) =
        (matrix.key_pair(&sigma, z), MlKem768::generate_deterministic(&d.into(), &z.into()));
    assert_eq!([&ours.public.to_bytes()[..], &rho].concat(), their_public.as_bytes()[..]);

    // One coefficient can be moved next to the modulus.
    let (mut public, at, near) =
        (input.edit(&their_public.as_bytes()), 3 * input.below(384), input.byte() % 8);
    if near > 3 && public.len() > at + 1 {
        (public[at], public[at + 1]) = (near - 4, public[at + 1] & 0xf0 | 0x0d);
    }
    if let Ok(public) = public.try_into() as Result<[u8; 1184], _> {
        let (vector, rho) = (public.first_chunk().unwrap(), public.last_chunk().unwrap());
        let pair =
            |&[a, b, c]: &[u8; 3]| [u16::from_le_bytes([a, b]) & 0xfff, u16::from_le_bytes([b, c]) >> 4];
        let reduced = vector.as_chunks().0.iter().flat_map(pair).all(|coefficient| coefficient < 3329);
        assert_eq!(Vector::parse(vector).map(Vector::to_bytes), reduced.then_some(*vector));
        if let Some(vector) = Vector::parse(vector) {
            let theirs = <MlKem768 as KemCore>::EncapsulationKey::from_bytes(&public[..].try_into().unwrap());
            let (ciphertext, shared) = theirs.encapsulate_deterministic(&m.into()).unwrap();
            let ours = Matrix::expand(*rho).encapsulate(&vector, &m);
            assert_eq!((&ours.0[..], &ours.1[..]), (&shared[..], &ciphertext[..]));
        }
    }
    let (shared, valid) = matrix.encapsulate(&ours.public, &m);
    if let Ok(ciphertext) = input.edit(&valid).try_into() {
        let output = matrix.decapsulate(&ours, &ciphertext);
        assert_eq!(output[..], their_secret.decapsulate(&ciphertext[..].try_into().unwrap()).unwrap()[..]);
        assert_eq!(output == shared, ciphertext == valid);
    }
}

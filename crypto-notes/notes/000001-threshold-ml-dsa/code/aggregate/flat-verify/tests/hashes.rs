//! SHAKE, SHA-512 and the steps of FIPS 204 on public keys, checked against outside crates and plain forms.
include!("kit/name.rs");
mod parts;

#[cfg(feature = "vector")]
use aggregate_hash::States;
use flat_verify::fp::P;
use flat_verify::fq::Q;
#[cfg(feature = "vector")]
use flat_verify::hash;
#[cfg(feature = "vector")]
use flat_verify::hash::Eight;
use flat_verify::matrix;
use flat_verify::matrix::Matrix;
use flat_verify::mldsa;
use parts::*;
use sha2::Digest;
use std::array::from_fn;

#[cfg(feature = "vector")]
#[test]
fn shake_in_batches_serves_every_length_and_count() {
    let mut r = Random(7);
    let words: Vec<u64> = (0..9 * 40).map(|_| r.word()).collect();
    assert!(hash::shake256_each::<1, 64>(0, |_| panic!("no input is read")).is_empty());
    let bytes: Vec<u8> = words.iter().map(|w| *w as u8).collect();
    fn each<const M: usize>(bytes: &[u8]) {
        for n in [1, 7, 8, 9, 16] {
            let parts = |i: usize| [&bytes[..[0, 1, 2, 135, 136, 137][i % 6]], &bytes[i..]];
            let want: Vec<Vec<u8>> = (0..n).map(|i| shake256(&parts(i).concat(), M)).collect();
            let got = hash::shake256_each::<2, M>(n, parts);
            assert_eq!(got.iter().map(|d| d.to_vec()).collect::<Vec<_>>(), want)
        }
    }
    for longest in 0..8 {
        let input = |i: usize| [&bytes[..if i == longest { 300 } else { i }]];
        let got = hash::shake256_each::<1, 64>(8, input);
        assert!((0..8).all(|i| got[i][..] == shake256(input(i)[0], 64)))
    }
    each::<48>(&bytes);
    each::<64>(&bytes);
    each::<65>(&bytes);
    each::<136>(&bytes)
}
#[cfg(feature = "vector")]
#[test]
fn shake_takes_every_length() {
    let input: [u8; 340] = Random(3).bytes();
    for n in 0..input.len() {
        let (a, b) = input[..n].split_at(n / 3);
        let narrow: [u8; 300] = mldsa::Shake256::new(&[a, b]).bytes();
        let wide: [u8; 300] = mldsa::Shake::<168>::new(&[a, b]).bytes();
        let all = &input[..n];
        assert_eq!(narrow[..], shake256(all, 300));
        assert_eq!(wide[..], shake128(all, 300));
        assert_ne!(narrow, wide)
    }
}
/// ExpandA keeps a draw of q - 1 and drops a draw of q, as SHAKE128 read directly shows.
#[test]
fn expand_a_meets_q() {
    let draws = |rho: &[u8; 32], row: u8, column: u8| -> Vec<u32> {
        let bytes = shake128(&[&rho[..], &[column, row]].concat(), 840);
        let draw = |b: &[u8; 3]| u32::from_le_bytes([b[0], b[1], b[2] & 0x7f, 0]);
        bytes.as_chunks().0.iter().map(draw).collect()
    };
    for (seed, row, column, edge) in EDGES {
        let rho: [u8; 32] = from_fn(|i| (seed >> (8 * (i % 4))) as u8);
        let all = draws(&rho, row, column);
        assert!(all[..250].contains(&edge));
        let want: Vec<u32> = all.into_iter().filter(|z| *z < Q).take(256).collect();
        assert_eq!(want.contains(&edge), edge < Q);
        let batch = mldsa::expand_matrix(&rho).unwrap();
        assert_eq!(batch[row as usize][column as usize][..], want)
    }
}
const EDGES: [(u32, u8, u8, u32); 4] =
    [(2895, 2, 2, Q - 1), (3677, 2, 0, Q - 1), (158, 3, 1, Q), (8551, 3, 2, Q)];
/// The batched NTT equals the single one, also on coefficients close to q.
#[cfg(feature = "vector")]
#[test]
fn transforms_keep_their_margin() {
    let mut r = Random(4);
    for round in 0..60 {
        let mut each: [mldsa::Poly; 8] = from_fn(|_| {
            from_fn(|i| match round {
                0 => Q - 1,
                _ if i >> (round % 8) & 1 == 0 => 0,
                _ => Q - 1 - r.word() as u32 % (Q / 4),
            })
        });
        let mut one = each;
        one.iter_mut().for_each(mldsa::ntt);
        mldsa::ntt_each(&mut each);
        assert_eq!(each, one)
    }
}
/// A matrix with fewer than 8,192 kept draws is short, and 5,462 words of small draws give a full one.
#[test]
fn a_matrix_has_its_limit() {
    assert_eq!(matrix::WORDS, 5474);
    let full = Matrix::of(1).unwrap();
    assert!(!full.is_short() && Matrix::default().is_short());
    let (a, b) = (full.a.clone(), full.b[1..].to_vec());
    assert!(Matrix { a, b }.is_short());
    let words =
        |n: usize| Matrix::from_words(&(0..n as u64).collect::<Vec<_>>()).map(|s| (s.a.len(), s.b.len()));
    assert_eq!((words(5461), words(5462)), (None, Some((4096, 4096))));
}
#[test]
fn a_matrix_keeps_the_draws_below_p() {
    let pair = |d: [u64; 3]| u128::from(d[0]) | u128::from(d[1]) << 41 | u128::from(d[2]) << 82 | 31 << 123;
    let first = [[P, 1, P - 1], [2, (1 << 41) - 1, 3], [4, 5, P]].map(pair);
    let words = first.into_iter().flat_map(|x| [x as u64, (x >> 64) as u64]).chain([0; 5474]);
    let words: Vec<u64> = words.collect();
    assert_eq!(Matrix::from_words(&words).unwrap().a[..7], [1, P - 1, 2, 3, 4, 5, 0])
}
/// Block j of a matrix's stream is one SHA-512 call on the label, the head of j and 1, and the address.
#[test]
fn matrix_streams_are_calls_of_sha512() {
    let addresses = Random(9).eight();
    let want = addresses.map(|address| {
        let call = |j: u64| {
            let label = [&b"aggregate/flat-pair"[..], &[0; 109]].concat();
            sha2::Sha512::digest([label, bytes(&[j | 1 << 32, address])].concat()).to_vec()
        };
        [call(0), call(1), call(2)].concat()[..168].to_vec()
    });
    assert_eq!(addresses.map(|a| bytes(&flat_verify::oracle::pair_stream(a)[..21])), want);
    #[cfg(feature = "vector")]
    assert_eq!(hash::matrix_streams(addresses, 21).map(|s| bytes(&s)), want)
}
#[cfg(feature = "vector")]
#[test]
fn the_forms_of_eight_states_agree() {
    fn run<S: Eight>() -> Vec<[u64; 8]> {
        let (mut r, f) = (Random(10), S::default());
        let mut state: [_; 25] = from_fn(|_| S::join(r.eight()));
        let (mut h, block): ([_; 8], [_; 16]) =
            (from_fn(|_| S::join(r.eight())), from_fn(|_| S::join(r.eight())));
        f.f1600(&mut state);
        f.compress(&mut h, &block);
        let more = [f.xor(h[0], h[1]), f.splat(7), f.all(9), f.mix(h[2], h[3]), f.turn(h[4])];
        let head: [_; 8] = f.f1600_head(state);
        state.into_iter().chain(S::transpose(h)).chain(more).chain(head).map(S::split).collect()
    }
    assert_eq!(run::<hash::Plain>(), run::<hash::Wide>());
    #[cfg(all(feature = "vector", target_arch = "x86_64", target_feature = "avx2"))]
    assert_eq!(run::<hash::Plain>(), run::<hash::avx2::TwoFours>());
    let (mut one, mut single): ([u64; 25], [u64; 25]) =
        (from_fn(|i| mix(i as u64)), from_fn(|i| mix(i as u64)));
    aggregate_hash::One.f1600(&mut one);
    hash::Single.f1600(&mut single);
    assert_eq!(one, single)
}
#[test]
fn expanded_keys_equal_those_of_the_shared_crate() {
    for pk in keys(3) {
        let mut t1 = [[0; 256]; 6];
        let rho = standard::encode::pk_decode(standard::Set::MlDsa65, &pk, &mut t1);
        let (a, t) = mldsa::expand_key(&pk).unwrap();
        assert!((0..30).all(|i| a[i / 5][i % 5] == standard::sample::expand_a_entry(&rho, i / 5, i % 5)));
        for p in &mut t1 {
            *p = p.map(|x| (x << 13) % Q);
            standard::ring::ntt(p)
        }
        assert_eq!(t, t1);
        assert_eq!(mldsa::key_hashes(&[pk]), [standard::hash::tr(&pk)])
    }
    let mut x = [0; 256];
    x[1] = 1;
    mldsa::ntt(&mut x);
    assert_eq!(x, from_fn(mldsa::ntt_point))
}

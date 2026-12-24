use sylvanite_core::params::{DIGEST_BYTES, HW};
use sylvanite_core::{merkle, transcript::*, xof::*};

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}
fn bytes(w: &[u64]) -> Vec<u8> {
    w.iter().flat_map(|x| x.to_le_bytes()).collect()
}
fn shake(m: &[u8], n: usize) -> Vec<u8> {
    let mut o = vec![0; n];
    shake256(m, &mut o);
    o
}

/// First and last 16 of 512 output bytes. The first two are NIST's examples; the rest are from Python's hashlib.
#[test]
fn shake256_vectors() {
    let count = |n: usize| (0..n).map(|i| i as u8).collect::<Vec<u8>>();
    for (m, a, z) in [
        (vec![], "46b9dd2b0ba88d13233b3feb743eeb24", "1fd166c796b9cc258a064a8f57e27f2a"),
        (vec![0xa3; 200], "cd8a920ed141aa0407a22d59288652e9", "ca92bf0be5615e96959d767197a0beeb"),
        (count(135), "c45dae624ad8a2f5aa7bac9d7557737f", "0bff4a7d958504e222f228742cb00aaf"),
        (count(136), "b7ff4073b3f5a8eabd6e17705ca7f676", "924299ace37d9a79f9b79cbddd7a161f"),
        (count(137), "01d90952c642a5eb2a8fc9d713f843a4", "97158da2ffc597ff10a340713d592ed5"),
    ] {
        let o = shake(&m, 512);
        assert_eq!((hex(&o[..16]).as_str(), hex(&o[496..]).as_str()), (a, z));
    }
}

#[test]
fn word_hashes_match_bytes() {
    for n in 0..60u64 {
        let m: Vec<[u64; 4]> = (0..n).map(|i| core::array::from_fn(|l| (i * 4 + l as u64).wrapping_mul(0x9e3779b97f4a7c15))).collect();
        let d = hash4([5, 6, 7, 8], &m);
        for l in 0..4 {
            let mut w = vec![5 + l as u64];
            w.extend(m.iter().map(|x| x[l]));
            assert_eq!(bytes(&d[l]), shake(&bytes(&w), DIGEST_BYTES));
            assert_eq!(d[l], hash(w[0], &w[1..]));
        }
    }
}

#[test]
fn stream_is_counter_mode() {
    let seed: [u64; HW] = core::array::from_fn(|i| i as u64 + 1);
    let want: Vec<u8> = (0..12u64).flat_map(|j| shake(&bytes(&[&[9], &seed[..], &[7, j]].concat()), 136)).collect();
    let mut x = Stream::new(9, &seed, 7);
    let mut got = vec![x.word()];
    for n in [0, 3, 70, 1, 129] {
        let mut v = vec![0; n];
        x.fill(&mut v);
        got.extend(v);
    }
    assert_eq!(bytes(&got), want);
}

#[test]
fn transcript_frames_fields() {
    let mut t = Transcript::new(3);
    t.field(b"abc");
    let w: [u64; HW] = core::array::from_fn(|i| i as u64 + 1);
    t.field_digest(&w);
    let m = [bytes(&[3, 3]), b"abc".to_vec(), bytes(&[DIGEST_BYTES as u64]), bytes(&w)].concat();
    let d = t.digest();
    assert_eq!(digest_to_bytes(&d).to_vec(), shake(&m, DIGEST_BYTES));
    assert_eq!(digest_from_bytes(&digest_to_bytes(&d)), d);
}

#[test]
fn grind_open_verify() {
    let (logn, n, h) = (8, 256, [7u64; HW]);
    let mut t = vec![[0u64; HW]; 2 * n];
    for x in 0..n {
        t[n + x] = hash(100 + x as u64, &[x as u64]);
    }
    merkle::build(1 << 40, &mut t);
    let nonce = grind(2, &h, 6).unwrap();
    assert!((0..nonce).all(|m| queries(2, &h, m, 6, logn, 20).is_none()));
    let pos = queries(2, &h, nonce, 6, logn, 20).unwrap();
    assert!(pos.len() == 20 && pos.windows(2).all(|w| w[0] < w[1]));
    let mut s = vec![];
    merkle::open(&t, logn, &pos, &mut s);
    let leaves: Vec<_> = pos.iter().map(|&x| t[n + x]).collect();
    assert_eq!(merkle::root(1 << 40, logn, &pos, &leaves, &s), Some(t[1]));
    assert_eq!(merkle::root(1 << 40, logn, &pos, &leaves, &s[..s.len() - HW]), None);
    for i in 0..s.len() {
        s[i] ^= 1;
        assert_ne!(merkle::root(1 << 40, logn, &pos, &leaves, &s), Some(t[1]));
        s[i] ^= 1;
    }
    s.push(0);
    assert_eq!(merkle::root(1 << 40, logn, &pos, &leaves, &s), None);
}

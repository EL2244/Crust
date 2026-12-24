//! Ciphers, hashes, fields, bit matrices, comparisons and ML-KEM.

use crate::gcm::Gcm;
use crate::ops::{Bytes, Ops, Work, declassify, mark};
use std::array::from_fn;
use tf_check::{Vector, tower};
use tf_core::aes::{self, Aes128};
use tf_core::mlkem::{CIPHERTEXT_BYTES, Matrix};
use tf_core::shake::{Shake128, keccak_f, tagged_hash};
use tf_core::{BitMatrix, Gf128, Prg, ct};
use tf_mpc::Field;

fn elements<const N: usize>(bytes: &mut Bytes) -> [Gf128; N] {
    from_fn(|_| Gf128::from_bytes(bytes.array()))
}

fn matrix(mut bytes: Bytes, rows: usize, lanes: usize) -> BitMatrix {
    let matrix = BitMatrix::from_bytes(rows, lanes, bytes.slice(rows * lanes / 8));
    mark();
    matrix
}

/// Cases 1 and 2 of a comparison: `right` with its first or its last byte changed.
pub fn near_miss(right: &mut [u8], case: u8) {
    right[if case == 1 { 0 } else { right.len() - 1 }] ^= 1;
}

pub fn add(ops: &mut Ops) {
    ops.plain(["core", "aes", "Key:16,Blocks:160"], |mut x, out| {
        let ([key, a, b], rest) = (elements(&mut x), elements::<8>(&mut x));
        out.put(&aes::encrypt_once(key, [a, b]));
        out.put(&Aes128::new(key).encrypt(rest));
    });
    ops.plain(["core", "stream", "Seed:32"], |mut x, out| {
        let mut stream = [0; 1000];
        Prg::new(x.array()).fill(&mut stream);
        out.put(&stream);
    });
    ops.plain(["core", "keccak", "State:200"], |mut x, out| {
        let mut state = from_fn(|_| u64::from_le_bytes(x.array()));
        keccak_f(&mut state);
        out.put(&state);
    });
    ops.plain(["core", "shake", "Text:200"], |x, out| out.put(&tagged_hash("", &[x.0]).bytes::<200>()));
    ops.plain(["core", "shake8", "Text:168"], |mut x, out| {
        let mut eight = Shake128::new().times8();
        eight.absorb(from_fn(|_| x.slice(21)));
        out.put(&eight.finish::<16>());
    });
    ops.plain(["core", "gf128_products", "A:128,B:128"], |mut x, out| {
        let (a, b) = (elements::<8>(&mut x), elements::<8>(&mut x));
        out.put(&[Gf128::dot(&a, &b)]);
        out.put(&a[1].carryless_mul(b[1]));
        out.put(&from_fn::<_, 8, _>(|i| (a[i] * b[i]).times_bit(a[i].to_u128() & 1 == 1)));
    });
    ops.plain(["core", "gf128_inverse", "A:16"], |mut x, out| out.put(&[elements::<1>(&mut x)[0].inverse()]));
    ops.plain(["core", "lookup", "Bits:64"], |mut x, out| {
        let words = from_fn(|_| u64::from_le_bytes(x.array()) & 0x0f0f_0f0f_0f0f_0f0f);
        out.put(&[Vector::from_words(words).lookup(b"0123456789abcdef")]);
    });
    ops.plain(["core", "tower", "Bits:1024"], |x, out| {
        let rows = Vector::load_rows::<8>(&matrix(x, 8, 1024), 0, 1);
        out.put(&tower::mul::<4, 8>(tower::part(rows, 4), rows));
    });
    ops.plain(["core", "gf16_products", "Bits:1024"], |x, out| {
        let x = matrix(x, 8, 1024);
        out.put(Field::Gf16.product(&x.select_rows(0..4), &x).words());
    });
    ops.plain(["core", "transpose", "Bits:16000"], |x, out| out.put(matrix(x, 200, 640).transpose().words()));
    ops.plain(["core", "mix", "Bits:9600"], |x, out| {
        let (tables, x) = (faest::EM_128F.tables(), matrix(x, 120, 640));
        out.put(x.mix_rows(&tables.w_crt).words());
        out.put(x.mix_rows(&tables.g).words());
    });
    ops.plain(["core", "entries", "Bits:1513"], |x, out| {
        let x = matrix(x, 17, 712);
        out.put(BitMatrix::from_fn(10, 64, |row, lane| x.get(row, lane)).words());
    });
    ops.plain(["core", "slices", "Bits:1513"], |x, out| {
        let x = matrix(x, 17, 712);
        out.put(&BitMatrix::concat(&[&x.slice_lanes(3..75), &x.slice_lanes(75..600)]).to_bytes());
    });
    ops.plain(["core", "reshape", "Bits:1513"], |x, out| out.put(matrix(x, 17, 712).reshape(8, 17 * 89).words()));
    ops.plain(["core", "copy", "Bits:8192"], |x, out| out.put(matrix(x, 64, 1024).clone().words()));
    ops.plain(["core", "sum", "Bits:8192"], |x, out| {
        let mut x = matrix(x, 64, 1024);
        let (low, high) = x.words_mut().split_at_mut(512);
        tf_core::bits::xor_into(low, high);
        out.put(low);
    });
    ops.plain(["core", "wipe", "Bits:8192"], |x, out| {
        out.put(&x.0[..64]);
        drop(matrix(x, 64, 1024));
    });
    ops.plain(["core", "bits", "Bits:1513"], |x, out| {
        let x = matrix(x, 17, 712);
        out.put(BitMatrix::from_fn(10, 8, |row, lane| x.get(row, lane)).words());
        out.put(&BitMatrix::concat(&[&x.slice_lanes(3..75), &x.slice_lanes(75..600)]).to_bytes());
        out.put(x.reshape(8, 17 * 89).words());
        out.put((x.clone() ^ &x).words());
    });
    let pair = |mut x: Bytes| {
        let (a, mut b, [case]) = (x.array::<32>(), x.array::<32>(), x.array());
        if case > 0 {
            b = a;
        }
        if case == 1 || case == 2 {
            near_miss(&mut b, case);
        }
        Work::default().secret(&a).secret(&b)
    };
    ops.prepared(["core", "compare", "A:32,B:32,Case:unlike|first|last|equal"], pair, |x, out| {
        let (a, b) = x.0.split_at(32);
        let last = |bytes: &[u8]| Gf128::from_bytes(*bytes.last_chunk().unwrap());
        out.put(&[ct::eq(a, b), ct::eq(&a[..16], &b[..16]), last(a) == last(b)]);
        out.put(a);
        true
    });

    ops.plain(["gcm", "seal", "Key:16,nonce:12,Text:1000"], |mut x, out| {
        let mut cipher = [0; 1000];
        out.put(&Gcm::new(x.array()).seal(x.array(), &[1; 12], x.0, &mut cipher));
        out.put(&cipher);
    });
    for (name, cases) in [("open", ""), ("reject", ",Case:forged|first|last")] {
        let accepted = cases.is_empty();
        let seal = move |mut x: Bytes| {
            let (key, nonce, text, forged, mut cipher) = (x.array(), x.array(), x.slice(1000), x.array(), [0; 1000]);
            let mut tag = Gcm::new(key).seal(nonce, &[1; 12], text, &mut cipher);
            match x.0 {
                [] => {}
                [0] => tag = forged,
                &[case, ..] => near_miss(&mut tag, case),
            }
            Work::default().secret(&key).public(&nonce).secret(&cipher).secret(&tag)
        };
        let inputs = format!("Key:16,nonce:12,Text:1000,forged:16{cases}");
        ops.prepared(["gcm", name, &inputs], seal, move |mut x, out| {
            let mut plain = [0; 1000];
            let authentic = Gcm::new(x.array()).open(x.array(), &[1; 12], x.slice(1000), x.0, &mut plain);
            out.put(x.0);
            out.put(&plain);
            authentic == accepted
        });
    }

    let matrix = &*Box::leak(Box::new(Matrix::expand([1; 32])));
    let public = matrix.key_pair(&[2; 32], [0; 32]).public;
    ops.plain(["mlkem", "keygen", "Sigma:32,Z:32"], |mut x, out| {
        let (sigma, z) = (x.array(), x.array());
        mark();
        let pair = matrix.key_pair(&sigma, z);
        declassify(std::slice::from_ref(&pair.public));
        out.put(&pair.public.to_bytes())
    });
    ops.plain(["mlkem", "encaps", "Message:32"], move |mut x, out| {
        let message = x.array();
        mark();
        let (shared, ciphertext) = matrix.encapsulate(&public, &message);
        declassify(&shared);
        declassify(&ciphertext);
        out.put(&shared);
    });
    let encapsulate = |mut x: Bytes| {
        let (sigma, z, message, noise, [case]) = (x.array(), x.array(), x.array(), x.array(), x.array());
        let mut ciphertext = matrix.encapsulate(&matrix.key_pair(&sigma, z).public, &message).1;
        match case {
            0 => {}
            1 | 2 => near_miss(&mut ciphertext, case),
            3 => ciphertext = noise,
            _ => ciphertext = [0; CIPHERTEXT_BYTES],
        }
        Work::default().secret(&sigma).secret(&z).secret(&ciphertext)
    };
    let inputs = "Sigma:32,Z:32,Message:32,noise:1088,Case:valid|first|last|noise|zeros";
    ops.prepared(["mlkem", "decaps", inputs], encapsulate, |mut x, out| {
        let (key, ciphertext) = (matrix.key_pair(&x.array(), x.array()), x.array());
        mark();
        let shared = matrix.decapsulate(&key, &ciphertext);
        declassify(&shared);
        out.put(&shared);
        true
    });
}

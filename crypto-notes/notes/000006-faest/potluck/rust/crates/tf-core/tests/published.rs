//! AES-128 and SHAKE on NIST's vectors, through every entry point.

#[path = "support/vectors.rs"]
mod vectors;

use tf_core::aes::{Aes128, encrypt_once, last_round, ordered_round, round};
use tf_core::shake::Shake;
use tf_core::{Gf128, Prg};
use vectors::{for_each, unhex};

#[test]
fn published_aes() {
    for_each("cavp_aes", |fields| {
        let [key, plain, cipher] = [1, 2, 3].map(|i| unhex(fields[i]));
        let block = |bytes: &[u8]| Gf128::from_bytes(bytes.try_into().unwrap());
        let aes = Aes128::new(block(&key));
        let (keys, count) = (aes.round_keys(), plain.len() / 16);
        // Eight lanes, holding the blocks of the case in turn.
        let lanes = |text: &[u8], first| -> [_; 8] {
            std::array::from_fn(|i| block(&text[16 * ((first + i) % count)..][..16]))
        };
        for first in 0..count {
            let (input, output) = (lanes(&plain, first), lanes(&cipher, first));
            assert_eq!([aes.encrypt(input), encrypt_once(keys[0], input)], [output; 2], "{fields:?}");
            for round in [round, ordered_round] {
                let state = keys[1..10].iter().fold(input[0] ^ keys[0], |state, &key| round(state, key));
                assert_eq!(last_round(state, keys[10]), output[0], "{fields:?}");
            }
            let seed = [keys[0], input[0]].map(Gf128::to_bytes).as_flattened().try_into().unwrap();
            assert_eq!(Prg::new(seed).blocks::<8>()[0], output[0], "{fields:?}");
        }
    });
}

fn check_shake<const RATE: usize>(message: &[u8], output: &[u8]) {
    let other: Vec<_> = message.iter().map(|byte| !byte).collect();
    let near_end = [5, 6, 7].map(|tail| message.len().saturating_sub(tail));
    for cut in [0, 1, 7, 8, RATE - 1, RATE, RATE + 1].into_iter().chain(near_end) {
        let (head, tail) = message.split_at(cut.min(message.len()));
        let mut sponge = Shake::<RATE>::new();
        sponge.absorb(head);

        let (mut stream, mut squeezed) = (sponge.clone().absorb(tail).finish(), vec![0; output.len()]);
        let (first, rest) = squeezed.split_at_mut(cut.min(output.len()));
        stream.fill(first);
        stream.fill(rest);
        assert_eq!(squeezed, output);

        for lane in 0..8 {
            let mut sponges = sponge.times8();
            sponges.absorb(std::array::from_fn(|i| if i == lane { tail } else { &other[head.len()..] }));
            let length = output.len().min(RATE);
            assert_eq!(sponges.finish::<RATE>()[lane][..length], output[..length]);
        }
    }
}

#[test]
fn published_shake() {
    for file in ["cavp_shake", "edge_shake"] {
        for_each(file, |fields| match fields[1] {
            "128" => check_shake::<168>(&unhex(fields[2]), &unhex(fields[3])),
            _ => check_shake::<136>(&unhex(fields[2]), &unhex(fields[3])),
        });
    }
}

/// The Monte Carlo test of SHA3VS, Section 6.3.3.
fn check_chain<const RATE: usize>(fields: &[&str]) {
    let [shortest, longest]: [usize; 2] = [2, 3].map(|i| fields[i].parse().unwrap());
    let (mut output, mut length) = (unhex(fields[4]), longest);
    for checkpoint in &fields[5..] {
        for _ in 0..1000 {
            output.resize(16, 0);
            let mut stream = Shake::<RATE>::new().absorb(&output).finish();
            output.resize(length, 0);
            stream.fill(&mut output);
            let last = u16::from_be_bytes(*output.last_chunk().unwrap());
            length = shortest + usize::from(last) % (longest - shortest + 1);
        }
        assert_eq!(output[..output.len().min(16)], unhex(checkpoint));
    }
}

#[test]
fn published_shake_chains() {
    for_each("cavp_monte", |fields| match fields[1] {
        "128" => check_chain::<168>(fields),
        _ => check_chain::<136>(fields),
    });
}

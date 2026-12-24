//! NIST's byte-oriented vectors for SHAKE256, at each level of vector instructions.
use sylvanite_core::keccak::{X4, f1600x4};
use sylvanite_core::sponge::{Shake256, hash_block};
use sylvanite_core::xof::shake256;
use sylvanite_ct::cpu::{Level, limit};

const RATE: usize = 136;

fn hex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

/// The pairs of message and output in a response file.
fn read(name: &str) -> Vec<(Vec<u8>, Vec<u8>)> {
    let text = std::fs::read_to_string(format!("{}/../../vectors/fips202/{name}", env!("CARGO_MANIFEST_DIR"))).unwrap();
    let (mut all, mut bits, mut msg) = (vec![], None, vec![]);
    for (key, value) in text.lines().filter_map(|l| l.trim().split_once(" = ")) {
        match key {
            "Len" => bits = Some(value.parse::<usize>().unwrap()),
            "Msg" => msg = hex(value),
            // The empty message is written as one zero byte.
            "Output" => all.push((msg[..bits.map_or(msg.len(), |n| n / 8)].to_vec(), hex(value))),
            _ => (),
        }
    }
    all
}

/// SHAKE256 of four messages, a lane apiece in the four-lane permutation.
fn four(cases: &[(Vec<u8>, Vec<u8>)]) -> Vec<Vec<u8>> {
    let padded: Vec<Vec<u8>> = cases
        .iter()
        .map(|(m, _)| {
            let mut p = [&m[..], &[0x1f]].concat();
            p.resize(p.len().next_multiple_of(RATE), 0);
            *p.last_mut().unwrap() ^= 0x80;
            p
        })
        .collect();
    let (mut s, mut out): ([X4; 25], _) = ([[0; 4]; 25], vec![vec![]; cases.len()]);
    let steps = cases.iter().zip(&padded).map(|((_, o), p)| p.len() / RATE + o.len() / RATE).max().unwrap();
    for step in 0..steps {
        for (l, p) in padded.iter().enumerate() {
            for (i, w) in p.chunks(RATE).nth(step).unwrap_or(&[]).chunks(8).enumerate() {
                s[i][l] ^= u64::from_le_bytes(w.try_into().unwrap());
            }
        }
        f1600x4(&mut s);
        for l in (0..cases.len()).filter(|&l| step + 1 >= padded[l].len() / RATE) {
            out[l].extend(s[..RATE / 8].iter().flat_map(|w| w[l].to_le_bytes()));
        }
    }
    out.iter().zip(cases).map(|(o, (_, want))| o[..want.len()].to_vec()).collect()
}

#[test]
fn shake256_cavp() {
    for (name, count) in [("SHAKE256ShortMsg.rsp", 273), ("SHAKE256LongMsg.rsp", 100), ("SHAKE256VariableOut.rsp", 1246)] {
        let cases = read(name);
        assert_eq!(cases.len(), count);
        for level in [Level::V4, Level::V3, Level::Base] {
            limit(level);
            for (m, want) in &cases {
                let mut got = vec![0; want.len()];
                shake256(m, &mut got);
                assert_eq!(&got, want);
                // Absorbed and squeezed in two parts.
                let mut h = Shake256::new();
                h.absorb(&m[..m.len() / 3]);
                h.absorb(&m[m.len() / 3..]);
                let (mut r, at) = (h.finish(), want.len() / 2);
                r.squeeze(&mut got[..at]);
                r.squeeze(&mut got[at..]);
                assert_eq!(&got, want);
                // As words, when the message has whole words.
                if !m.is_empty() && m.len() % 8 == 0 {
                    let w: Vec<u64> = m.chunks(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
                    let (a, b) = w[1..].split_at(w.len() / 2);
                    let block: Vec<u8> = hash_block(w[0], a, b).iter().flat_map(|x| x.to_le_bytes()).collect();
                    let n = want.len().min(RATE);
                    assert_eq!(block[..n], want[..n]);
                }
            }
            for group in cases.chunks(4) {
                assert!(four(group).iter().eq(group.iter().map(|c| &c.1)));
            }
        }
    }
}

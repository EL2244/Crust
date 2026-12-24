use super::*;
use mldsa::{Set, Stream, Xof, encode, ring, round};

const NOTHING: &Ahead = &[ZERO[0]; 48];

fn stream(label: &str) -> Stream {
    Xof::labelled(label.as_bytes()).finish()
}

fn packed(p: [i32; 256]) -> Poly {
    core::array::from_fn(|i| from_i32(p.as_chunks().0[i]))
}

fn plain(p: &Poly) -> mldsa::Poly {
    core::array::from_fn(|i| to_i32(p[i / 16])[i % 16] as u32)
}

/// Random values below q, and the patterns of least and greatest values.
fn samples(coins: &mut Stream, count: usize) -> Vec<mldsa::Poly> {
    let top = Q as u32 - 1;
    let mut all = vec![[0; 256], [top; 256]];
    all.extend((0..8).map(|bit| core::array::from_fn(|i| if i >> bit & 1 == 1 { top } else { 0 })));
    all.extend((0..count).map(|_| mldsa::sample::uniform(coins)));
    all
}

#[test]
fn the_transform_is_that_of_mldsa() {
    for p in samples(&mut stream("ntt"), 200) {
        let mut want = p;
        ring::ntt(&mut want);
        for shift in [0, Q] {
            let mut got = packed(p.map(|x| if x == 0 { 0 } else { x as i32 - shift }));
            ntt(&mut got, NOTHING);
            assert_eq!(plain(&got), want);
        }
    }
}

#[test]
fn a_row_is_that_of_mldsa() {
    let all = samples(&mut stream("row"), 110);
    let wide = |p: &mldsa::Poly| packed(p.map(|x| x as i32));
    for (i, step) in (0..all.len()).flat_map(|i| [0, 1, 7].map(|step| (i, step))) {
        let at = |k: usize| &all[(i + step * k) % all.len()];
        let mut want = [0; 256];
        (0..5).for_each(|s| ring::add_product(&mut want, at(s), at(5 + s)));
        ring::sub_product(&mut want, at(10), at(11));
        ring::intt(&mut want);
        let key = core::array::from_fn(|i| [0, 1, 2, 3, 4, 11].map(|k| wide(at(k))[i]));
        let z = core::array::from_fn(|s| wide(at(5 + s)));
        assert_eq!(plain(&row(&key, &z, &wide(at(10)), NOTHING)), want);
    }
}

#[test]
fn the_inverse_transform_bears_the_greatest_inputs() {
    for sign in [1, -1] {
        for bit in 0..9 {
            let p: [i32; 256] =
                core::array::from_fn(|i| if i >> bit & 1 == 1 { -sign } else { sign } * (Q - 1));
            let mut want = p.map(ring::from_signed);
            ring::intt(&mut want);
            ring::scale(&mut want, ring::reduce(1 << 32));
            let mut got = packed(p);
            back(&mut got, NOTHING);
            assert_eq!(plain(&got), want);
        }
    }
}

#[test]
fn hints_act_as_in_mldsa_on_every_value() {
    for first in (0..Q as u32).step_by(256) {
        let r: mldsa::Poly = core::array::from_fn(|i| (first + i as u32).min(Q as u32 - 1));
        for mask in [0, 0xffff, 0x5a3c] {
            let h = core::array::from_fn(|i| mask >> (i % 16) & 1 == 1);
            let mut want = [0; 128];
            encode::pack(&round::use_hints(Set::MlDsa65, &h, &r), 4, &mut want, 0);
            let got = packed(r.map(|x| x as i32)).map(|x| use_hints(mask, x).to_le_bytes());
            assert_eq!(got.as_flattened(), want);
        }
    }
}

#[test]
fn every_field_of_a_response_is_read_and_bounded() {
    let bound = (GAMMA1 - BETA) as u32;
    for first in (0..1 << 20).step_by(256) {
        let fields: mldsa::Poly = core::array::from_fn(|i| first + i as u32);
        let mut bytes = [0xff; 700];
        encode::pack(&fields, 20, &mut bytes, 5);
        let want = encode::unpack_centred(&bytes, 5, GAMMA1 as u32, 20);
        let (got, short) = response(&bytes, 5);
        assert_eq!(plain(&got.map(lifted)), want);
        assert_eq!(short, ring::norm(&want) < bound);
    }
    for (place, field) in (0..256).flat_map(|i| [195, 196, 197, 1048379, 1048380, 1048381].map(|f| (i, f))) {
        let mut fields = [GAMMA1 as u32; 256];
        fields[place] = field;
        let mut bytes = [0; 700];
        encode::pack(&fields, 20, &mut bytes, 0);
        assert_eq!(response(&bytes, 0).1, (GAMMA1 as u32).abs_diff(field) < bound);
    }
}

#[test]
fn a_part_of_a_key_is_read() {
    let mut bytes = [0; 400];
    stream("key").squeeze(&mut bytes);
    assert_eq!(plain(&key_part(&bytes, 3)), encode::unpack(&bytes, 3, 10).map(|x| x << 13));
}

#[test]
fn triples_at_and_above_q_are_passed_over() {
    let mut coins = stream("triples");
    for round in 0..2000 {
        let mut bytes = [0; 192];
        coins.squeeze(&mut bytes);
        for triple in bytes[..168].as_chunks_mut::<3>().0 {
            let near = Q as u32 - 2 + u32::from(triple[0] % 4) + (u32::from(triple[1] & 1) << 23);
            if triple[2] % 3 == 0 {
                triple.copy_from_slice(&near.to_le_bytes()[..3]);
            }
        }
        let value = |t: &[u8; 3]| i32::from_le_bytes([t[0], t[1], t[2] & 127, 0]);
        let want: Vec<i32> = bytes[..168].as_chunks().0.iter().map(value).filter(|x| *x < Q).collect();
        let (first, mut out) = (round % 256, [-1; 272]);
        let count = keep_below_q(core::array::from_fn(|i| window(&bytes, 64 * i)), &mut out, first);
        let kept = want.len().min(256 - first);
        assert!(count >= first + kept && (count >= 256 || count == first + want.len()));
        assert_eq!(out[first..first + kept], want[..kept]);
        assert!(out[..first].iter().all(|x| *x == -1));
    }
}

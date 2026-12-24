//! Numbers, the simulated hash function and the simulator of the permutation.
use sylvanite_reduce::layer::{num, unnum};
use sylvanite_reduce::sponge::{self, Plan, State};
use sylvanite_reduce::table;

#[test]
fn numbers_are_little_endian() {
    let n = 0x0102_0304_0506_0708_090a_0b0c_0d0e_0ff0u128;
    assert_eq!((num(n), unnum(&n.to_le_bytes())), (n.to_le_bytes().to_vec(), n));
}

#[test]
fn no_public_string_names_a_private_entry() {
    for public in [&[0; 7][..], &[0; 8], &[1, 0, 0, 0, 0, 0, 0, 0, 0]] {
        let (t, _) = table::private(table::empty(), b"", &[1; 17]);
        assert_eq!(table::hash(t, public, &[2; 17]).1, [2; 17]);
    }
}

fn block(bytes: &[u8; 136], at: &State) -> State {
    let mut x = *at;
    bytes.chunks(8).zip(&mut x).for_each(|(b, x)| *x ^= u64::from_le_bytes(b.try_into().unwrap()));
    x
}

#[test]
fn messages_of_every_length_are_unpadded() {
    for n in 0..136 {
        let mut b = [0; 136];
        b[..n].fill(0x1f);
        b[n] = 0x1f;
        b[135] |= 0x80;
        assert!(matches!(sponge::probe(&sponge::start(1), &block(&b, &[0; 25])), Plan::Extend(_, Some(m)) if m == b[..n]));
    }
}

#[test]
fn paths_end_at_the_depth() {
    let (mut s, mut at) = (sponge::start(20), [0; 25]);
    for i in 1..=20 {
        let x = block(&[3; 136], &at);
        let Plan::Extend(path, None) = sponge::probe(&s, &x) else { panic!() };
        assert_eq!(path, vec![0x0303_0303_0303_0303; 17 * i]);
        at = [5 * i as u64; 25];
        s = sponge::extend(s, &x, &at, path);
    }
    assert!(matches!(sponge::probe(&s, &block(&[3; 136], &at)), Plan::Loose));
}

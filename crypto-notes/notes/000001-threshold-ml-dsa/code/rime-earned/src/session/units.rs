//! Secret values of states, for the tests of what is left in memory.
#![allow(missing_docs)]
use super::*;
use crate::Party;

pub type Named = Vec<(&'static str, Vec<u8>)>;

fn plain(v: &[i32]) -> Vec<u8> {
    v[..16].iter().flat_map(|a| a.to_ne_bytes()).collect()
}
fn wide(v: &[i64]) -> Vec<u8> {
    v[..16].iter().flat_map(|a| a.to_ne_bytes()).collect()
}
/// The token, bytes of its streams, the noise, the rest and the answering share of an opened state.
pub fn of_opened(x: &Opened) -> Named {
    let first = bytes(&x.d.tk.0, crate::frame::FIRST, 0, 0, 0, 64).0.to_vec();
    let coin = bytes(&x.d.tk.0, COIN, 0, 0, 0, 12).0.to_vec();
    vec![
        ("token", x.d.tk.0.to_vec()),
        ("bits", first),
        ("coin", coin),
        ("noise", plain(&x.d.nonces[0].n.0[0])),
        ("rest", wide(&x.formed.rest.0[0])),
        ("second part of the rest", wide(x.formed.rest.0.last().unwrap())),
        ("answer", plain(&x.formed.answer.0[0])),
    ]
}
pub fn rest(x: &Opened) -> Vec<[i64; 256]> {
    x.formed.rest.0.to_vec()
}
/// The shift of a rest under c'.
pub fn shift_of(rest: &[[i64; 256]], c: &Poly) -> Vec<u8> {
    wide(&test::shift(c, rest).0[0])
}
/// The first flagged attempt with its c', and its nonce, the nonce mod q, the shift of the share and their sum.
pub fn of_flagged(x: &Flagged) -> Option<(u16, Poly, Named)> {
    let j = x.ready.iter().position(Option::is_some)?;
    let r = x.ready[j].as_ref()?;
    let (y, shift) = (r.y.0[0], mldsa::ring::challenge_times(&r.c, &x.answer.0[0]));
    let sum: Vec<i32> = (0..16).map(|i| y[i] + shift[i]).collect();
    let lifted = y.map(|a| a.rem_euclid(mldsa::Q as i32));
    let all =
        vec![("y", plain(&y)), ("y mod q", plain(&lifted)), ("c s", plain(&shift)), ("y + c s", plain(&sum))];
    Some((j as u16, r.c, all))
}
/// The mask of a flagged attempt with another signer.
pub fn mask(x: &Flagged, s: &Signer, other: Party, j: u16) -> Named {
    let [words, block] =
        respond::units::mask(s, other, &x.vw, j.into(), x.ready[usize::from(j)].as_ref().unwrap());
    vec![("mask", words), ("bytes of the mask", block)]
}
/// The own key and a pair key.
pub fn keys(s: &Signer, other: Party) -> [Vec<u8>; 2] {
    [s.own().to_vec(), s.pair(other).0.to_vec()]
}
/// Takes the seal of a key again, after a test has changed the row of its group.
pub fn reseal(s: &mut Signer) {
    match &mut s.secret {
        crate::signer::Secret::Fixed(x) => x.reseal(&s.g, s.i),
        crate::signer::Secret::Pieces(x) => x.reseal(&s.g),
        crate::signer::Secret::Groups(x) => x.reseal(&s.g.row),
    }
}
/// A fault in the keys of a signer, if its kind has one of this number.
pub fn spoil(s: &mut Signer, which: usize) -> bool {
    match &mut s.secret {
        crate::signer::Secret::Fixed(x) => x.spoil(which),
        crate::signer::Secret::Pieces(x) => x.spoil(which),
        crate::signer::Secret::Groups(x) => x.spoil(which),
    }
}
/// A fault in the row of a signer: in the kind (two ways), bB or the last integer.
pub fn spoil_row(s: &mut Signer, which: usize) {
    use crate::params::Kind;
    let row = &mut s.g.row;
    match which {
        0 => row.kind = if row.kind == Kind::Fixed { Kind::Pieces } else { Kind::Fixed },
        1 => row.kind = if row.kind == Kind::Groups { Kind::Pieces } else { Kind::Groups },
        2 => row.bb ^= 1 << 60,
        _ => row.dl ^= 1,
    }
}
/// Puts the secret of another signer in the place of the own, as a fault in the tag of the secret would read it.
pub fn swap_secret(s: &mut Signer, other: Signer) {
    s.secret = other.secret;
}
/// The verdict of the test Paired.
pub fn sound(s: &Signer) -> bool {
    s.sound()
}
/// What the first party of a key stores or forms at its load.
pub fn stored(s: &Signer) -> Named {
    match &s.secret {
        crate::signer::Secret::Fixed(x) => {
            let piece: Vec<i32> = x.form(&s.g, s.i).unwrap().rest.0[0].iter().map(|&v| v as i32).collect();
            vec![("piece", plain(&piece))]
        }
        crate::signer::Secret::Pieces(x) => x.stored(),
        crate::signer::Secret::Groups(x) => {
            let (b, mut packed) = (&x.body, [0; 640]);
            mldsa::encode::pack(&b.share.0[0], 20, &mut packed, 0);
            vec![
                ("stored pair key", b.pairs.0[1].to_vec()),
                ("last stored pair key", b.pairs.0.last().unwrap().to_vec()),
                ("own seed", b.seeds.own.0.to_vec()),
                ("shared seed", b.seeds.shared.0[0].to_vec()),
                ("share", b.share.0[0][..16].iter().flat_map(|v| v.to_ne_bytes()).collect()),
                ("packed share", packed[..40].to_vec()),
                ("Drawn", b.drawn.0.to_vec()),
            ]
        }
    }
}

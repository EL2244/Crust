//! A party's keys and pieces, and its shares.
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::Party;
use crate::frame::h;
use crate::group::Group;
use crate::sets;
use crate::wipe::Wiped;
use rime::parts;
use rime::parts::Vector;

/// A party's part of a key, with its group. It holds no pool.
pub struct Signer {
    pub(crate) g: Group,
    pub(crate) i: Party,
    /// The own key of F, and the pair keys at the place of each party (the own place holds the own key).
    pub(crate) keys: Vec<Wiped<Key>>,
    /// The blocks of the held pieces, their seeds and the pieces.
    pub(crate) held: Vec<Parties>,
    pub(crate) seeds: Wiped<Vec<u8>>,
    pub(crate) pieces: Vec<Vector>,
    /// Zeros in place of padding, which would carry old bytes of the stack out of a recovery.
    pub(crate) _fill: [u8; 14],
}

fn add_times(weight: i32, x: &Vector, sum: &mut Vector) {
    let (one, two) = sum.parts();
    for l in 0..one.len() {
        for i in 0..256 {
            one[l][i] = one[l][i].wrapping_add(weight.wrapping_mul(x.one()[l][i]));
        }
    }
    for l in 0..two.len() {
        for i in 0..256 {
            two[l][i] = two[l][i].wrapping_add(weight.wrapping_mul(x.two()[l][i]));
        }
    }
}

impl Signer {
    /// The group.
    pub fn group(&self) -> &Group {
        &self.g
    }
    /// The number of this party.
    pub fn party(&self) -> Party {
        self.i
    }
    /// The key of F that this party shares with l, or its own key if l is this party.
    pub(crate) fn key(&self, l: Party) -> &Key {
        &self.keys[usize::from(l) - 1].0
    }
    /// Three signers: the integer share 3 x_G of the group of s that lacks the signer m, another party than this one.
    pub(crate) fn triple(&self, s: Parties, m: Party) -> Vector {
        let mut x = Vector::zero(65);
        for a in 0..self.held.len() {
            if self.held[a] == sets::only(m) {
                add_times(3, &self.pieces[a], &mut x);
            } else if self.held[a] & s == 0 {
                add_times(1, &self.pieces[a], &mut x);
            }
        }
        x
    }
    /// Two pairs: the piece of the team, scaled as Rime scales a share.
    pub(crate) fn scaled(&self) -> Vector {
        parts::scaled(65, &self.pieces[0])
    }
    /// Three signers: the key k_S of the common mask, from the seeds of the pieces of all parties outside s.
    pub(crate) fn common(&self, pid: &Digest, s: Parties) -> Wiped<Key> {
        let mut x = h(self.g.terms.form, b"common").part(pid);
        for a in 0..self.held.len() {
            if self.held[a] & s == 0 {
                x = x.part(&self.seeds.0[32 * a..32 * a + 32]);
            }
        }
        x.secret()
    }
}

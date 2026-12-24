//! Keys, notes and roots (K1 to K13) and names of lists (A1, A2), framed as the circuits of `prime_rows` frame them.
use crate::check::{need, Checked};
use crate::word::{ascending, byte_key, int, Word, ZERO};
use prime_rows::gadgets::{self, hx};

/// K1: the leaf of a key in an account's tree of seats.
pub fn key_leaf(key: &Word, uw: &Word) -> Word {
    hx("kl", &[key, uw])
}

/// K1: the levels of the tree of 16 seats, leaves first. Seats past the given leaves are empty.
pub fn seat_tree(leaves: &[Word]) -> Vec<Vec<Word>> {
    assert!(leaves.len() <= 16);
    let mut level = leaves.to_vec();
    level.resize(16, ZERO);
    let mut tree = vec![level];
    for h in 0..4 {
        let up = tree[h].chunks(2).map(|p| hx("kn", &[&p[0], &p[1]])).collect();
        tree.push(up);
    }
    tree
}

pub fn hv(vr: &Word) -> Word {
    hx("hv", &[vr])
}

/// K1: the account word.
pub fn avk(alg: u8, t: u64, kr: &Word, hv: &Word) -> Word {
    hx("pol", &[&[alg as u64, t, 0, 0], kr, hv])
}

/// K2: `(beta, nk)` for the address `index`.
pub fn address_secrets(vr: &Word, index: &Word) -> (Word, Word) {
    (hx("prf", &[vr, index, &int(0)]), hx("prf", &[vr, index, &int(1)]))
}

pub fn ak(avk: &Word, beta: &Word) -> Word {
    hx("ak", &[avk, beta])
}

pub fn pk(ak: &Word, nk: &Word) -> Word {
    hx("pk", &[ak, nk])
}

/// K4: a note.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Note {
    pub pk: Word,
    pub v: u64,
    pub rcm: Word,
    pub psi: Word,
}

impl Note {
    pub fn cm(&self) -> Word {
        hx("cm", &[&self.rcm, &self.pk, &int(self.v), &self.psi])
    }

    pub fn pad(&self, rk: &Word) -> Word {
        hx("pad", &[&self.rcm, &self.pk, &int(self.v), rk])
    }

    /// K6: the key to the note's nullifiers.
    pub fn mk(&self, nk: &Word) -> Word {
        hx("mk", &[&self.rcm, nk, &self.cm()])
    }

    /// K7: `alpha` of an action that spends the note.
    pub fn spend_alpha(&self, theta: &Word) -> Word {
        hx("sp", &[theta, &self.cm()])
    }

    /// K7: `alpha` of an action that creates the note. It does not read `psi`.
    pub fn output_alpha(&self, theta: &Word) -> Word {
        hx("ou", &[theta, &self.rcm, &self.pk, &int(self.v)])
    }
}

/// K6: the nullifier for epoch `e`.
pub fn nf(mk: &Word, e: u64) -> Word {
    hx("nf", &[mk, &int(e)])
}

pub fn rk(alpha: &Word, au: &Word) -> Word {
    hx("rk", &[alpha, au])
}

/// K8: the fee note, its cap and the last epoch.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FeeNote {
    pub pk: Word,
    pub rcm: Word,
    pub w: u64,
    pub feemax: u64,
    pub emax: u64,
}

impl FeeNote {
    /// The first argument of the fee-cap word.
    pub fn terms(&self) -> Word {
        hx("fm", &[&gadgets::fmw(self.w, self.feemax, self.emax), &hx("fb", &[&self.pk, &self.rcm])])
    }

    pub fn fcw(&self, au: &Word) -> Word {
        fcw(&self.terms(), au)
    }

    /// K10: the fee change, at anchor epoch `e`.
    pub fn change(&self, fee: u64, e: u64, tx: &Word) -> Note {
        Note { pk: self.pk, v: self.w.wrapping_sub(fee), rcm: hx("cg", &[&self.rcm, &int(e)]), psi: *tx }
    }
}

pub fn fcw(terms: &Word, au: &Word) -> Word {
    hx("fcw", &[terms, au])
}

/// K9: the root of an action, with its pair in ascending order.
pub fn action_root(rk: &Word, tx: &Word, pair: &[Word; 2]) -> Word {
    let [a, b] = pair;
    let (a, b) = if byte_key(a) <= byte_key(b) { (a, b) } else { (b, a) };
    hx("dg", &[rk, tx, a, b])
}

/// K10: the root of the balance and the fee.
pub fn fee_root(fcw: &Word, fee: u64, change: &Word, vbal: i64, e: u64, tx: &Word) -> Word {
    hx("fee", &[fcw, &int(fee), change, &int(vbal as u64), &int(e), tx])
}

/// The kind of an approved word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Link {
    Rk = 0,
    Fcw = 1,
}

/// K11: the approval root of a word.
pub fn approval_root(kind: Link, word: &Word, m: &Word) -> Word {
    hx(if kind == Link::Rk { "au" } else { "af" }, &[word, m])
}

/// K13: the start of a chain of approved words.
pub fn chain_start() -> Word {
    hx("c0", &[&ZERO])
}

pub fn chain_step(c: &Word, kind: Link, word: &Word) -> Word {
    hx("c", &[c, &int(kind as u64), word])
}

/// K13: the message that an account signs.
pub fn message(m: &Word, c: &Word, avk: &Word) -> Word {
    hx("msg", &[m, c, avk])
}

/// The kind of a list.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Tg = gadgets::TG as isize,
    Act = gadgets::ACT as isize,
    Wd = gadgets::WD as isize,
}

/// The number of places in the longest list.
pub const ROOM: usize = gadgets::CH << gadgets::DL;

/// A2: the canonical name of words given in ascending order. `rule` names the check that refuses zeros and repeats.
pub fn name(rule: &'static str, kind: Kind, words: &[Word]) -> Checked<Word> {
    need(rule, ascending(words) && !words.contains(&ZERO))?;
    Ok(gadgets::name(kind as u64, words))
}

/// K12: the bundle word over the name of a bundle's roots.
pub fn bundle_word(roots_name: &Word) -> Word {
    hx("wd", &[roots_name])
}

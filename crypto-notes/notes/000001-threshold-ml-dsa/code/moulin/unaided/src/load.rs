//! Loading: the stored key enters a session under fresh masks, and its MACs are checked.
//!
//! A party stores Shamir shares sh_i of K: the key vector (s, Gram values, 0, 0), a MAC key chi in the cubic
//! extension, and chi times each element of the key vector. A session draws masks M = (m, m', m'') of the same shape.
//! After the final check each signer sends L_i sh_i - M_i for its Lagrange weight L_i, and the sums D = (d, d', d'')
//! turn the masks into shares of K. Key row b then checks (m' + d')(m_b + d_b) = m''_b + d''_b.
use moulin_core::field::{Fp, Fq};
use moulin_core::secret::Secret;

use crate::mac::{KEYS, Opening, Placed, Rows, element, power};
use crate::placement::{KEY_ROWS, KEY_VECTOR, KEY_WITH_MACS};
use crate::program::{Factor, Input, Program, Wires};

/// The masks of a key row: m_b as three bare masks, then three that carry m', then three that carry m' m_b - m''_b.
const KEY_ROW_MASKS: usize = 9;

/// Coordinate c of Delta x_b for each of the 982 elements x_b that the masks of a product row carry, from the row's
/// products Delta_a x_i: the sum of Delta_a x_(3b + a') over a + a' = c, plus 7 times it over a + a' = c + 3.
pub fn key_macs(program: &mut Program, product: &Placed) -> [Wires; KEYS] {
    let keyed = [product.times_key(program, 0), product.times_key(program, 1), product.times_key(program, 2)];
    let mut out = [Wires::NONE; KEYS];
    for c in 0..KEYS {
        let mut inputs = Vec::with_capacity(KEYS);
        for a in 0..KEYS {
            let picked = program.stride(keyed[a], (c + KEYS - a) % KEYS, KEYS, KEY_ROWS);
            inputs.push(Input {
                wires: picked,
                factor: Factor::number(Fp::from_i64(if a > c { 7 } else { 1 })),
            });
        }
        out[c] = program.lanes(&inputs);
    }
    out
}

/// The program's part of loading: the numbers of the key rows and of the product row among the session's sets of rows,
/// and the masks m''. The key rows' bare masks are m, and the product row's key is m'.
pub struct Loading {
    pub key: usize,
    pub product: usize,
    pub mt: Wires,
}

impl Loading {
    pub fn new(key: usize, product: usize, mt: Wires) -> Self {
        Self { key, product, mt }
    }

    /// The wires of m.
    pub fn m(&self, program: &mut Program, sets: &[Placed]) -> Wires {
        let mut slots = Vec::with_capacity(KEY_VECTOR);
        for i in 0..KEY_VECTOR {
            slots.push(sets[self.key].mask(i / KEYS, i % KEYS));
        }
        program.list(&slots)
    }

    /// The wires of M = (m, m', m''), which a resharing deals to the new committee.
    pub fn masks(&self, program: &mut Program, sets: &[Placed]) -> Wires {
        let (m, mk) = (self.m(program, sets), sets[self.product].first_key(program));
        program.concat(&[m, mk, self.mt])
    }

    /// First round: masks 3 to 5 of each key row carry m', and the product row carries m.
    pub fn first(&self, program: &mut Program, sets: &mut [Placed]) {
        let mut each = Vec::with_capacity(KEYS);
        for l in 0..KEYS {
            each.push(Wires::repeat(sets[self.product].key(0, l), KEY_ROWS));
        }
        sets[self.key].carry_in_rows(program, 3, &each);
        let m = self.m(program, sets);
        sets[self.product].carry_in_row(program, 0, m);
    }

    /// Second round: masks 6 to 8 of key row b carry m' m_b - m''_b.
    pub fn second(&self, program: &mut Program, sets: &mut [Placed]) {
        let macs = key_macs(program, &sets[self.product]);
        let mut values = Vec::with_capacity(KEYS);
        for c in 0..KEYS {
            let mt = program.stride(self.mt, c, KEYS, KEY_ROWS);
            values.push(program.combine(macs[c], Fp::ONE, mt, -Fp::ONE));
        }
        sets[self.key].carry_in_rows(program, 6, &values);
    }

    /// What a party keeps after the final check: the key rows, and its shares of M = (m, m', m'').
    pub fn keep(&self, program: &Program, sets: &[Placed]) -> Kept {
        let mut shares = Secret::new(Vec::with_capacity(KEY_WITH_MACS));
        for i in 0..KEY_VECTOR {
            shares.push(program.share(sets[self.key].mask(i / KEYS, i % KEYS)));
        }
        for l in 0..KEYS {
            shares.push(program.share(sets[self.product].key(0, l)));
        }
        shares.extend_from_slice(&program.shares_of(self.mt));
        Kept { rows: sets[self.key].keep(program), shares }
    }
}

/// Loading after the final check.
pub struct Kept {
    rows: Rows,
    shares: Secret<Vec<Fp>>,
}

/// What a signer sends: L_i sh_i - M_i for its Lagrange weight L_i mod P. The session adds a zero-share.
pub fn opened_share(weight: Fp, share: &[Fp], kept: &Kept) -> Secret<Vec<Fp>> {
    assert!(
        share.len() == KEY_WITH_MACS && kept.shares.len() == KEY_WITH_MACS,
        "one share for each value of K"
    );
    let mut values = Secret::new(Vec::with_capacity(KEY_WITH_MACS));
    for i in 0..KEY_WITH_MACS {
        values.push(weight * share[i] - kept.shares[i]);
    }
    values
}

/// A party's share of s1 mod q for signing: L_i sq_i for its Lagrange weight mod q. The session adds a zero-share.
pub fn signing_share(weight: Fq, share_q: &[Fq]) -> Secret<Vec<Fq>> {
    let mut values = Secret::new(Vec::with_capacity(share_q.len()));
    for i in 0..share_q.len() {
        values.push(weight * share_q[i]);
    }
    values
}

/// The elements (m' + d')(m_b + d_b) - (m''_b + d''_b) of the key rows, which must be 0, from the sums D that the
/// returned values begin with.
pub fn key_claims(kept: Kept, sums: &[Fp]) -> Opening {
    assert!(sums.len() >= KEY_WITH_MACS, "the returned values begin with D");
    let dk = element(sums, KEY_ROWS);
    let (mut factors, mut constants) =
        (Vec::with_capacity(KEY_ROWS * KEY_ROW_MASKS), Vec::with_capacity(KEY_ROWS));
    for b in 0..KEY_ROWS {
        let d = element(sums, b);
        for k in 0..KEY_ROW_MASKS {
            factors.push(if k < 3 {
                dk * power(k)
            } else if k < 6 {
                d * power(k - 3)
            } else {
                power(k - 6)
            });
        }
        constants.push(dk * d - element(&sums[KEY_VECTOR + KEYS..KEY_WITH_MACS], b));
    }
    kept.rows.combine(factors, &constants)
}

//! On whitened streams the coins of scaled pieces come from a stream on Keccak.
use super::Slot;
use super::Task;
use crate::items::MOST;
use crate::profile::Form;
use crate::profile::GAMMA;
use crate::sources;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::keys::Keys;
use seed_engine::keys::Long;
use seed_engine::pieces::Pieces;
use zeroize::Zeroizing;

/// The blocks of a slot, those of its kits, and those of an attempt. The first two fill whole pages.
const SLOT: usize = 17_408;
const KITS: usize = 272;
const ATTEMPT: usize = 128;
const _: () = assert!(MOST[1] <= 2 * KITS && KITS + ATTEMPT * MOST[0] <= SLOT);

/// The streams, and room for the words of one slot.
pub(super) struct Tosses {
    pieces: Pieces,
    words: Zeroizing<Vec<u64>>,
}

impl Tosses {
    /// None on other streams.
    pub(super) fn new(keys: &Keys, rid: &Digest) -> Option<Tosses> {
        if keys.terms.long != Long::Whitened {
            return None;
        }
        let pieces = Pieces::hashed(keys, &hash::digest("frazil/tosses", &[rid]));
        Some(Tosses { pieces, words: Zeroizing::new(vec![0; 2 * SLOT]) })
    }

    /// Reads the coins of set number at for the first kits and attempts of a slot, with spares under these bounds.
    fn read(&mut self, at: usize, slot: usize, (kits, attempts): (usize, usize), rooms: [u64; 2]) {
        let (first, half) = (SLOT * slot, kits.div_ceil(2));
        self.pieces.read(at, &[(first, half), (first + KITS, ATTEMPT * attempts)], &mut self.words);
        sources::mend(&self.pieces, at, first, &mut self.words[..kits], rooms[0]);
        for a in 0..attempts {
            let strings = &mut self.words[2 * (half + ATTEMPT * a) + GAMMA..][..GAMMA];
            sources::mend(&self.pieces, at, first + KITS + ATTEMPT * a + GAMMA / 2, strings, rooms[1]);
        }
    }
}

impl Task {
    /// Puts these coins in the place of those that the slot has read.
    pub(super) fn toss(&mut self, at: usize, slot: &mut Slot) {
        let Some(tosses) = &mut self.tosses else { return };
        let kits = slot.kits.firsts.len();
        let attempts = if self.p.form == Form::Two { slot.sums.len() } else { 0 };
        tosses.read(at, slot.number, (kits, attempts), [self.m.room, self.large.room]);
        let ((first, rest), mut from) = (tosses.words.split_at(kits.next_multiple_of(2)), 0);
        let (mut a, mut k) = (0, 0);
        for r in 0..slot.runs.len() {
            let (block, to) = (slot.runs[r].0, &mut slot.words[from..]);
            if a < attempts && block == slot.sums[a].first {
                let coins = &rest[2 * ATTEMPT * a..][..2 * ATTEMPT];
                to[2 * sources::R_COIN..][..GAMMA].copy_from_slice(&coins[..GAMMA]);
                to[2 * sources::GAMMA + GAMMA..][..GAMMA].copy_from_slice(&coins[GAMMA..]);
                a += 1;
            } else if k < kits && block == slot.kits.firsts[k] {
                to[1] = first[k];
                k += 1;
            }
            from += 2 * slot.runs[r].1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Modulus, OverM, OverRing, batch};
    use super::*;
    use crate::items::Order;
    use crate::profile::Profile;
    use seed_engine::keys::{Terms, deal};
    use seed_engine::large::P;

    /// String i of eight bytes from a block on, modulo m, and whether it was refused.
    fn string(x: &mut Pieces, at: usize, block: usize, i: usize, m: u64) -> (u128, bool) {
        let (mut words, room) = (vec![0; 2], Modulus::new(m).room);
        x.read(at, &[(block + i / 2, 1)], &mut words);
        let refused = words[i % 2] >= room;
        let good = if refused { x.spare_under(at, 4 * block + 2 * i, room) } else { words[i % 2] };
        ((good % m) as u128, refused)
    }

    /// Number i of four bytes, in its low n bits.
    fn number(x: &mut Pieces, at: usize, block: usize, i: usize, n: usize) -> u128 {
        let mut words = vec![0; 2];
        x.read(at, &[(block + i / 4, 1)], &mut words);
        ((words[i / 2 % 2] >> (32 * (i % 2))) % (1 << n)) as u128
    }

    /// The points of a holder among four, on two slots. It counts the coins that gave way to spares.
    fn follows(form: Form, order: Order, run: u8) -> usize {
        let (p, rid) = (Profile::row(form, 3, 4, 1).unwrap(), [run; 64]);
        let terms = Terms { n: 4, f: 1, holders: [7; 64], long: Long::Whitened, slots: 2 };
        let keys = deal(&terms, &[5; 64], &[1; 64]).unwrap().remove(2);
        let (got, m, n, mut spares) = (batch(&keys, &p, &order, &rid, 0), p.modulus(), p.ring(0), 0);
        let mut x = Pieces::new(&keys, &hash::digest("frazil/pieces", &[&rid]));
        let mut y = Pieces::hashed(&keys, &hash::digest("frazil/tosses", &[&rid]));
        for k in 0..order.made_kits(&p) {
            let (over, mut sum) = (OverRing::new(&keys, k % 2), 0u32);
            for at in 0..3 {
                let coin = string(&mut y, at, 17_408 * (k % 2), k / 2, m);
                let piece = ((string(&mut x, at, sources::kit(k), 0, m).0 << 22) + coin.0) / m as u128;
                sum = sum.wrapping_add(over.of(x.sets()[at])[0].wrapping_mul(piece as u32));
                spares += coin.1 as usize;
            }
            assert_eq!(got.scaled[k % 2][k / 2], sum as u64);
        }
        for (a, i) in (0..order.attempts).flat_map(|a| (0..384).map(move |i| (a, i))) {
            let (first, from) = (sources::attempt(a), 17_408 * (a % 2) + 272 + 128 * (a / 2));
            let (over, mut sum) = (OverM::new(&keys, &p), 0);
            for at in 0..3 {
                let piece = if i < 256 {
                    (m as u128 * number(&mut x, at, first + 320, i, n) + number(&mut y, at, from, i, n)) >> n
                } else {
                    let coin = string(&mut y, at, from + 64, i - 256, P);
                    spares += coin.1 as usize;
                    (m as u128 * string(&mut x, at, first + 448, i - 256, P).0 + coin.0) / P as u128
                };
                sum = (sum + piece * over.of(x.sets()[at]) as u128) % m as u128;
            }
            let all = &got.attempts[a];
            assert_eq!(if i < 256 { all.u[i] } else { all.scaled[i - 256] }, sum as u64);
        }
        spares
    }

    #[test]
    fn coins_follow_the_text() {
        let order = |attempts, kits| Order { attempts, kits, coins: 0, short: true, turn: 1 };
        follows(Form::Three, order(0, 511), 0);
        // A wrong spare moves a piece once in three times.
        assert!((0..60).map(|run| follows(Form::Two, order(25, 0), run)).sum::<usize>() > 8);
    }

    #[test]
    fn spares_follow_the_text() {
        let terms = Terms { n: 4, f: 1, holders: [7; 64], long: Long::Whitened, slots: 2 };
        let (keys, rooms) = (deal(&terms, &[5; 64], &[1; 64]).unwrap().remove(2), [3 << 62, 5 << 61]);
        let (mut got, mut raw) = (Tosses::new(&keys, &[3; 64]).unwrap(), vec![0; 128]);
        got.read(1, 1, (63, 2), rooms);
        for (block, from, count, room) in [(17_408, 0, 63, rooms[0]), (17_872, 448, 128, rooms[1])] {
            got.pieces.read(1, &[(block, 64)], &mut raw);
            let spare = |i: usize| got.pieces.spare_under(1, 4 * block + 2 * i, room);
            assert!((0..count).all(|i| got.words[from + i] == if raw[i] < room { raw[i] } else { spare(i) }));
        }
    }
}

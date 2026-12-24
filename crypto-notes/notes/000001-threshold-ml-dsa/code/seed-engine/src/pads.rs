//! The pads of a round, from several streams side by side: those of pairs, as Keys::stream gives them under
//! the label seed-engine/pad but with no mark, or those of keys for covers, under a label from the caller.
use crate::fp;
use crate::hash::Digest;
use crate::keys::Keys;
use crate::lanes;
use crate::lanes::LANES;
use crate::lanes::States;
use crate::lanes::WORDS;
use crate::large;
use crate::prime;
use crate::terms::Part;
use mldsa::Q;
use mldsa::ring;
use zeroize::Zeroize;

/// Up to LANES streams, of pairs or of covers, with all bytes that each has given and how many are read.
pub struct Pads {
    states: States,
    given: Vec<Vec<u8>>,
    read: [usize; LANES],
}

impl Drop for Pads {
    fn drop(&mut self) {
        self.given.zeroize();
    }
}

impl Pads {
    /// For round r and the digest before it. room bounds the bytes that a stream gives, but for a chance under 2^-100,
    /// in which case a copy stays in freed memory.
    pub fn new(keys: &Keys, others: &[usize], r: usize, view: &Digest, room: usize) -> Pads {
        let (mut states, mut block) = (States::new(), [0u8; 8 * WORDS]);
        states.start(&lanes::prefix("KMAC", "seed-engine/pad"));
        block[..5].copy_from_slice(&lanes::KEY_HEAD);
        for l in 0..others.len() {
            block[5..37].copy_from_slice(&keys.pairs[others[l]]);
            states.absorb(l, &block);
        }
        states.permute();
        block[..64].copy_from_slice(&keys.name);
        block[66..68].copy_from_slice(&(r as u16).to_le_bytes());
        block[68..132].copy_from_slice(view);
        block[132..].copy_from_slice(&lanes::INPUT_TAIL);
        let mut given = Vec::with_capacity(others.len());
        for l in 0..others.len() {
            let (me, other) = (keys.me as u8, others[l] as u8);
            block[64..66].copy_from_slice(&if me < other { [me, other] } else { [other, me] });
            states.absorb(l, &block);
            given.push(Vec::with_capacity(room + room / 64 + 1024));
        }
        Pads { states, given, read: [0; LANES] }
    }

    /// The streams F(k_B; label; set-up, B, r, view) of the keys for covers with these numbers.
    pub fn covers(keys: &Keys, label: &str, these: &[usize], r: usize, view: &Digest, room: usize) -> Pads {
        let (mut states, mut block) = (States::new(), [0u8; 8 * WORDS]);
        states.start(&lanes::prefix("KMAC", label));
        block[..5].copy_from_slice(&lanes::KEY_HEAD);
        for l in 0..these.len() {
            block[5..37].copy_from_slice(&keys.covers[these[l]]);
            states.absorb(l, &block);
        }
        states.permute();
        block[..64].copy_from_slice(&keys.name);
        block[68] = r as u8;
        block[69..133].copy_from_slice(view);
        // After 133 bytes of input both bytes of the padding in INPUT_TAIL fall into the last one.
        block[133..].copy_from_slice(&[0, 1, 0x84]);
        let mut given = Vec::with_capacity(these.len());
        for l in 0..these.len() {
            block[64..68].copy_from_slice(&keys.crews[these[l]].to_le_bytes());
            states.absorb(l, &block);
            given.push(Vec::with_capacity(room + 8 * WORDS));
        }
        Pads { states, given, read: [0; LANES] }
    }

    /// The next count bytes of a stream.
    fn next(&mut self, lane: usize, count: usize) -> &[u8] {
        while self.given[lane].len() < self.read[lane] + count {
            self.states.permute();
            for l in 0..self.given.len() {
                let mut block = [0u8; 8 * WORDS];
                for w in 0..WORDS {
                    block[8 * w..8 * w + 8].copy_from_slice(&self.states.words[w][l].to_le_bytes());
                }
                self.given[l].extend_from_slice(&block);
            }
        }
        self.read[lane] += count;
        &self.given[lane][self.read[lane] - count..self.read[lane]]
    }

    /// Adds or subtracts a stream's next pad. Residues follow BelowQ, BelowP, prime::draw or large::draw.
    pub fn add(&mut self, lane: usize, part: &mut Part, add: bool) {
        match part {
            Part::Bytes(x) => {
                let pad = self.next(lane, x.len());
                for i in 0..x.len() {
                    x[i] ^= pad[i];
                }
            }
            Part::Wide(x, n) => {
                let pad = self.next(lane, crate::wire::bytes(x.len(), *n));
                crate::wire::add_wide(x, pad, *n, add);
            }
            Part::Primes(x) => {
                for i in 0..x.len() {
                    let mut pad = lanes::word(self.next(lane, 8), 0);
                    while !prime::fits(pad) {
                        pad = lanes::word(self.next(lane, 8), 0);
                    }
                    pad = prime::reduce(pad as u128);
                    x[i] = if add { prime::add(x[i], pad) } else { prime::sub(x[i], pad) };
                }
            }
            Part::Values(x) => {
                let mut at = 0;
                while at < x.len() {
                    let count = if x.len() - at < RUN { x.len() - at } else { RUN };
                    at += residues(self.next(lane, 3 * count), &mut x[at..at + count], add);
                }
            }
            Part::Large(x) => {
                let mut at = 0;
                while at < x.len() {
                    let string = lanes::word(self.next(lane, 8), 0);
                    if ct::open(string < large::ROOM) {
                        let pad = large::reduce(string as u128);
                        x[at] = if add { large::add(x[at], pad) } else { large::sub(x[at], pad) };
                        at += 1;
                    }
                }
            }
            Part::Short(x) => {
                let mut at = 0;
                while at < x.len() {
                    let count = if x.len() - at < RUN { x.len() - at } else { RUN };
                    at += shorts(self.next(lane, 2 * count), &mut x[at..at + count], add);
                }
            }
        }
    }
}

/// Strings that are read at a time.
const RUN: usize = 64;

/// Moves the first values of x by the strings under q among these, and gives their count.
fn residues(bytes: &[u8], x: &mut [u32], add: bool) -> usize {
    let (mut pad, mut over, mut kept) = ([0u32; RUN], 0, x.len());
    for i in 0..x.len() {
        pad[i] = bytes[3 * i] as u32 | (bytes[3 * i + 1] as u32) << 8 | (bytes[3 * i + 2] as u32 & 127) << 16;
        over |= (Q - 1).wrapping_sub(pad[i]);
    }
    if ct::open(over >> 31) == 1 {
        kept = 0;
        for i in 0..x.len() {
            pad[kept] = pad[i];
            kept += ct::open(pad[i].wrapping_sub(Q) >> 31) as usize;
        }
    }
    if add {
        for i in 0..kept {
            x[i] = ring::add(x[i], pad[i]);
        }
    } else {
        for i in 0..kept {
            x[i] = ring::sub(x[i], pad[i]);
        }
    }
    kept
}

/// The same modulo p, on strings of two bytes.
fn shorts(bytes: &[u8], x: &mut [u32], add: bool) -> usize {
    let (mut pad, mut over, mut kept) = ([0u32; RUN], 0, x.len());
    for i in 0..x.len() {
        pad[i] = bytes[2 * i] as u32 | (bytes[2 * i + 1] as u32 & 3) << 8;
        over |= (fp::MOD - 1).wrapping_sub(pad[i]);
    }
    if ct::open(over >> 31) == 1 {
        kept = 0;
        for i in 0..x.len() {
            pad[kept] = pad[i];
            kept += ct::open(pad[i].wrapping_sub(fp::MOD) >> 31) as usize;
        }
    }
    if add {
        for i in 0..kept {
            x[i] = fp::add(x[i], pad[i]);
        }
    } else {
        for i in 0..kept {
            x[i] = fp::sub(x[i], pad[i]);
        }
    }
    kept
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash;
    use crate::keys::{Long, Terms, deal};

    #[test]
    fn the_streams_of_covers_are_those_of_f() {
        let terms = Terms { n: 7, f: 2, holders: [0; 64], long: Long::Aes, slots: 3 };
        let (keys, view) = (deal(&terms, &[5; 64], &[1; 64]).unwrap().remove(2), [9; 64]);
        let (mut pads, mut bytes) = (Pads::covers(&keys, "cover", &[3, 1], 44, &view, 300), vec![0; 300]);
        let input: [&[u8]; 4] = [&keys.name, &keys.crews[1].to_le_bytes(), &[44], &view];
        hash::prf(&keys.covers[1], "cover", &input).squeeze(&mut bytes);
        let mut part = Part::Bytes(bytes);
        pads.add(1, &mut part, true);
        assert!(matches!(&part, Part::Bytes(x) if x.iter().all(|x| *x == 0)));
    }

    #[test]
    fn the_streams_are_those_of_the_pairs() {
        let keys =
            deal(&Terms { n: 5, f: 2, holders: [0; 64], long: Long::Aes, slots: 1 }, &[5; 64], &[1; 64])
                .unwrap()
                .remove(2);
        let (others, view) = ([0, 1, 3, 4], [9; 64]);
        let mut pads = Pads::new(&keys, &others, 300, &view, 100);
        for (lane, &l) in others.iter().enumerate() {
            let mut s = keys.stream(l, "seed-engine/pad", &[&[44, 1], &view]);
            for count in [5, 9000 * lane + 1, 137] {
                let (mut bytes, mut values) = (vec![0; count], vec![0; count]);
                s.squeeze(&mut bytes);
                hash::residues(&mut s, &mut values);
                let (mut a, mut b) = (Part::Bytes(bytes), Part::Values(values));
                pads.add(lane, &mut a, true);
                pads.add(lane, &mut b, false);
                assert!(matches!(&a, Part::Bytes(x) if x.iter().all(|x| *x == 0)));
                assert!(matches!(&b, Part::Values(x) if x.iter().all(|x| *x == 0)));
                let mut values = vec![0; count];
                fp::residues(&mut s, &mut values);
                let mut c = Part::Short(values);
                pads.add(lane, &mut c, false);
                assert!(matches!(&c, Part::Short(x) if x.iter().all(|x| *x == 0)));
            }
        }
    }
}

//! What the plays on stores share: a store that others can write and cannot read, the guards that a host can put
//! around it, and the judge of a found key.
#![allow(dead_code)]
use mldsa::ring::{add_assign, centre, from_signed, mul, multiply, sub};
use mldsa::round::high_bits;
use mldsa::sample::{challenge, expand_mask};
use mldsa::{Matrix, Poly, PublicKey, Q, Set, Xof, hash};
use std::ops::Range;

/// The unit in which a disk writes.
pub const PAGE: usize = 4_096;
/// The message that no party approves.
pub const NEVER: &[u8] = b"never approved";

/// A write that a crash has cut: the file has its length, and these bytes read as zeros.
pub fn zeroed(bytes: &[u8], hole: Range<usize>) -> Vec<u8> {
    let mut torn = bytes.to_vec();
    torn[hole].fill(0);
    torn
}

/// The first border of a page at or after this place.
pub fn next_page(at: usize) -> usize {
    at.next_multiple_of(PAGE)
}

/// A host's store as a writer meets it. The writer sets bytes, has the host load, and sees whether the load passes.
pub struct Store<L> {
    bytes: Vec<u8>,
    load: L,
}

impl<L: FnMut(&[u8]) -> bool> Store<L> {
    /// The store that holds these bytes, with the host's load.
    pub fn new(bytes: &[u8], load: L) -> Self {
        Store { bytes: bytes.to_vec(), load }
    }

    /// The writer's move: at each place it writes 0, 1, 2, .. until a load passes. It gives the bytes that passed, as far
    /// as it came, and the number of loads.
    pub fn read_blind(&mut self, places: Range<usize>) -> (Vec<u8>, u64) {
        let (mut found, mut loads) = (Vec::new(), 0);
        for at in places {
            let passes = (0..=255).find(|&guess| {
                self.bytes[at] = guess;
                loads += 1;
                (self.load)(&self.bytes)
            });
            let Some(byte) = passes else { break };
            found.push(byte);
        }
        (found, loads)
    }
}

/// The same move at a host that keeps no state between loads. A byte that is found stands as before, so threads share
/// the places, each on a copy of the store, and their loads add up to those of one writer.
pub fn read_blind(bytes: &[u8], load: impl Fn(&[u8]) -> bool + Sync, places: Range<usize>) -> (Vec<u8>, u64) {
    let part = places.len().div_ceil(8);
    let parts = places.clone().step_by(part).map(|from| from..places.end.min(from + part));
    std::thread::scope(|scope| {
        let load = &load;
        let runs =
            Vec::from_iter(parts.map(|part| scope.spawn(move || Store::new(bytes, load).read_blind(part))));
        let (mut found, mut loads) = (Vec::new(), 0);
        for run in runs {
            let (bytes, count) = run.join().unwrap();
            found.extend(bytes);
            loads += count;
        }
        (found, loads)
    })
}

/// A host that stops for good at its first refused load, by a mark that the writer cannot reach.
pub fn stopping(mut load: impl FnMut(&[u8]) -> bool) -> impl FnMut(&[u8]) -> bool {
    let mut stopped = false;
    move |bytes| {
        stopped = stopped || !load(bytes);
        !stopped
    }
}

/// A key of the host, which lies apart from the store and which the writer lacks.
pub struct HostKey(pub [u8; 32]);

impl HostKey {
    fn stream(&self, label: &[u8], input: &[u8], out: &mut [u8]) {
        Xof::kmac256(&self.0, label).with(input).finish_kmac_xof().squeeze(out);
    }

    /// The bytes in the clear, and their tag.
    pub fn tagged(&self, bytes: &[u8]) -> Vec<u8> {
        let mut tag = [0; 32];
        self.stream(b"tag", bytes, &mut tag);
        [bytes, &tag].concat()
    }

    /// The bytes before the tag, if it holds.
    pub fn untagged<'a>(&self, stored: &'a [u8]) -> Option<&'a [u8]> {
        let bytes = &stored[..stored.len() - 32];
        (self.tagged(bytes) == stored).then_some(bytes)
    }

    fn turned(&self, bytes: &[u8]) -> Vec<u8> {
        let mut out = vec![0; bytes.len()];
        self.stream(b"stream", &[], &mut out);
        out.iter_mut().zip(bytes).for_each(|(x, y)| *x ^= y);
        out
    }

    /// The bytes encrypted, and the tag of the encrypted bytes. The key serves one record.
    pub fn sealed(&self, bytes: &[u8]) -> Vec<u8> {
        self.tagged(&self.turned(bytes))
    }

    /// The bytes of such a record, if its tag holds.
    pub fn unsealed(&self, stored: &[u8]) -> Option<Vec<u8>> {
        Some(self.turned(self.untagged(stored)?))
    }
}

/// The judge: whether these values, taken as s1, sign a message that nobody approved for all three stock verifiers.
/// The signer uses s1 and the public key alone, and makes its hints from public values.
pub fn forges(pk: &[u8], s1: &[u32]) -> bool {
    let set = Set::MlDsa65;
    let key = PublicKey::expand(set, pk).unwrap();
    let mu = hash::mu(&key.tr, b"", NEVER).unwrap();
    (0..300).any(|attempt| {
        let (mut z, mut w, mut sig) = ([[0; 256]; 5], [[0; 256]; 6], vec![0; set.sig_len()]);
        expand_mask(set, &harness::seed::fixed("stores/forge", attempt), 0, &mut z);
        z.as_flattened_mut().iter_mut().for_each(|v| *v = from_signed(centre(*v) / 2));
        key.a.times(&z, &mut w);
        let w1 = w.map(|p| high_bits(set, &p));
        let c_tilde = hash::commitment_hash(set, &mu, &w1);
        for (z, s) in z.iter_mut().zip(s1.as_chunks::<256>().0) {
            add_assign(z, &multiply(&challenge(set, &c_tilde), s));
        }
        key.assemble(&c_tilde, &z, &w1, &mut sig) && harness::stock::verifies(pk, b"", NEVER, &sig)
    })
}

fn inverse(x: u32) -> u32 {
    (0..23).rev().fold(1, |r, bit| if (Q - 2) >> bit & 1 == 1 { mul(mul(r, r), x) } else { mul(r, r) })
}

/// s1 from some coefficients of s1 and s2, which stand in one row of 2,816, and t = A s1 + s2. Each known coefficient
/// of s2 is one equation modulo q on the unknown ones of s1. None if the equations do not fix them.
pub fn s1_from(a: &Matrix, t: &[u32], known: &[Option<u32>]) -> Option<Vec<u32>> {
    let times = |v: &[u32]| {
        let mut out: [Poly; 6] = [[0; 256]; 6];
        a.times(v.as_chunks::<256>().0, &mut out);
        out.as_flattened().to_vec()
    };
    let mut s1 = Vec::from_iter(known[..1_280].iter().map(|x| x.unwrap_or(0)));
    let unknown = Vec::from_iter((0..1_280).filter(|&i| known[i].is_none()));
    let (n, part) = (unknown.len(), times(&s1));
    let columns =
        Vec::from_iter(unknown.iter().map(|&i| times(&Vec::from_iter((0..1_280).map(|j| (i == j) as u32)))));
    let row = |k: usize| {
        let right = sub(sub(t[k], known[1_280 + k]?), part[k]);
        Some(Vec::from_iter(columns.iter().map(|c| c[k]).chain([right])))
    };
    let mut rows = Vec::from_iter((0..1_536).filter_map(row).take(n + 8));
    for col in 0..n {
        let pivot = (col..rows.len()).find(|&r| rows[r][col] != 0)?;
        rows.swap(col, pivot);
        let (top, rest) = rows.split_at_mut(col + 1);
        let top = &mut top[col];
        let over = inverse(top[col]);
        top.iter_mut().for_each(|x| *x = mul(*x, over));
        for row in rest {
            let k = row[col];
            row[col..].iter_mut().zip(&top[col..]).for_each(|(x, y)| *x = sub(*x, mul(k, *y)));
        }
    }
    for col in (0..n).rev() {
        let known = (col + 1..n).fold(rows[col][n], |x, j| sub(x, mul(rows[col][j], s1[unknown[j]])));
        s1[unknown[col]] = known;
    }
    Some(s1)
}

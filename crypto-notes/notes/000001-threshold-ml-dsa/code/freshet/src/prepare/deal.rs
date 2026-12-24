//! One dealing: what the dealer makes, and the test that a receiver, or a judge of its complaint, runs on it.
use crate::holding::put_share;
use crate::prepare::label::Link;
use crate::prepare::shape::{
    CHUNK, Group, HIGH_TESTS, KEM_LEN, LEAF_LEN, LOW_TESTS, ONCE_LEN, OPENING_LEN, SEED, Shape, VIEW,
};
use crate::prepare::values::{masked_scores, same, weight_count};
use crate::prepare::{label, lot};
use crate::{Abort, Digest, ext};
use mldsa::Set;
use nilas::commit::digest_at;
use range_keys::share::{add_values, blend, lagrange, sub_values};
use range_keys::wire::{equal, get_values, put_values, seed_bytes};
use zeroize::{Zeroize, Zeroizing};

/// The context of the signature on a header.
pub const DEAL: [u8; 12] = *b"freshet/deal";

/// The values of both degrees at one point.
pub struct Points {
    /// Seeds, openings of key lots, the master, rows of the locks and masks.
    pub low: Vec<u32>,
    /// The packed first parts of all lots, and masks.
    pub high: Vec<u32>,
}

/// A dealer's polynomials, by their values at both bases, and the public parts of its lots.
pub struct Dealing {
    /// The rows at zero and at the parties that read a stream.
    pub low: Zeroizing<Vec<Vec<u32>>>,
    /// The rows at the slots and at the same parties.
    pub high: Zeroizing<Vec<Vec<u32>>>,
    /// The digests of the key lots.
    pub digests: Vec<u8>,
    /// The bodies, then the listed openings.
    pub back: Vec<u8>,
}

/// The uniform values that a dealer draws: seeds, master, rows at zero and masks.
pub fn fresh_count(group: &Group, shape: &Shape) -> usize {
    SEED * (shape.lots(group) + 1) + VIEW * shape.views + LOW_TESTS + HIGH_TESTS * group.setting.slots
}

impl Dealing {
    /// Forms all lots, and the rows at zero and at the slots.
    pub fn new(group: &Group, shape: &Shape, sid: &Digest, dealer: u8, fresh: &[u32]) -> Dealing {
        let (lots, width) = (shape.lots(group), group.width());
        let (opened, master) = (shape.openings_at(group), shape.master_at(group));
        let mut zero = vec![0; shape.low(group)];
        let tail = zero.len() - master;
        zero[..opened].copy_from_slice(&fresh[..opened]);
        zero[master..].copy_from_slice(&fresh[opened..opened + tail]);
        let mut high = Zeroizing::new(vec![vec![0; shape.high(group)]; group.setting.slots]);
        for s in 0..group.setting.slots {
            let from = opened + tail + HIGH_TESTS * s;
            high[s][width * lots..].copy_from_slice(&fresh[from..from + HIGH_TESTS]);
        }
        let key = Zeroizing::new(seed_bytes(&zero, master));
        let mut digests = Vec::new();
        let mut back = Vec::new();
        let mut listed = Vec::with_capacity(OPENING_LEN * lots);
        for a in 0..lots {
            let seed = Zeroizing::new(seed_bytes(&zero, SEED * a));
            let formed = lot::form(group, shape, sid, dealer, a, &seed[..], &mut high, width * a);
            back.extend_from_slice(&formed.body);
            if a < shape.key_lots() {
                digests.extend_from_slice(&formed.digest);
                zero[opened + SEED * a..opened + SEED * (a + 1)].copy_from_slice(&formed.drawn.values);
            } else {
                listed.extend_from_slice(&label::listed(sid, dealer, a, &key[..], &formed.drawn.bytes));
            }
        }
        back.extend_from_slice(&listed);
        ct::open_slice(&digests);
        ct::open_slice(&back);
        let mut low = Zeroizing::new(Vec::with_capacity(group.setting.f + 1));
        low.push(zero);
        Dealing { low, high, digests, back }
    }

    /// Appends the rows of a party that reads a stream.
    pub fn add_stream(&mut self, mut stream: Vec<u32>) {
        let at = self.low[0].len();
        self.high.push(stream[at..].to_vec());
        self.low.push(stream[..at].to_vec());
        stream.zeroize();
    }

    /// The points of party l.
    pub fn points(&self, group: &Group, dealer: usize, l: usize) -> Points {
        let low = blend(&self.low, &lagrange(&group.low_base(dealer), l as u32), 0, self.low[0].len());
        let high = blend(&self.high, &lagrange(&group.high_base(dealer), l as u32), 0, self.high[0].len());
        Points { low, high }
    }

    /// Appends the scores at both bases to the front of a header.
    pub fn close(&self, group: &Group, shape: &Shape, sid: &Digest, dealer: u8, header: &mut Vec<u8>) {
        let (low, high) = test_weights(group, shape, sid, dealer, header);
        let mut all = Vec::new();
        for j in 0..self.low.len() {
            masked_scores(&self.low[j], CHUNK, LOW_TESTS, &low, &mut all);
        }
        for j in 0..self.high.len() {
            masked_scores(&self.high[j], group.width(), HIGH_TESTS, &high, &mut all);
        }
        ct::open_slice(&all);
        put_values(header, &all);
    }
}

/// The weights of the tests of both degrees.
fn test_weights(
    group: &Group,
    shape: &Shape,
    sid: &Digest,
    dealer: u8,
    front: &[u8],
) -> (Vec<u32>, Vec<u32>) {
    let low = LOW_TESTS * weight_count(shape.low(group) - LOW_TESTS, CHUNK);
    let high = HIGH_TESTS * weight_count(shape.high(group) - HIGH_TESTS, group.width());
    let all = label::weights(sid, dealer, front, low + high);
    (all[..low].to_vec(), all[low..].to_vec())
}

/// The salt and the packed points of lot a, which its leaf hashes.
pub fn salted(group: &Group, sieve: &Link, high: &[u32], a: usize) -> Zeroizing<Vec<u8>> {
    let mut out = Zeroizing::new(Vec::with_capacity(32 + group.setting.share_len()));
    out.extend_from_slice(&label::grain(sieve, a));
    put_share(&mut out, &high[group.width() * a..group.width() * (a + 1)]);
    out
}

/// The leaves of all lots at one point.
pub fn leaves(group: &Group, shape: &Shape, sieve: &Link, high: &[u32]) -> Vec<u8> {
    let mut out = Vec::with_capacity(LEAF_LEN * shape.lots(group));
    for a in 0..shape.lots(group) {
        out.extend_from_slice(&label::leaf(&sieve[..66], &salted(group, sieve, high, a)));
    }
    ct::open_slice(&out);
    out
}

/// The ciphertext, and the points less the stream unless the receiver reads the stream.
pub fn parcel(ciphertext: &[u8], points: &Points, mut stream: Vec<u32>, streams: bool) -> Vec<u8> {
    let mut out = ciphertext.to_vec();
    if !streams {
        let mut item = Vec::with_capacity(points.low.len() + points.high.len());
        item.extend_from_slice(&points.low);
        item.extend_from_slice(&points.high);
        sub_values(&mut item, &stream);
        ct::open_slice(&item);
        put_values(&mut out, &item);
    }
    stream.zeroize();
    out
}

/// Whether the one-time key with this digest signed the header, and the digests match it. The front has its length.
pub fn sealed(group: &Group, sid: &Digest, i: usize, once: &[u8], front: &[u8]) -> bool {
    let a = group.header_len();
    let b = a + ONCE_LEN;
    let c = a + crate::prepare::shape::SEAL_LEN;
    digest_at(front, 0, &label::digests(&front[c..]))
        && equal(once, &label::key(&front[a..b]))
        && nilas::ext::verify(
            Set::MlDsa87,
            &front[a..b],
            &DEAL,
            &label::header(sid, i as u8, &front[..a]),
            &front[b..c],
        )
}

/// Whether the parcel of l, with the digest of the key of l for this dealer, is the one that the header names.
pub fn named(header: &[u8], l: usize, key: &[u8], parcel: &[u8]) -> bool {
    digest_at(header, 128 + 64 * (l - 1), &label::parcel(key, parcel))
}

/// The values at l of the polynomials through rows of scores.
fn claimed(scores: &[u32], base: &[u32], l: usize) -> Vec<u32> {
    let each = scores.len() / base.len();
    let mut rows = Vec::new();
    for j in 0..base.len() {
        rows.push(scores[each * j..each * (j + 1)].to_vec());
    }
    blend(&rows, &lagrange(base, l as u32), 0, each)
}

fn values(bytes: &[u8], n: usize) -> Result<Vec<u32>, Abort> {
    match get_values(bytes, n) {
        Ok(values) => Ok(values),
        Err(_) => Err(Abort::Malformed),
    }
}

/// The points of l in the dealing of i with link and sieve, if both degree tests and the root pass. Header and parcel have
/// their lengths, and the seed is that of the key of l for this dealer.
pub fn receive(
    group: &Group,
    shape: &Shape,
    sid: &Digest,
    i: usize,
    l: usize,
    header: &[u8],
    parcel: &[u8],
    seed: &[u8; 64],
) -> Result<(Points, Link, Link), Abort> {
    let scores = values(&header[group.scores_at()..], group.scores())?;
    let cut = LOW_TESTS * (group.setting.f + 1);
    let mut expected = claimed(&scores[..cut], &group.low_base(i), l);
    expected.extend_from_slice(&claimed(&scores[cut..], &group.high_base(i), l));
    let secret = Zeroizing::new(ext::unseal(seed, &parcel[..KEM_LEN]));
    let count = shape.low(group) + shape.high(group);
    let mut all = Zeroizing::new(label::stream(sid, i as u8, l as u8, &secret, count));
    if !group.streams(i, l) {
        add_values(&mut all, &values(&parcel[KEM_LEN..], count)?);
    }
    let at = shape.low(group);
    let (low, high) = test_weights(group, shape, sid, i as u8, &header[..group.scores_at()]);
    let mut found = Vec::new();
    masked_scores(&all[..at], CHUNK, LOW_TESTS, &low, &mut found);
    masked_scores(&all[at..], group.width(), HIGH_TESTS, &high, &mut found);
    let link = Zeroizing::new(label::link(sid, i as u8, l as u8, &secret));
    let sieve = Zeroizing::new(label::sieve(sid, i as u8, l as u8, &secret));
    let root = label::root(&leaves(group, shape, &sieve, &all[at..]));
    let place = group.roots_at() + LEAF_LEN * (l - 1);
    if same(&found, &expected) && equal(&root, &header[place..place + LEAF_LEN]) {
        Ok((Points { low: all[..at].to_vec(), high: all[at..].to_vec() }, *link, *sieve))
    } else {
        Err(Abort::Dealers)
    }
}

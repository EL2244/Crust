//! Tags, pads and streams under pair keys, for the steps that the channel of moulin-mpc does not cover. Each is
//! KMACXOF256 under a key of this design, with a label for its use.
use crate::lanes::LANES;
use crate::member::Member;
use crate::zq::Zq;
use crate::zq::many::{self, Start};
use glaze::draw::Draw;
use mldsa::keccak::{Stream, Xof};
use moulin_core::field::{Fp, P};
use moulin_core::secret::Secret;
use zeroize::Zeroizing;

/// A digest of 64 bytes.
pub type Digest = [u8; 64];
/// Bytes of a tag.
pub const TAG: usize = 32;

/// The members of a run, this party's place among them, and its keys with them.
pub struct Pairs {
    /// The numbers of the members, rising.
    pub set: Vec<usize>,
    /// The own place.
    pub place: usize,
    keys: Zeroizing<Vec<[u8; 32]>>,
}

/// A uniform value modulo P: the low 44 bits of six bytes, drawn again at P or above. The count of tries shows.
pub fn draw_p(s: &mut Stream) -> Fp {
    let mut b = Zeroizing::new([0u8; 8]);
    loop {
        s.squeeze(&mut b[..6]);
        let x = u64::from_le_bytes(*b) & ((1 << 44) - 1);
        if ct::open(x < P) {
            return Fp::reduce(x);
        }
    }
}

fn absorb_parts(x: &mut Xof, parts: &[&[u8]], from: usize) {
    if from < parts.len() {
        x.absorb_string(parts[from]);
        absorb_parts(x, parts, from + 1);
    }
}

/// The two numbers in this order, or in the other one.
fn ordered<T>(first: bool, a: T, b: T) -> [T; 2] {
    if first { [a, b] } else { [b, a] }
}

/// The sum, or the difference.
#[inline(always)]
fn moved_q(add: bool, a: Zq, b: Zq) -> Zq {
    if add { a + b } else { a - b }
}

#[inline(always)]
fn moved_p(add: bool, a: Fp, b: Fp) -> Fp {
    if add { a + b } else { a - b }
}

/// Adds the draws of a stream, or takes them off.
fn add_draws(mut s: Stream, add: bool, values: &mut [Fp]) {
    for i in 0..values.len() {
        let x = draw_p(&mut s);
        values[i] = moved_p(add, values[i], x);
    }
}

/// Streams that are read side by side, and whether each is added.
struct Lanes {
    starts: Vec<Start>,
    adds: Vec<bool>,
}

impl Lanes {
    fn add(self, x: &mut [Zq], values: &mut [Zq]) {
        let count = values.len();
        many::fill(&self.starts, count, x);
        for l in 0..self.adds.len() {
            for i in 0..count {
                values[i] = moved_q(self.adds[l], values[i], x[l * count + i]);
            }
        }
    }
}

impl Pairs {
    /// The keys toward a rising set that holds the member.
    pub fn new(member: &Member, set: &[usize]) -> Pairs {
        let (mut keys, mut place) = (Zeroizing::new(vec![[0u8; 32]; set.len()]), 0);
        for l in 0..set.len() {
            if set[l] == member.party() {
                place = l;
            } else {
                Draw::new("glaze-lasting/pair", &[member.pair(set[l])]).fill(&mut keys[l]);
            }
        }
        Pairs { set: set.to_vec(), place, keys }
    }

    /// The keys of the channel of moulin-mpc, by place, as in a pool of the joined form.
    pub fn channel_keys(member: &Member, set: &[usize]) -> Secret<Vec<u8>> {
        let mut keys = Secret::new(vec![0u8; 32 * set.len()]);
        for l in 0..set.len() {
            if set[l] != member.party() {
                Draw::new("glaze-joined/engine-pair", &[member.pair(set[l])])
                    .fill(&mut keys[32 * l..32 * (l + 1)]);
            }
        }
        keys
    }

    /// The count of members.
    pub fn len(&self) -> usize {
        self.set.len()
    }

    /// Whether there is none.
    #[cfg(feature = "lab")]
    pub fn is_empty(&self) -> bool {
        self.set.is_empty()
    }

    /// The own number.
    pub fn party(&self) -> usize {
        self.set[self.place]
    }

    /// The stream under the key with the member at place other, on two numbers of parties and these parts.
    pub fn stream(&self, other: usize, label: &str, numbers: [usize; 2], parts: &[&[u8]]) -> Stream {
        let mut x = Xof::kmac256(&self.keys[other], label.as_bytes());
        x.absorb_string(&[numbers[0] as u8, numbers[1] as u8]);
        absorb_parts(&mut x, parts, 0);
        x.finish_kmac_xof()
    }

    /// The stream that both ends of a pair read for a share of zero: the lower number comes first.
    fn both(&self, other: usize, label: &str, parts: &[&[u8]]) -> Stream {
        let (a, b) = (self.party(), self.set[other]);
        self.stream(other, label, ordered(a < b, a, b), parts)
    }

    /// Adds the own share of zero modulo Q: each stream is added toward higher places and taken off toward lower ones.
    pub fn add_zero_q(&self, label: &str, parts: &[&[u8]], values: &mut [Zq]) {
        let mut x = Secret::new(vec![Zq::ZERO; LANES * values.len()]);
        self.add_runs(0, label, parts, &mut x, values);
    }

    /// The partners from number LANES run on, LANES at a time.
    fn add_runs(&self, run: usize, label: &str, parts: &[&[u8]], x: &mut [Zq], values: &mut [Zq]) {
        if run < (self.len() - 1).div_ceil(LANES) {
            let mut lanes = Lanes { starts: Vec::with_capacity(LANES), adds: Vec::with_capacity(LANES) };
            self.starts(LANES * run, LANES * (run + 1), label, parts, &mut lanes);
            lanes.add(x, values);
            self.add_runs(run + 1, label, parts, x, values);
        }
    }

    /// The streams with the partners from number k up to end.
    fn starts(&self, k: usize, end: usize, label: &str, parts: &[&[u8]], lanes: &mut Lanes) {
        let other = k + (k >= self.place) as usize;
        if k < end && other < self.len() {
            let (own, far, above) = (self.party() as u8, self.set[other] as u8, self.place < other);
            let numbers = ordered(above, own, far);
            lanes.starts.push(Start::new(Some(&self.keys[other]), label, &numbers, parts));
            lanes.adds.push(above);
            self.starts(k + 1, end, label, parts, lanes);
        }
    }

    /// The same modulo P.
    pub fn add_zero_p(&self, label: &str, parts: &[&[u8]], values: &mut [Fp]) {
        self.add_from(0, label, parts, values);
    }

    /// The members from place other on.
    fn add_from(&self, other: usize, label: &str, parts: &[&[u8]], values: &mut [Fp]) {
        if other < self.len() {
            self.add_one(other, label, parts, values);
            self.add_from(other + 1, label, parts, values);
        }
    }

    fn add_one(&self, other: usize, label: &str, parts: &[&[u8]], values: &mut [Fp]) {
        if other != self.place {
            add_draws(self.both(other, label, parts), self.place < other, values);
        }
    }

    /// The tag on a message to the member at place other, or from it. The context names run and step.
    pub fn tag(&self, other: usize, to_other: bool, step: u8, context: &[u8], message: &[u8]) -> [u8; TAG] {
        let (own, far, mut out) = (self.party(), self.set[other], [0u8; TAG]);
        let numbers = if to_other { [own, far] } else { [far, own] };
        self.stream(other, "glaze-lasting/tag", numbers, &[&[step], context, message]).squeeze(&mut out);
        out
    }

    /// Appends a message to the member at place other, and then its tag.
    pub fn hand(&self, other: usize, step: u8, context: &[u8], message: &[u8], out: &mut Vec<u8>) {
        out.extend_from_slice(message);
        out.extend_from_slice(&self.tag(other, true, step, context, message));
    }

    /// The message in bytes from the member at place other, if its tag holds. The verdict is opened.
    pub fn handed<'a>(&self, other: usize, step: u8, context: &[u8], bytes: &'a [u8]) -> Option<&'a [u8]> {
        let cut = bytes.len().checked_sub(TAG)?;
        let due = self.tag(other, false, step, context, &bytes[..cut]);
        if moulin_mpc::channel::same(&due, &bytes[cut..]) { Some(&bytes[..cut]) } else { None }
    }
}

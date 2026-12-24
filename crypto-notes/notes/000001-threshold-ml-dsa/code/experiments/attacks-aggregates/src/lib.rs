//! A second accepted aggregate, made from a first one with no key and no signature.
//!
//! A proof starts with a block of nonces. Its last nonce stands before the last challenge, and no word of the
//! prover follows that challenge. The last equation of an honest proof holds at every value of the challenge,
//! so each nonce that passes the grinding gives an accepted object.

/// The width in bits of each of the last two nonces: Pow(2) is Nonce(15), of 15 + 5 bits.
pub const WIDTH: usize = 20;
/// The bytes of the last round of a proof: two elements of two words each.
pub const LAST_ROUND: usize = 32;

/// The block of nonces in an object: its first byte and its count of bits.
pub type Block = (usize, usize);

/// The place of one nonce in an object, as its first bit.
#[derive(Clone, Copy)]
pub struct Nonce(usize);
impl Nonce {
    /// The nonce that has back others after it, in a block of the given bits that starts at the given byte.
    pub fn from_end(block: usize, bits: usize, back: usize) -> Nonce {
        Nonce(8 * block + bits - (back + 1) * WIDTH)
    }
    /// The value in the object.
    pub fn read(self, object: &[u8]) -> usize {
        let bit = |i: usize| usize::from(object[(self.0 + i) / 8] >> ((self.0 + i) % 8) & 1) << i;
        (0..WIDTH).map(bit).sum()
    }
    /// The object with another value.
    pub fn with(self, object: &[u8], value: usize) -> Vec<u8> {
        let (mut out, change) = (object.to_vec(), value ^ self.read(object));
        for i in 0..WIDTH {
            out[(self.0 + i) / 8] ^= ((change >> i & 1) as u8) << ((self.0 + i) % 8)
        }
        out
    }
    /// Tries the values after the one in the object, in turn, and returns the first that is wanted with the
    /// count of trials. The threads change the time and not the result.
    pub fn next(self, object: &[u8], wanted: impl Fn(&[u8]) -> bool + Sync) -> Option<(usize, usize)> {
        let threads = std::thread::available_parallelism().map_or(1, usize::from);
        let (now, all, wanted) = (self.read(object), 1 << WIDTH, &wanted);
        let value = move |trial: usize| (now + trial) % all;
        (1..all).step_by(1024).find_map(|from| {
            let part = move |t: usize| {
                let mut trials = (from + t..all.min(from + 1024)).step_by(threads);
                trials.find(|trial| wanted(&self.with(object, value(*trial))))
            };
            let found = std::thread::scope(|s| {
                let parts: Vec<_> = (0..threads).map(|t| s.spawn(move || part(t))).collect();
                parts.into_iter().filter_map(|p| p.join().unwrap()).min()
            });
            found.map(|trial| (value(trial), trial))
        })
    }
}

/// What a check says of an object.
#[derive(Clone, Debug, PartialEq)]
pub enum Verdict {
    /// It is accepted, with these signers.
    Signers(Vec<usize>),
    /// A nonce fails its grinding.
    Grinding,
    /// The proof ends too soon.
    Short,
    /// Another check refuses it.
    Refused(String),
}

/// A check of an object on a message.
pub type Checker = Box<dyn Fn(&[u8], &[u8]) -> Verdict + Sync>;

/// The move: another value of the last nonce. Returns the new object and the count of trials.
pub fn last_nonce(
    object: &[u8],
    (block, bits): Block,
    check: impl Fn(&[u8]) -> Verdict + Sync,
) -> (Vec<u8>, usize) {
    let last = Nonce::from_end(block, bits, 0);
    let (value, trials) = last.next(object, |x| check(x) != Verdict::Grinding).unwrap();
    (last.with(object, value), trials)
}

/// The control: another value of the nonce before the last, and then a last nonce that passes after it, with
/// the words of the last round kept. With that round cut off, a proof shows whether the first nonce passes.
pub fn nonce_before(object: &[u8], (block, bits): Block, check: impl Fn(&[u8]) -> Verdict + Sync) -> Vec<u8> {
    let (before, cut) = (Nonce::from_end(block, bits, 1), &object[..object.len() - LAST_ROUND]);
    let (value, _) = before.next(cut, |x| check(x) == Verdict::Short).unwrap();
    last_nonce(&before.with(object, value), (block, bits), check).0
}

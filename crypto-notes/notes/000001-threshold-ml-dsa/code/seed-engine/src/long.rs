//! Long streams. A seed, a use and a name (of a batch, attempt or step) give a key for blocks of 16 bytes.
use crate::Set;
use crate::ext::Block;
use crate::ext::Cipher;
use crate::ext::Sink;
use crate::fp;
use crate::hash;
use crate::hash::Digest;
use crate::hash::Key;
use crate::keys::Long;
use crate::lanes;
use crate::lanes::LANES;
use crate::lanes::Lanes;
use crate::lanes::States;
use crate::lanes::WORDS;
use crate::prime;
use crate::program::Use;
use mldsa::Q;
use zeroize::Zeroize;

/// The blocks of a page.
pub const PAGE: usize = 68;
/// The spare blocks of AES that are made at once.
const SIDE: usize = 64;

/// The key of a long stream. AES takes its first half, and whitening the rest.
pub type Kappa = [u8; 64];

/// Whether a form takes the cipher, the cipher of a stream, and the form in a branch for the cipher.
#[cfg(not(feature = "whitened"))]
macro_rules! aes {
    ($long:expr) => {
        $long == Long::Aes
    };
    ($long:expr, $key:expr) => {
        Cipher::new(&$key[..32])
    };
    (form $long:expr) => {
        Long::Aes
    };
}
#[cfg(feature = "whitened")]
macro_rules! aes {
    ($long:expr) => {
        $long != Long::Keccak
    };
    ($long:expr, $key:expr) => {
        Cipher::of($long == Long::Whitened, &$key)
    };
    (form $long:expr) => {
        $long
    };
}
pub(crate) use aes;

/// The state of KMAC after the label of a use.
pub(crate) fn prefix(stream: Use) -> [u64; 25] {
    match stream {
        Use::Source => lanes::prefix("KMAC", "seed-engine/source"),
        Use::Mask => lanes::prefix("KMAC", "seed-engine/mask"),
        Use::Blind => lanes::prefix("KMAC", "seed-engine/blind"),
        Use::Release => lanes::prefix("KMAC", "seed-engine/release"),
        Use::RunMask => lanes::prefix("KMAC", "seed-engine/runmask"),
        Use::RunBlind => lanes::prefix("KMAC", "seed-engine/runblind"),
    }
}

/// For each seed the first 64 bytes of F(seed; the label of the stream; set-up, set, rid), with the set in four bytes.
/// The key fills one block of the sponge, and so does the input.
pub fn keys(seeds: &[Key], sets: &[Set], stream: Use, setup: &Digest, rid: &Digest) -> Vec<Kappa> {
    let (start, mut states) = (prefix(stream), States::new());
    let (mut out, mut key, mut input) = (vec![[0; 64]; seeds.len()], [0u8; 136], [0u8; 136]);
    key[..5].copy_from_slice(&lanes::KEY_HEAD);
    input[..64].copy_from_slice(setup);
    input[68..132].copy_from_slice(rid);
    input[132..].copy_from_slice(&lanes::INPUT_TAIL);
    let mut at = 0;
    while at < seeds.len() {
        let here = if seeds.len() - at < LANES { seeds.len() - at } else { LANES };
        states.start(&start);
        for l in 0..here {
            key[5..37].copy_from_slice(&seeds[at + l]);
            states.absorb(l, &key);
        }
        states.permute();
        for l in 0..here {
            input[64..68].copy_from_slice(&sets[at + l].to_le_bytes());
            states.absorb(l, &input);
        }
        states.permute();
        for l in 0..here {
            for w in 0..8 {
                out[at + l][8 * w..8 * w + 8].copy_from_slice(&states.words[w][l].to_le_bytes());
            }
        }
        at += LANES;
    }
    key.zeroize();
    out
}

/// A reader of long streams. With AES block i is the encryption of i in 16 bytes. With Keccak it is block i mod 68 of
/// page i / 68, the first 1,088 bytes of cSHAKE256 under seed-engine/long on the key and the number of the page in 16
/// bytes.
pub struct Reader {
    long: Long,
    start: [u64; 25],
    states: States,
    pages: Vec<u8>,
    numbers: Vec<Block>,
    blocks: Vec<Block>,
}

/// A sink for strings, which lists those that it refuses.
pub trait Strings: Sink {
    /// The refused strings of the run, counted from its start.
    fn refused(&self) -> &[usize];
    /// Takes the residue that replaces the i-th refused string.
    fn replace(&mut self, i: usize, x: u32);
    /// Whether the strings are read modulo p.
    const SHORT: bool;
}

/// The first string of four bytes whose low 23 bits lie under q, or whose low ten bits lie under p if short is set. Time
/// shows how many were refused.
pub(crate) fn first_good(bytes: &[u8], short: bool) -> Option<u32> {
    let (mut out, mut at) = (None, 0);
    let (bits, end) = if short { (1023, fp::MOD) } else { ((1 << 23) - 1, Q) };
    while at < bytes.len() {
        let x = u32::from_le_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]]) & bits;
        at += 4;
        if ct::open(x < end) {
            out = Some(x);
            at = bytes.len();
        }
    }
    out
}

impl Drop for Reader {
    fn drop(&mut self) {
        self.pages.zeroize();
        self.blocks.zeroize();
    }
}

impl Reader {
    /// For a form of streams.
    pub fn new(long: Long) -> Reader {
        let mut start = lanes::prefix("", "seed-engine/long");
        // cSHAKE's padding after 80 bytes of input, which is the same for all pages.
        start[10] ^= 0x04;
        start[16] ^= 0x80 << 56;
        let (numbers, blocks) = (vec![[0; 16]; SIDE], vec![[0; 16]; SIDE]);
        Reader { long, start, states: States::new(), pages: vec![0; 16 * PAGE * LANES], numbers, blocks }
    }

    /// The blocks of words or of strings that are best read at once, from a multiple of this number on.
    pub fn chunk(&self, strings: bool) -> usize {
        let half = if aes!(self.long) { 960 } else { 16 * PAGE };
        if strings { half } else { 2 * half }
    }

    /// Makes the pages with these numbers, low word first, up to a number of blocks of the sponge.
    fn turn(&mut self, key: &Kappa, low: &Lanes, high: u64, blocks: usize) {
        self.states.start(&self.start);
        for l in 0..LANES {
            for w in 0..8 {
                self.states.words[w][l] ^= lanes::word(key, w);
            }
            self.states.words[8][l] ^= low[l];
            self.states.words[9][l] ^= high;
        }
        for b in 0..blocks {
            self.states.permute();
            for l in 0..LANES {
                let page = &mut self.pages[16 * PAGE * l + 8 * WORDS * b..][..8 * WORDS];
                for w in 0..WORDS {
                    page[8 * w..8 * w + 8].copy_from_slice(&self.states.words[w][l].to_le_bytes());
                }
            }
        }
    }

    /// Hands count blocks of the stream from block first on to the sink. The caller wipes the stack.
    pub fn pour<S: Sink>(&mut self, key: &Kappa, first: usize, count: usize, sink: &mut S) {
        if aes!(self.long) {
            aes!(self.long, *key).pour(first as u64, count, sink);
        } else {
            let mut done = 0;
            while done < count {
                let skip = (first + done) % PAGE;
                let here =
                    if count - done < PAGE * LANES - skip { count - done } else { PAGE * LANES - skip };
                let reach = if skip + here < PAGE { skip + here } else { PAGE };
                let mut numbers = [0; LANES];
                for l in 0..LANES {
                    numbers[l] = ((first + done) / PAGE + l) as u64;
                }
                self.turn(key, &numbers, 0, (2 * reach).div_ceil(WORDS));
                sink.take(done, &self.pages[16 * skip..16 * (skip + here)]);
                done += here;
            }
        }
    }
}

impl Reader {
    /// The same as pour, and then the spares of the refused strings.
    pub fn pour_strings<S: Strings>(&mut self, key: &Kappa, first: usize, count: usize, sink: &mut S) {
        let (mut done, first_string) = (0, first * if S::SHORT { 12 } else { 4 });
        if aes!(self.long) {
            let cipher = aes!(self.long, *key);
            cipher.pour(first as u64, count, sink);
            while done < sink.refused().len() {
                let here =
                    if sink.refused().len() - done < SIDE { sink.refused().len() - done } else { SIDE };
                for i in 0..here {
                    let at = first_string + sink.refused()[done + i];
                    self.numbers[i] = ((1 + 8 * S::SHORT as u128) << 64 | at as u128).to_le_bytes();
                }
                cipher.encrypt(&self.numbers[..here], &mut self.blocks[..here]);
                for i in 0..here {
                    let at = first_string + sink.refused()[done + i];
                    match first_good(&self.blocks[i], S::SHORT) {
                        Some(x) => sink.replace(done + i, x),
                        None => sink.replace(done + i, spare(aes!(form self.long), key, at, S::SHORT)),
                    }
                }
                done += here;
            }
        } else {
            self.pour(key, first, count, sink);
            while done < sink.refused().len() {
                let here =
                    if sink.refused().len() - done < LANES { sink.refused().len() - done } else { LANES };
                let mut numbers = [0; LANES];
                for l in 0..here {
                    numbers[l] = (first_string + sink.refused()[done + l]) as u64;
                }
                self.turn(key, &numbers, 1 + S::SHORT as u64, 1);
                for l in 0..here {
                    let page = &self.pages[16 * PAGE * l..][..128];
                    sink.replace(done + l, first_good(page, S::SHORT).unwrap_or(0));
                }
                done += here;
            }
        }
    }
}

/// The residue that takes the place of the refused string number at (counted in strings of four bytes from the start of
/// the stream): the first good one of 32 spare strings, or 0. With AES the spare strings fill the
/// blocks 2^64 a + at for a = 1 to 8, and with Keccak the first 128 bytes of page 2^64 + at. Modulo p, at counts strings of
/// ten bits, a runs from 9 to 16 and the page is 2^65 + at. Time shows how many were refused.
pub fn spare(long: Long, key: &Kappa, at: usize, short: bool) -> u32 {
    let mut held = [[0u8; 16]; 8];
    spares(long, key, at, short, &mut held);
    let out = first_good(held.as_flattened(), short).unwrap_or(0);
    held.zeroize();
    out
}

/// The string that takes the place of a refused string of eight bytes, which starts at string number at of four bytes:
/// the first of the 16 spares under ROOM, or 0.
pub fn spare_wide(long: Long, key: &Kappa, at: usize) -> u64 {
    spare_under(long, key, at, prime::ROOM)
}

/// The same under another bound.
pub fn spare_under(long: Long, key: &Kappa, at: usize, room: u64) -> u64 {
    let mut held = [[0u8; 16]; 8];
    spares(long, key, at, false, &mut held);
    let out = first_wide(held.as_flattened(), room);
    held.zeroize();
    out
}

/// The first string of eight bytes under room, or 0.
fn first_wide(bytes: &[u8], room: u64) -> u64 {
    let (mut out, mut i) = (0, 0);
    while i < bytes.len() / 8 {
        let x = lanes::word(bytes, i);
        i += 1;
        if ct::open(x < room) {
            (out, i) = (x, bytes.len());
        }
    }
    out
}

fn spares(long: Long, key: &Kappa, at: usize, short: bool, held: &mut [Block; 8]) {
    match long {
        Long::Aes => {
            let mut counters = [[0u8; 16]; 8];
            for a in 0..8 {
                counters[a] = ((a as u128 + 1 + 8 * short as u128) << 64 | at as u128).to_le_bytes();
            }
            Cipher::new(&key[..32]).encrypt(&counters, held);
        }
        #[cfg(feature = "whitened")]
        Long::Whitened => {
            let counters: [Block; 8] = core::array::from_fn(|a| {
                ((a as u128 + 1 + 8 * short as u128) << 64 | at as u128).to_le_bytes()
            });
            Cipher::of(true, key).encrypt(&counters, held);
        }
        Long::Keccak => {
            let number = ((1 + short as u128) << 64 | at as u128).to_le_bytes();
            hash::oracle("seed-engine/long", &[key, &number]).squeeze(held.as_flattened_mut());
        }
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    /// All forms of this build.
    #[cfg(not(feature = "whitened"))]
    pub const FORMS: [Long; 2] = [Long::Aes, Long::Keccak];
    #[cfg(feature = "whitened")]
    pub const FORMS: [Long; 3] = [Long::Aes, Long::Keccak, Long::Whitened];

    /// Blocks of a stream, by the definition.
    pub fn plain(long: Long, key: &Kappa, first: usize, count: usize) -> Vec<[u8; 16]> {
        let mut out = vec![[0u8; 16]; count + 2 * PAGE];
        if aes!(long) {
            let numbers: Vec<_> = (first..first + count).map(|i| (i as u128).to_le_bytes()).collect();
            aes!(long, *key).encrypt(&numbers, &mut out[..count]);
            return out[..count].to_vec();
        }
        for (p, page) in out.chunks_mut(PAGE).enumerate() {
            let number = ((first / PAGE + p) as u128).to_le_bytes();
            hash::oracle("seed-engine/long", &[key, &number]).squeeze(page.as_flattened_mut());
        }
        out[first % PAGE..][..count].to_vec()
    }

    impl Sink for Vec<u8> {
        fn take(&mut self, at: usize, bytes: &[u8]) {
            assert_eq!(self.len(), 16 * at);
            self.extend_from_slice(bytes);
        }
    }

    #[test]
    fn aes_gives_the_example_of_its_standard() {
        let (key, mut out): (Vec<u8>, _) = ((0..32).collect(), [[0u8; 16]]);
        Cipher::new(&key).encrypt(&[core::array::from_fn(|i| 0x11 * i as u8)], &mut out);
        assert_eq!(harness::hex(&out[0]), "8ea2b7ca516745bfeafc49904b496089");
    }

    #[test]
    fn the_reader_follows_the_definition() {
        let key = core::array::from_fn(|i| 3 * i as u8);
        for long in [Long::Aes, Long::Keccak] {
            let mut reader = Reader::new(long);
            for (first, len) in
                [(0, 1), (1, 1), (8, 1), (67, 2), (68, 68), (5, 700), (271, 1100), (1 << 33, 3000)]
            {
                let mut got = Vec::new();
                reader.pour(&key, first, len, &mut got);
                assert_eq!(got, plain(long, &key, first, len).as_flattened());
            }
        }
    }

    #[cfg(feature = "whitened")]
    #[test]
    fn whitened_blocks_follow_the_definition() {
        let key: Kappa = core::array::from_fn(|i| 251 - 3 * i as u8);
        let half = |i: usize| lanes::word(&key, i) as u128;
        let block = |i: u128| {
            let low = (i as u64).wrapping_add(half(4) as u64) as u128;
            let mut out = [[0; 16]];
            Cipher::new(&key[..32]).encrypt(&[((i >> 64 ^ half(5)) << 64 | low).to_le_bytes()], &mut out);
            (u128::from_le_bytes(out[0]) ^ (half(7) << 64 | half(6))).to_le_bytes()
        };
        // The low half passes 2^64 in the last run, with no carry.
        let turn = (half(4) as u64).wrapping_neg() as usize - 5;
        for (first, len) in [(0, 1), (5, 700), (1 << 33, 3000), (turn, 40)] {
            let (mut got, want): (_, Vec<_>) =
                (Vec::new(), (first..first + len).map(|i| block(i as u128)).collect());
            Reader::new(Long::Whitened).pour(&key, first, len, &mut got);
            assert!(got == want.as_flattened() && plain(Long::Whitened, &key, first, len) == want);
            assert!(plain(Long::Aes, &key, first, len) != want);
        }
        for short in [false, true] {
            let mut held = [[0; 16]; 8];
            spares(Long::Whitened, &key, 77, short, &mut held);
            assert_eq!(held, core::array::from_fn(|a| block((a as u128 + 1 + 8 * short as u128) << 64 | 77)));
            let mut all = [&held[..], &plain(Long::Whitened, &key, 77, 1)].concat();
            all.sort_unstable();
            all.dedup();
            assert_eq!(all.len(), 9);
        }
    }

    #[test]
    fn spare_strings_follow_the_definition() {
        let (key, mut held, mut want) = (core::array::from_fn(|i| 2 * i as u8), [[0; 16]; 8], [[0; 16]; 8]);
        let numbers: Vec<_> = (1..9u128).map(|a| (a * (1 << 64) + 77).to_le_bytes()).collect();
        Cipher::new(&key[..32]).encrypt(&numbers, &mut want);
        spares(Long::Aes, &key, 77, false, &mut held);
        assert_eq!(held, want);
        let numbers: Vec<_> = (9..17u128).map(|a| (a * (1 << 64) + 77).to_le_bytes()).collect();
        Cipher::new(&key[..32]).encrypt(&numbers, &mut want);
        spares(Long::Aes, &key, 77, true, &mut held);
        assert_eq!(held, want);
        spares(Long::Keccak, &key, 77, true, &mut held);
        hash::oracle("seed-engine/long", &[&key, &((2u128 << 64) + 77).to_le_bytes()])
            .squeeze(want.as_flattened_mut());
        assert_eq!(held, want);
        let mut strings = [[1, 0xe0, 0x7f, 0]; 32];
        assert_eq!(first_good(strings.as_flattened(), false), None);
        (strings[30], strings[31]) = ([0, 0xe0, 0xff, 9], [1, 0, 0, 0]);
        assert_eq!(first_good(strings.as_flattened(), false), Some(Q - 1));
        let mut strings = [[253, 3, 0, 0]; 32];
        assert_eq!(first_good(strings.as_flattened(), true), None);
        strings[31] = [252, 255, 9, 9];
        assert_eq!(first_good(strings.as_flattened(), true), Some(1020));
        let mut strings = [prime::ROOM.to_le_bytes(); 16];
        assert_eq!(first_wide(strings.as_flattened(), prime::ROOM), 0);
        (strings[14], strings[15]) = ((prime::ROOM - 1).to_le_bytes(), [1; 8]);
        assert_eq!(first_wide(strings.as_flattened(), prime::ROOM), prime::ROOM - 1);
        let numbers = [((1u128 << 64) + 77).to_le_bytes()];
        Cipher::new(&key[..32]).encrypt(&numbers, &mut want[..1]);
        assert_eq!(spare_wide(Long::Aes, &key, 77), lanes::word(&want[0], 0));
        hash::oracle("seed-engine/long", &[&key, &numbers[0]]).squeeze(&mut want[0]);
        assert_eq!(spare_wide(Long::Keccak, &key, 77), lanes::word(&want[0], 0));
    }

    #[test]
    fn keys_come_from_kmac() {
        let (seeds, sets): (Vec<Key>, Vec<Set>) = (0..19).map(|i| ([i as u8; 32], 1000 * i)).unzip();
        let all = [Use::Source, Use::Mask, Use::Blind, Use::Release];
        for (stream, name) in all.into_iter().zip(["source", "mask", "blind", "release"]) {
            for (i, got) in keys(&seeds, &sets, stream, &[1; 64], &[2; 64]).iter().enumerate() {
                let mut want = [0; 64];
                let input: [&[u8]; 3] = [&[1; 64], &sets[i].to_le_bytes(), &[2; 64]];
                hash::prf(&seeds[i], &format!("seed-engine/{name}"), &input).squeeze(&mut want);
                assert_eq!(*got, want);
            }
        }
    }
}

//! The digest of moraine-flat.md, section 4, and its rounds over F', on slot oracles of random bits.
#![cfg(not(feature = "gf192"))]
include!("kit/name.rs");

use engine::boolean::circuit::Witness;
use flat_prove::Pool;
use flat_prove::SlotOracle;
use flat_prove::primes;
use flat_verify::Form;
use flat_verify::Held;
use flat_verify::fp;
use flat_verify::keys::Key;
use flat_verify::pins::PINS;
use flat_verify::pins::Pin;
use flat_verify::pins::Rounding;
use flat_verify::planes;
use flat_verify::primes as check;
use std::array::from_fn;

/// A small generator of test values.
struct Random(u64);
impl Random {
    fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ self.0 >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ z >> 31
    }
}
/// The first parameter set, with `n` slot bits and the given rounding of the digest.
fn class(n: usize, digest: Rounding) -> &'static Pin {
    Box::leak(Box::new(Pin { n, digest, ..PINS[0] }))
}
/// The digits of slot `j` by digit and coefficient, read from the plane block of the slot oracle.
fn digits(pin: &Pin, c1: &SlotOracle, j: usize) -> Vec<[u64; 256]> {
    let mut out = vec![[0; 256]; 1 << pin.digits().log_count()];
    for p in planes::digits(Form::Whole, pin.digits().bits) {
        for (u, x) in out[p.segment].iter_mut().enumerate() {
            let word = c1.block()[(16 * (p.plane / 4) + u / 16) << pin.n | j];
            *x += (word >> (4 * (u % 16) + p.plane % 4) & 1) * p.weight as u64
        }
    }
    out
}
/// A class, keys of random bytes and a slot oracle whose used plane blocks hold random words.
struct Case {
    pin: &'static Pin,
    held: Held,
    c1: SlotOracle,
}
impl Case {
    fn new(n: usize, s: usize, digest: Rounding) -> Self {
        let mut r = Random(s as u64);
        let keys: Vec<[u8; 1952]> = (0..s).map(|_| from_fn(|_| r.word() as u8)).collect();
        let mut c1 = SlotOracle { words: Witness::new(n, planes::LOG_WORDS), block_at: 0 };
        c1.block_mut().chunks_mut(1 << n).for_each(|row| row[..s].fill_with(|| r.word()));
        Self { pin: class(n, digest), c1, held: Held::hold(&keys, &Pool).unwrap() }
    }
    fn digest(&mut self) -> primes::Digested {
        let keys: Vec<&Key> = self.held.keys().iter().map(|k| &**k).collect();
        primes::digest(self.pin, &keys, &mut self.c1)
    }
}
/// Field `v` of `ct`, each half moved up by its dropped bits.
fn field(pin: &Pin, ct: &[u8], v: usize) -> [u64; 2] {
    let [first, second] = check::kept_bits(pin).map(|b| b as usize);
    let read = |at: usize, n: usize| {
        (0..n).map(|i| u64::from(ct[(at + i) / 8] >> ((at + i) % 8) & 1) << i).sum::<u64>() << (41 - n)
    };
    [read(v * (first + second), first), read(v * (first + second) + first, second)]
}
#[test]
fn each_ciphertext_is_a_sum_of_products() {
    let rounded = [(6, 11), (12, 11), (14, 11)].map(|(n, s)| (n, s, Rounding::Rounded));
    for (n, s, digest) in rounded.into_iter().chain([(14, 9, Rounding::Unrounded)]) {
        let mut c = Case::new(n, s, digest);
        let (digested, pin) = (c.digest(), c.pin);
        let all: Vec<_> = (0..pin.slots(s)).map(|j| digits(pin, &c.c1, j)).collect();
        let fields = (0..pin.digits().ciphertexts()).flat_map(|i| [0, 17, 2048, 4095].map(|v| (i, v)));
        for (i, v) in fields {
            let product = |half: usize, moved: u64| {
                let mut sum = 0;
                for (key, d) in c.held.keys().iter().zip(&all) {
                    let row = key.matrix_half(half);
                    for t in 0..4096 {
                        let digit = d[16 * i + t % 16][t / 16] + moved * (t == 5) as u64;
                        let term = fp::mulp(row[(v + 4096 - t) % 4096], digit);
                        sum = if t <= v { fp::addp(sum, term) } else { fp::subp(sum, term) }
                    }
                }
                sum
            };
            let mut sent = field(pin, &digested.ct, v + 4096 * i);
            let here = |e: &check::ErrorDigit| (e.ciphertext, e.residue) == (i, v % 16);
            for e in check::error_digits(pin).filter(here) {
                sent[e.half] += e.weight * all[s + e.slot][e.digit][v / 16]
            }
            assert_eq!(sent, [product(0, 0), product(1, 0)]);
            assert_ne!(sent[0], product(0, 1));
        }
    }
}
#[cfg(not(feature = "gf128"))]
mod rounds {
    use super::*;
    use flat_prove::writer;
    use flat_verify::Messages;
    use flat_verify::fp::Fp;
    use flat_verify::statement::Hashed;
    use flat_verify::statement::Statement;
    use flat_verify::transcript::Reader;
    use rayon::prelude::*;

    impl Case {
        /// The sum over slots of `w_j` times the matrix of slot `j`'s key, weighed by Om' at the rounds' point.
        fn matrices(&self, r: &check::Rounds, w: &[Fp]) -> Fp {
            let (y, rho) = (check::ring_index(&r.digit, &r.digest.coefficient), r.ring_point);
            let power = |e: usize| (0..e).fold(Fp::ONE, |x, _| x * rho);
            let table = fp::eq_table(&y);
            let step = |b: usize| Fp::ONE - y[b] + y[b] * power(1 << b);
            let (wrap, mut om) = (power(4096) + Fp::ONE, vec![(0..12).map(step).fold(Fp::ONE, |a, b| a * b)]);
            for t in 0..4095 {
                om.push(rho * om[t] - wrap * table[4095 - t])
            }
            let keys = self.held.keys();
            let one = |j: usize| {
                let [a, b] = [0, 1].map(|h| keys[j].matrix_half(h));
                let terms = om.iter().zip(a.iter().zip(&b));
                w[j] * terms.map(|(o, (a, b))| o.scale(*a) + o.scale(*b).times_x()).sum::<Fp>()
            };
            (0..w.len()).into_par_iter().map(one).sum()
        }
        /// Runs the rounds over F' after a cheat, and tests the claim that they leave on the digits.
        fn holds(mut self, cheat: impl FnOnce(&mut SlotOracle, &mut [u8])) -> bool {
            let mut digested = self.digest();
            cheat(&mut self.c1, &mut digested.ct);
            let (pin, messages) = (self.pin, Messages::One(b"m"));
            let (held, indices) = (&self.held, &(0..self.held.keys().len()).collect::<Vec<_>>());
            let bitmap = flat_prove::bitmap(indices.len(), indices);
            let hashed = Hashed::new(&Pool, pin, held, indices, messages, &[], &digested.ct).unwrap();
            let st = Statement::new(pin, held, &bitmap, indices, &[], &digested.ct, &hashed);
            let mut tr = writer::keyed(pin, &st.words());
            let ends = primes::prove(&mut tr, &st, &self.c1, &digested);
            let mut reader = Reader::keyed(pin.byte, &st.words(), &tr.proof);
            let rounds = check::rounds(&mut reader, pin).unwrap();
            reader.finish().unwrap();
            assert_eq!((&ends.ring, &ends.digest), (&rounds.ring, &rounds.digest));
            assert_eq!(ends.digit_bits, pin.digits().bits);
            assert_eq!(ends.digit_weights, fp::eq_table(&rounds.digit));
            let s = indices.len();
            let on_slots = fp::eq_table(&rounds.digest.slot);
            let sum = self.matrices(&rounds, &on_slots[..s]);
            let matrix = check::side_value(pin, &rounds, sum, &on_slots[s..]);
            let claim = check::digest_claim(pin, &rounds, &digested.ct);
            {
                let sides = check::sides(st, &rounds, &Pool).unwrap();
                assert_eq!((sides.side, sides.digest_claim), (matrix, claim))
            }
            let [slots, at] = [&ends.digest.slot, &ends.digest.coefficient].map(|p| fp::eq_table(p));
            let slot = |j: usize| {
                let digit =
                    |(w, x): (&Fp, [u64; 256])| *w * at.iter().zip(x).map(|(e, x)| e.scale(x)).sum::<Fp>();
                let all = ends.digit_weights.iter().zip(digits(pin, &self.c1, j));
                slots[j] * all.map(digit).sum::<Fp>()
            };
            matrix * (0..pin.slots(s)).map(slot).sum::<Fp>() == claim
        }
    }
    #[test]
    fn honest_rounds_pass() {
        for (n, digest) in
            [12, 14].into_iter().flat_map(|n| [(n, Rounding::Rounded), (n, Rounding::Unrounded)])
        {
            for s in [1, 8, 23] {
                let holds = Case::new(n, s, digest).holds(|_, _| ());
                assert!(holds, "{n}, {digest:?}, {s} signers")
            }
        }
    }
    /// Flips plane `plane` of coefficient 3 in slot `slot`.
    fn flip(c1: &mut SlotOracle, plane: usize, slot: usize) {
        let n = c1.words.n;
        c1.block_mut()[(16 * (plane / 4)) << n | slot] ^= 1 << (12 + plane % 4)
    }
    /// Adds `x` to the field of `bits` bits at bit `at` of `ct`, which must stay within the field.
    fn add(ct: &mut [u8], at: usize, bits: usize, x: i64) {
        let value: i64 = (0..bits).map(|b| i64::from(ct[(at + b) / 8] >> ((at + b) % 8) & 1) << b).sum();
        let changed = value ^ (value + x);
        assert!(changed >= 0 && changed < 1 << bits);
        (0..bits).for_each(|b| ct[(at + b) / 8] ^= ((changed >> b & 1) as u8) << ((at + b) % 8))
    }
    #[test]
    fn false_digests_leave_a_false_claim() {
        let cheats: [fn(&mut SlotOracle, &mut [u8]); 10] = [
            |_, ct| ct[0] ^= 1,
            |_, ct| ct[15_872] ^= 1,
            |_, ct| ct[31_743] ^= 0x80,
            |_, ct| ct.rotate_left(15_872),
            |_, ct| {
                let v = (0..4096).find(|v| ct[(31 * v + 22) / 8] >> ((31 * v + 22) % 8) & 1 == 0);
                add(ct, 31 * v.unwrap() + 22, 9, 1);
                add(ct, 31 * (4096 + v.unwrap()), 22, -(1 << 13))
            },
            |c1, _| flip(c1, 63, 6),
            |c1, _| flip(c1, 64, 6),
            |c1, _| flip(c1, 251, 6),
            |c1, _| flip(c1, 0, 13),
            |c1, _| flip(c1, 99, 28),
        ];
        for (i, cheat) in cheats.into_iter().enumerate() {
            assert!(!Case::new(14, 13, Rounding::Rounded).holds(cheat), "cheat {i}")
        }
        let free = |c1: &mut SlotOracle, _: &mut [u8]| flip(c1, 100, 6);
        assert!(Case::new(14, 13, Rounding::Rounded).holds(free));
        let last = |_: &mut SlotOracle, ct: &mut [u8]| ct[17_919] ^= 0x80;
        assert!(!Case::new(12, 13, Rounding::Rounded).holds(last))
    }
}

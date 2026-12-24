//! Links on values that are shared by plain Shamir sharing.
use super::lab::Dropped;
use super::*;
use crate::dealt::relation::tests::{kappa, opened, opened_small, share, share_small};

const ST: Statement = Statement { tr: &[1; 64], party: 3, root: &[2; 64], pool: b"pool" };

struct Case {
    m: usize,
    kappa: [i64; KAPPA],
    bits: Vec<u8>,
    zero: Vec<Fp>,
    d: Draw,
}

impl Case {
    fn new(m: usize) -> Case {
        let (mut d, mut s) = (Draw::new("pingo/test", &[b"link"]), hash::xof("pingo/test", &[b"link"]));
        let bits = (0..m + TESTS).map(|_| s.byte() & 1).collect();
        let zero = (0..sharings(m)).map(|_| Fp::draw(&mut s)).collect();
        Case { m, kappa: kappa(260_197, &mut d), bits, zero, d }
    }

    fn prove(&mut self) -> Vec<u8> {
        prove(ST, &self.kappa, &self.bits, &self.zero, &mut self.d).unwrap()
    }

    /// What t checkers open modulo p, on these twins.
    fn wide(&self, st: Statement, proof: &[u8], twins: &[Fp], t: usize, off: Dropped) -> Ext {
        let (mut s, body) = (hash::xof("pingo/test", &[b"points"]), read(self.m, proof).unwrap());
        let (masks, kappa) = (share(&self.zero, t, &mut s), share(&relation::lift(&self.kappa), t, &mut s));
        let twins = share(twins, t, &mut s);
        let full = |j: usize| point(st, &body, &masks[j], &kappa[j], &twins[j]);
        let part = |j: usize| lab::point(st, &body, &masks[j], &kappa[j], &twins[j], off);
        opened(&(0..t).map(|j| if off == Dropped::default() { full(j) } else { part(j) }).collect::<Vec<_>>())
    }

    /// What they open in L, on these bits.
    fn small(&self, proof: &[u8], bits: &[u8], t: usize) -> Big {
        let twins = share_small(bits, t, &mut hash::xof("pingo/test", &[b"small"]));
        let (body, weights) = (read(self.m, proof).unwrap(), || hash::xof("pingo/test", &[b"weights"]));
        opened_small(
            &(0..t).map(|j| small(ST.tr, ST.party, &body, &twins[j], &mut weights())).collect::<Vec<_>>(),
        )
    }

    /// Whether a proof on these values fails modulo p under all rules and passes without some.
    fn caught(&mut self, twins: &[Fp], split: (&[u8], &[Fp]), off: Dropped) -> bool {
        let skip = Dropped { rows: off.rows, ..Default::default() };
        let mut prove =
            |off| lab::prove(ST, &self.kappa, twins, split, &self.zero, &mut self.d, off).unwrap();
        let (held, dropped) = (prove(skip), prove(off));
        self.wide(ST, &held, twins, 5, Dropped::default()) != Ext::ZERO
            && self.wide(ST, &dropped, twins, 5, off) == Ext::ZERO
    }
}

#[test]
fn vector_sizes() {
    let all = [13, 14, 15, 26, 1625, 13 << 16].map(|m| (width(m), levels(m), sharings(m), body_len(m)));
    let want = [
        (3, 10, 639, 6722),
        (3, 10, 639, 6722),
        (4, 10, 799, 8322),
        (4, 10, 799, 8322),
        (10, 12, 1771, 18_042),
        (19, 20, 3259, 32_922),
    ];
    assert_eq!(all, want);
}

#[test]
fn true_twins_open_to_zero() {
    for (m, t) in [(13, 5), (26, 7), (39, 9), (130, 25), (1625, 5)] {
        let mut case = Case::new(m);
        let (proof, twins, none) = (case.prove(), lift(&case.bits), Dropped::default());
        assert_eq!(proof.len(), body_len(m));
        assert_eq!(
            (case.wide(ST, &proof, &twins, t, none), case.small(&proof, &case.bits, t)),
            (Ext::ZERO, Big::ZERO)
        );
        let others = [
            Statement { tr: &[3; 64], ..ST },
            Statement { party: 4, ..ST },
            Statement { root: &[3; 64], ..ST },
            Statement { pool: b"pond", ..ST },
        ];
        assert!(others.iter().all(|&st| case.wide(st, &proof, &twins, 5, none) != Ext::ZERO));
    }
    // All twins are ones, so that the halves take their largest values.
    let mut case = Case::new(14);
    case.bits.fill(1);
    let proof = case.prove();
    assert_eq!(case.wide(ST, &proof, &lift(&case.bits), 5, Dropped::default()), Ext::ZERO);
}

#[test]
fn vector_of_a_body() {
    assert_eq!(
        harness::hex(&hash::bytes::<16>("pingo/test", &[&Case::new(26).prove()])),
        "0cdf695b0a867257441f8b34ad96bdde"
    );
}

#[test]
fn a_changed_byte_of_a_body_is_caught() {
    let mut case = Case::new(13);
    let (proof, twins) = (case.prove(), lift(&case.bits));
    for at in [0, 19, 20, 4819, 4820, 5779, 5780, 6090, 6092, 6691, 6692, 6721] {
        let mut other = proof.clone();
        other[at] ^= 1;
        assert_ne!(case.wide(ST, &other, &twins, 5, Dropped::default()), Ext::ZERO, "{at}");
    }
    for at in [20, 5770, 6092, 6712] {
        let mut other = proof.clone();
        other[at..at + 10].copy_from_slice(&fp::P.to_le_bytes()[..10]);
        assert_eq!(read(13, &other).err(), Some(Abort::Malformed));
    }
    let mut long = proof.clone();
    long[6091] = 255;
    assert_eq!(read(13, &long).err(), Some(Abort::Test));
    assert!(read(13, &proof[1..]).is_err() && read(26, &proof).is_err());
    assert_eq!(read(13, &[&proof[..], &[0]].concat()).err(), Some(Abort::Malformed));
}

/// The twins differ in one place. True parities of one side fail on the other.
#[test]
fn unequal_twins_are_caught_on_one_side() {
    for place in [0, 12, 13, 172] {
        let mut case = Case::new(13);
        let mut other = case.bits.clone();
        other[place] ^= 1;
        let (proof, twins) = (case.prove(), lift(&case.bits));
        assert_eq!(case.wide(ST, &proof, &twins, 5, Dropped::default()), Ext::ZERO);
        assert_ne!(case.small(&proof, &other, 5), Big::ZERO);
        let ((parities, _), (own, halves)) = (lab::split(ST, &other), lab::split(ST, &case.bits));
        assert!(case.caught(&twins, (&parities, &halves), Dropped { parities: true, ..Default::default() }));
        // Halves that are no bits make each parity true modulo p.
        let (mut rational, half) = (halves.clone(), Fp::small(2).inverse());
        let bit = |p: &[u8], t: usize| Fp::small((p[t / 8] >> (t % 8)) as u64 & 1);
        (0..TESTS).for_each(|t| rational[3 * t] = halves[3 * t] + (bit(&own, t) - bit(&parities, t)) * half);
        assert!(case.caught(&twins, (&parities, &rational), Dropped { bits: true, ..Default::default() }));
    }
}

#[test]
fn twins_that_are_no_bits_and_a_long_kappa_are_caught() {
    let mut case = Case::new(13);
    let (parities, halves) = lab::split(ST, &case.bits);
    let (mut twins, mut moved) = (lift(&case.bits).to_vec(), halves.clone());
    twins[13] = twins[13] + Fp::small(2);
    moved[0] = moved[0] + Fp::ONE;
    assert!(case.caught(&twins, (&parities, &moved), Dropped { bits: true, ..Default::default() }));
    case.kappa[5] = 1 << 40;
    assert_eq!(prove(ST, &case.kappa, &case.bits, &case.zero, &mut case.d).err(), Some(Abort::Own));
    let twins = lift(&case.bits);
    assert!(case.caught(&twins, (&parities, &halves), Dropped { rows: true, ..Default::default() }));
}

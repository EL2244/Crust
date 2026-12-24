use super::super::gf;
use super::*;

thread_local! {
    static SLOW: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

pub fn slow() -> bool {
    SLOW.get()
}

fn deal(t: usize, a: usize, dealer: usize, residues: usize, small: usize) -> Deal {
    Deal::new(t, t / 2, a, &[7; 64], dealer, dealer, 1, 3, residues, small)
}

/// The dealer's values, the root, the parts and the keys of all places.
fn dealt(d: &Deal, a: usize) -> (Made, Vec<Vec<u8>>, Vec<Groups>) {
    let keys: Vec<_> = (0..d.t).map(|p| Groups::dealt(d.t, p, a, b"deal")).collect();
    let made = d.make(&keys[d.dealer]);
    assert_eq!(made.listing.len(), d.listing_len());
    let (root, parts) = d.parts(&made.listing).unwrap();
    assert_eq!(root, made.root);
    (made, parts, keys)
}

#[test]
fn the_rule_for_runs_gives_the_counts_of_the_model() {
    assert_eq!(runs(465, 11, 4), [(4, 3)]);
    assert_eq!(runs(51, 11, 4), [(3, 1)]);
    assert_eq!(runs(25, 11, 4), [(2, 2), (1, 3)]);
    assert_eq!((runs(9, 1, 2), runs(9, 1, 1), runs(0, 3, 2)), (vec![(2, 9)], vec![(1, 9)], vec![]));
    let all = [(462, 1), (462, 2), (465, 4), (465, 6), (1913, 4), (1771, 4)].map(|(n, a)| cost(n, 11, a));
    assert_eq!(all, [5082, 2310, 990, 495, 3960, 3630]);
}

const LARGE: [(usize, usize, usize, usize); 5] =
    [(25, 3, 465, 51), (25, 4, 465, 51), (25, 4, 190, 0), (25, 5, 465, 51), (25, 6, 465, 51)];

#[test]
fn points_lie_on_polynomials_through_the_values() {
    let shapes = [(3, 1, 4, 51), (5, 1, 30, 51), (5, 2, 30, 0), (7, 2, 31, 51), (9, 2, 0, 51), (9, 4, 7, 3)];
    for (t, a, residues, small) in shapes.into_iter().chain(LARGE) {
        let d = deal(t, a, (t + a) % t, residues, small);
        let (made, parts, keys) = dealt(&d, a);
        let point = |p: usize| match p == d.dealer {
            true => Points { residues: made.own.clone(), small: made.own_small.clone() },
            false => d.points(d.drafts(&keys[p]), &made.root, &parts[p]).unwrap(),
        };
        let points: Vec<_> = (0..t).map(point).collect();
        let (f, at) = (t / 2, |p: usize| Fp::small(p as u64));
        let xs: Vec<_> = (1..f + 2).map(at).collect();
        let small_xs: Vec<_> = (1..f as u8 + 2).collect();
        for x in 0..t + 1 {
            let (w, v) = (fp::weights(&xs, at(x)), gf::weights(&small_xs, x as u8));
            let one = |j| (0..f + 1).fold(Fp::ZERO, |y, p| y + w[p] * points[p].residues[j]);
            let want = if x == 0 { &made.zero } else { &points[x - 1].residues };
            assert_eq!(&(0..residues).map(one).collect::<Vec<_>>(), want);
            let two = |j| (0..f + 1).fold(0, |y, p| y ^ gf::mul(v[p], points[p].small[j]));
            assert!(x == 0 || (0..small).map(two).collect::<Vec<_>>() == points[x - 1].small);
        }
        let mut zero: Vec<_> = made.zero.iter().map(|x| x.value()).collect();
        zero.sort_unstable();
        zero.dedup();
        assert_eq!(zero.len(), residues);
        assert!(small < 51 || points[0].small.iter().any(|&x| x != points[0].small[0]));
    }
}

/// Each part of the label changes streams and tree, and the streams of F_p and B have different inputs.
#[test]
fn labels_part_deals() {
    let keys = Groups::dealt(7, 2, 2, b"deal");
    let make = |pid, party, purpose, block| Deal::new(7, 3, 2, &[pid; 64], 2, party, purpose, block, 4, 4);
    let base = make(0, 2, 0, 0).make(&keys);
    assert_eq!(base.zero, make(0, 2, 0, 0).make(&keys).zero);
    for other in [make(1, 2, 0, 0), make(0, 3, 0, 0), make(0, 2, 1, 0), make(0, 2, 0, 1), make(0, 2, 0, 256)]
    {
        let made = other.make(&keys);
        assert!(made.zero != base.zero && made.own_small != base.own_small && made.root != base.root);
        assert_ne!(other.parts(&base.listing).unwrap().0, base.root);
    }
    let d = make(0, 2, 0, 0);
    assert_ne!(d.prime.input, d.binary.input);
}

#[test]
fn a_part_counts_only_under_its_root_and_at_its_place() {
    let d = deal(9, 2, 7, 10, 51);
    let (made, parts, keys) = dealt(&d, 2);
    let take = |p: usize, root: &Digest, part: &[u8]| d.points(d.drafts(&keys[p]), root, part).err();
    let (readers, outside) = ([8, 0, 1], 2);
    for p in readers {
        assert_eq!(take(p, &made.root, &parts[p]), None);
        for at in 0..parts[p].len() {
            let mut part = parts[p].clone();
            part[at] ^= 1;
            assert_eq!(take(p, &made.root, &part), Some(Abort::Test));
        }
        assert_eq!(take(p, &[0; 64], &parts[p]), Some(Abort::Test));
        assert_eq!(take(p, &made.root, &[]), Some(Abort::Malformed));
        assert_eq!(take(p, &made.root, &[&parts[p][..], &[0]].concat()), Some(Abort::Malformed));
        let mut high = parts[p].clone();
        high[..10].fill(255);
        assert_eq!(take(p, &made.root, &high), Some(Abort::Malformed));
        let mut fill = parts[p].clone();
        fill[parts[p].len() - 129] |= 128;
        assert_eq!(take(p, &made.root, &fill), Some(Abort::Malformed));
    }
    assert_eq!(parts[0].len(), parts[1].len());
    assert_eq!(take(0, &made.root, &parts[1]), Some(Abort::Test));
    assert_eq!((take(outside, &made.root, &[]), d.part_len(outside), d.part_len(7)), (None, 0, 0));
    assert_eq!(take(outside, &made.root, &parts[0]), Some(Abort::Malformed));
    let other = deal(9, 2, 7, 11, 51);
    assert_eq!(d.points(other.drafts(&keys[0]), &made.root, &parts[0]).err(), Some(Abort::Refused));
    let other = deal(9, 2, 7, 10, 50);
    assert_eq!(d.points(other.drafts(&keys[0]), &made.root, &parts[0]).err(), Some(Abort::Refused));
    let n = made.listing.len();
    let altered = |at: usize, x| {
        let mut listing = made.listing.clone();
        listing[at..(at + 10).min(n)].iter_mut().for_each(|b| *b |= x);
        d.parts(&listing).err()
    };
    assert_eq!((altered(0, 255), altered(n - 1, 128)), (Some(Abort::Malformed), Some(Abort::Malformed)));
    assert_eq!(d.parts(&made.listing[1..]).err(), Some(Abort::Malformed));
}

/// A reader whose part is empty still tests the root.
#[test]
fn an_empty_part_is_tested() {
    let d = deal(5, 2, 0, 3, 3);
    let (made, parts, keys) = dealt(&d, 2);
    assert!(made.listing.is_empty() && parts.iter().all(Vec::is_empty));
    assert!(d.points(d.drafts(&keys[1]), &made.root, &[]).is_ok());
    assert_eq!(d.points(d.drafts(&keys[1]), &[0; 64], &[]).err(), Some(Abort::Test));
}

/// Four lanes read the words that a single stream gives, and a word at or above p is seen.
#[test]
fn lanes_read_the_words_of_a_stream() {
    let (keys, sets) = (Groups::dealt(7, 0, 1, b"deal"), [2, 4, 8, 16, 32]);
    let got = residues(&keys, b"input", 0, &sets, 40);
    for (b, set) in sets.iter().enumerate() {
        let mut s = stream::one(DEAL, keys.seed(set | 1), keys.parties(set | 1), b"input");
        (0..40).for_each(|n| assert_eq!(got[5 * n + b], Fp::draw(&mut s)));
    }
    SLOW.set(true);
    assert_eq!(residues(&keys, b"input", 0, &sets, 40), got);
    SLOW.set(false);
    let (mut words, mut out) = ([[0u64; LANES]; 4], [Fp::ZERO; 2]);
    assert!(cut(&words, 1, 2, &mut out, 0, 1));
    (words[1][1], words[2][1]) = (u64::MAX << 23, u32::MAX as u64);
    assert!(cut(&words, 1, 2, &mut out, 0, 1) && out[1].value() == (1 << 80) - 128);
    words[1][1] = u64::MAX << 22;
    assert!(!cut(&words, 1, 2, &mut out, 0, 1) && cut(&words, 0, 2, &mut out, 0, 1));
}

use sha3::{Digest, Sha3_256};

use super::*;

/// Ciphertexts, pairs, opened slots and free values, and the first bytes of the hashes of pairs, opened slots and free
/// slots, for key generation with a wide key, resharing and batches of 4 to 32. The second program meets
/// them (reference/pins.py).
const KNOWN: [([usize; 4], [&str; 3]); 10] = [
    ([6, 11, 43528, 44177], ["adf3917424971766", "b3612b5b7cd7036b", "a842424b8f57cec3"]),
    ([5, 6, 0, 0], ["10858ad9b4c2f05c", "a7ffc6f8bf1ed766", "a7ffc6f8bf1ed766"]),
    ([24, 30, 250864, 244260], ["3bfebde6de6bef8b", "9357e9caa22ea170", "239a6a65670f29e2"]),
    ([44, 51, 501728, 488520], ["d6686c80fd568aa2", "8fca59db22dcd228", "a5d0f2320e8e2556"]),
    ([66, 75, 752592, 732780], ["cabe99efb3a4b99c", "a5d930517ba864b9", "a7c63527f06a3022"]),
    ([86, 95, 1003456, 977040], ["ef5a648174271be8", "1e35fb77fd94333f", "201e313c5b986fd3"]),
    ([106, 115, 1254320, 1221300], ["396ecfdce898c0cf", "615cd84046ec0146", "0d8f3fb97e482d09"]),
    ([126, 140, 1505184, 1465560], ["b30467c511cc403d", "48e1b105a53b11cf", "eb31a0642bb74360"]),
    ([146, 159, 1756048, 1709820], ["6eb10ceb52224534", "34a1a182286b6e0d", "500816c7216613e1"]),
    ([167, 176, 2006912, 1954080], ["101cf5d99a728c7d", "5b4427b1d3c7a236", "42d396afe0f6c209"]),
];

fn hash(values: impl Iterator<Item = usize>) -> String {
    let mut h = Sha3_256::new();
    values.for_each(|x| h.update((x as u64).to_le_bytes()));
    h.finalize()[..8].iter().map(|b| format!("{b:02x}")).collect()
}

fn figures(p: &Placement) -> ([usize; 4], [String; 3]) {
    let l = p.layout();
    let opened = l.products().filter(|&at| l.shown(at)).map(|at| at - l.products().start);
    let hashes = [
        hash((0..l.pairs()).flat_map(|i| l.pair(i))),
        hash(opened),
        hash(p.free.iter().map(|&x| x as usize)),
    ];
    ([l.ciphertexts(), l.pairs(), l.shown_count(), p.free.len()], hashes)
}

#[test]
fn layouts_are_the_known_ones() {
    let mut all = vec![Placement::keygen(KeyDist::Wide), Placement::reshare()];
    all.extend((1..=8).map(|k| Placement::batch(4 * k)));
    for (p, known) in all.iter().zip(KNOWN) {
        let (counts, hashes) = figures(p);
        assert_eq!((counts, hashes.each_ref().map(|h| &h[..])), known);
        assert!(counts[0] <= 176 && counts[1] <= 192, "the engine's caps hold");
    }
    assert_ne!(figures(&Placement::keygen(KeyDist::Fips204)).1[0], KNOWN[0].1[0]);
}

/// The ciphertext and the first slot of the blinds, which follow in a row, for resharing and batches of 4 to 32.
const BLINDS: [(usize, usize); 9] = [
    (0, 13_837),
    (1, 16_264),
    (5, 16_226),
    (10, 6_657),
    (10, 12_109),
    (11, 16_170),
    (18, 939),
    (16, 12_053),
    (17, 16_114),
];

/// The slots that hold a key, a mask, a copy in use, a factor of a twin, a plain value or a value of a run.
fn held(p: &Placement) -> Vec<bool> {
    let mut held = vec![false; SLOTS * p.layout().ciphertexts()];
    for set in &p.sets {
        for (r, k) in (0..set.rows()).flat_map(|r| (0..set.masks()).map(move |k| (r, k))) {
            held[set.mask(r, k).0 as usize] = true;
            (0..KEYS).for_each(|l| held[set.key_beside(r, k, l).0 as usize] = true);
        }
    }
    p.copies().0.iter().for_each(|w| held[w.0 as usize] = true);
    p.twins.iter().flatten().chain(&p.plain).chain(&p.free).for_each(|&x| held[x as usize] = true);
    held
}

#[test]
fn blinds_take_the_first_slots_that_hold_no_value() {
    let mut all = vec![Placement::reshare_with_blind()];
    all.extend((1..=8).map(|k| Placement::batch_with_blinds(4 * k)));
    for (((p, blinds), (ciphertext, slot)), known) in all.iter().zip(BLINDS).zip(&KNOWN[1..]) {
        let (slots, count) = (Vec::from_iter(blinds.iter().map(|w| w.0 as usize)), 1 + p.attempts());
        let first = SLOTS * ciphertext + slot;
        assert_eq!(slots, Vec::from_iter(first..first + count));
        let held = held(p);
        assert_eq!(slots, Vec::from_iter((0..held.len()).filter(|&at| !held[at]).take(count)));
        let (counts, hashes) = figures(p);
        assert_eq!((counts, hashes.each_ref().map(|h| &h[..])), *known, "the layout is the protocol's");
    }
}

#[test]
fn key_generation_for_a_fips_key_has_the_specified_places() {
    let p = Placement::keygen(KeyDist::Fips204);
    let pairs: Vec<_> = (0..p.layout().pairs()).map(|i| p.layout().pair(i)).collect();
    assert_eq!(pairs, [[0, 3], [1, 3], [2, 3], [0, 4], [1, 4], [2, 4], [2, 2], [3, 3], [4, 4], [5, 5]]);
    let at = |slot: u32| (slot as usize / SLOTS, slot as usize % SLOTS);
    assert_eq!([p.plain[0], p.plain[5_894], p.plain[5_897]].map(at), [(0, 11_544), (1, 12_598), (1, 12_601)]);
    assert_eq!([p.free[0], p.free[30_719], p.free[31_632]].map(at), [(2, 8_024), (5, 12_668), (5, 13_581)]);
    assert_eq!(
        [p.twins[1_408].map(at), p.twins[7_039].map(at)],
        [[(0, 8_728), (3, 8_728)], [(1, 11_543), (4, 11_543)]]
    );
    let opened = |slot: u32| p.layout().shown(p.layout().square(slot as usize));
    assert!(
        p.twins[1_408..].iter().all(|twin| !opened(twin[1])),
        "the square of a trit's source stays hidden"
    );
    assert!(opened(p.free[0]) && !opened(p.free[31_632]));
}

/// The largest row sum of B^2, where B counts how often each pair of ciphertexts is paired: 1 at (j, j') and (j', j),
/// and 2 at (j, j).
fn largest_row_sum(layout: &Layout) -> usize {
    let n = layout.ciphertexts();
    let mut b = vec![0usize; n * n];
    for p in 0..layout.pairs() {
        let [j, k] = layout.pair(p);
        if j == k {
            b[n * j + j] += 2;
        } else {
            b[n * j + k] += 1;
            b[n * k + j] += 1;
        }
    }
    let mut largest = 0;
    for i in 0..n {
        let mut sum = 0;
        for k in 0..n {
            for j in 0..n {
                sum += b[n * i + j] * b[n * j + k];
            }
        }
        largest = largest.max(sum);
    }
    largest
}

/// The counts of ciphertexts and pairs and the largest row sum of B^2 of each layout, as Table 5 of the engine's
/// specification gives them (property L1).
#[test]
fn layouts_meet_table_5() {
    let mut placements = vec![Placement::keygen(KeyDist::Fips204), Placement::reshare()];
    for k in 1..9 {
        placements.push(Placement::batch(4 * k));
    }
    let table = [
        (6, 10, 18),
        (5, 6, 6),
        (24, 30, 12),
        (44, 51, 12),
        (66, 75, 12),
        (86, 95, 23),
        (106, 115, 12),
        (126, 140, 24),
        (146, 159, 24),
        (167, 176, 12),
    ];
    for (placement, want) in placements.iter().zip(table) {
        let layout = placement.layout();
        assert_eq!((layout.ciphertexts(), layout.pairs(), largest_row_sum(layout)), want);
    }
    let lopsided = Placement::keygen(KeyDist::Wide);
    assert_eq!((lopsided.layout().ciphertexts(), lopsided.layout().pairs()), (6, 11));
}

#[test]
fn each_blind_has_a_slot_that_nothing_else_uses() {
    let batches = (1..=8).map(|k| Placement::batch_with_blinds(4 * k));
    for (p, blinds) in batches.chain([Placement::reshare_with_blind()]) {
        let l = p.layout();
        let mut used = vec![false; SLOTS * l.ciphertexts()];
        for s in &p.sets {
            for (r, k) in (0..s.rows()).flat_map(|r| (0..s.masks()).map(move |k| (r, k))) {
                used[s.mask(r, k).0 as usize] = true;
                (0..KEYS).for_each(|j| used[s.key_beside(r, k, j).0 as usize] = true);
            }
        }
        p.copies().0.iter().for_each(|w| used[w.0 as usize] = true);
        p.twins.iter().flatten().chain(&p.plain).chain(&p.free).for_each(|&x| used[x as usize] = true);
        for w in blinds.iter().map(|w| w.0 as usize) {
            let squared = (0..l.pairs()).any(|i| l.pair(i) == [w / SLOTS; 2]);
            assert!(!used[w] && !(squared && l.shown(l.square(w))), "slot {w}");
            used[w] = true;
        }
    }
}

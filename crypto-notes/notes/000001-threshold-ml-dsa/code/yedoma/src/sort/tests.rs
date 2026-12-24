use super::*;
use crate::gates::clear::Clear;
use seed_engine::hash;

const KINDS: [Kind; 3] = [Kind::Low, Kind::Kept, Kind::Fresh];

struct Coins(mldsa::keccak::Stream);

impl Coins {
    fn new(label: &str) -> Coins {
        Coins(hash::oracle("test/sort", &[label.as_bytes()]))
    }

    fn below(&mut self, n: usize) -> usize {
        let mut b = [0; 4];
        self.0.squeeze(&mut b);
        u32::from_le_bytes(b) as usize % n
    }
}

/// One part: its flagged places, rising, and the payload of each place.
struct Case {
    near: Vec<usize>,
    payload: Vec<u64>,
}

fn width(kind: Kind) -> usize {
    if kind == Kind::Low { 11 } else { 10 }
}

impl Case {
    fn new(kind: Kind, mut near: Vec<usize>, coins: &mut Coins) -> Case {
        near.sort();
        near.dedup();
        Case {
            near,
            payload: (0..kind.shape().places).map(|_| coins.below(1 << width(kind)) as u64).collect(),
        }
    }

    /// Whether no cap is passed, by the definition.
    fn fits(&self, s: &Shape) -> bool {
        let most =
            |size| (0..s.places / size).map(|u| self.near.iter().filter(|&&n| n / size == u).count()).max();
        let sizes = (0..s.lists().0.len()).map(|i| BLOCK * s.fans[..i].iter().product::<usize>());
        let child = s.places / s.lists().2.len();
        let first = |k: usize| self.near.iter().filter(|&&n| n < (k + 1) * child).count();
        sizes.zip(s.lists().1).all(|(size, &cap)| most(size).unwrap() <= cap)
            && (0..s.lists().2.len()).all(|k| first(k) <= s.prefixes[k])
    }
}

/// Whether a payload is that of the lone point, and whether its value lies in the zone.
fn class(kind: Kind, payload: u64) -> (bool, bool) {
    let (low, side) = (payload & 511, payload >> (width(kind) - 1));
    let borrow = if kind == Kind::Low { payload >> 9 & 1 } else { 0 };
    let lone = borrow == 1 && low == 0;
    (lone, !lone && !(side == 1 && low < 3))
}

fn run(c: &mut Clear, kind: Kind, cases: &[Case]) -> Sorted<Clear> {
    let (s, count) = (kind.shape(), cases.len());
    let mut planes = vec![vec![0; s.places * count]; 1 + width(kind)];
    for (a, case) in cases.iter().enumerate() {
        case.near.iter().for_each(|&n| planes[0][lane(&s, count, n, a)] = 1);
        for (n, x) in case.payload.iter().enumerate() {
            (0..width(kind)).for_each(|b| planes[1 + b][lane(&s, count, n, a)] = (x >> b) as u8 & 1);
        }
    }
    let wires: Vec<_> = planes.into_iter().map(|p| c.input(p, 0)).collect();
    sort(c, kind, count, wires[0], &wires[1..])
}

/// The slots that differ from Lemma A5.
fn wrong(c: &Clear, kind: Kind, cases: &[Case], out: &Sorted<Clear>) -> usize {
    let (s, count, mut bad) = (kind.shape(), cases.len(), 0);
    let (place, payload) = (c.numbers(&out.place), c.numbers(&out.payload));
    for (a, case) in cases.iter().enumerate() {
        for j in 0..s.slots {
            let l = j * count + a;
            let got = (place[l], payload[l], c.bits(out.live)[l] == 1, c.bits(out.lambda)[l] == 1);
            bad += match (case.fits(&s), case.near.get(j)) {
                (false, _) => (got.2, got.3) != (false, j == 0),
                (true, None) => got != (0, 0, false, false),
                (true, Some(&n)) => {
                    let (lone, live) = class(kind, case.payload[n]);
                    got != (n as u64, case.payload[n], live, lone)
                }
            } as usize;
        }
    }
    bad
}

fn check(kind: Kind, cases: &[Case]) -> usize {
    let mut c = Clear::default();
    let out = run(&mut c, kind, cases);
    wrong(&c, kind, cases, &out)
}

/// Flags that are spread out, or crowd into a block or a span as long as a child of the root or four blocks.
fn random(kind: Kind, count: usize, coins: &mut Coins) -> Vec<Case> {
    let s = kind.shape();
    let one = |i: usize, coins: &mut Coins| {
        let span = [s.places, s.places, s.places / s.lists().2.len(), 4 * BLOCK][i % 4];
        let (at, k) =
            (coins.below(s.places - span + 1), coins.below(s.slots + 4).min([99, 99, 22, 16][i % 4]));
        let mut near: Vec<_> = (0..k).map(|_| at + coins.below(span)).collect();
        if i % 4 == 1 {
            let (block, skip) = (coins.below(s.places / BLOCK), coins.below(2 * BLOCK));
            near.extend((0..BLOCK).filter(|&t| t != skip).map(|t| BLOCK * block + t));
        }
        Case::new(kind, near, coins)
    };
    (0..count).map(|i| one(i, coins)).collect()
}

/// count flags in the places from first on, spread over size places as evenly as they go.
fn spread(first: usize, size: usize, count: usize) -> Vec<usize> {
    (0..count).map(|i| first + i * size / count).collect()
}

#[test]
fn lanes_are_a_bijection() {
    for s in KINDS.map(Kind::shape) {
        let mut all: Vec<_> = (0..3 * s.places).map(|i| lane(&s, 3, i / 3, i % 3)).collect();
        all.sort();
        assert!(all.iter().enumerate().all(|(i, &l)| i == l));
        assert!(
            s.caps[s.lists().1.len() - 1] == s.prefixes[0] && s.prefixes[s.lists().2.len() - 1] == s.slots
        );
        assert_eq!(BLOCK * s.lists().0.iter().product::<usize>(), s.places);
    }
}

#[test]
fn random_parts_are_sorted() {
    for kind in KINDS {
        let cases = random(kind, 240, &mut Coins::new("random"));
        let good = cases.iter().filter(|c| c.fits(&kind.shape())).count();
        assert!(80 < good && good < 230, "{good}");
        assert_eq!(check(kind, &cases), 0);
    }
}

/// Each cap is met and passed by one, at the first, a middle and the last node.
#[test]
fn each_cap_holds() {
    for kind in KINDS {
        let (s, mut cases, mut coins, mut passed) = (kind.shape(), Vec::new(), Coins::new("caps"), 0);
        let mut pair = |first: usize, size: usize, cap: usize| {
            let full = Case::new(kind, spread(first, size, cap), &mut coins);
            assert!(full.fits(&s));
            cases.push(full);
            if cap < size {
                let over = Case::new(kind, spread(first, size, cap + 1), &mut coins);
                assert!(!over.fits(&s));
                cases.push(over);
                passed += 1;
            }
        };
        for i in 0..s.lists().1.len() {
            let size = BLOCK * s.fans[..i].iter().product::<usize>();
            [0, s.places / size / 2, s.places / size - 1]
                .into_iter()
                .for_each(|u| pair(u * size, size, s.caps[i]));
        }
        let child = s.places / s.lists().2.len();
        (0..s.lists().2.len()).for_each(|k| pair(0, (k + 1) * child, s.prefixes[k]));
        assert!(passed >= 3 * s.lists().1.len());
        assert_eq!(check(kind, &cases), 0);
    }
}

/// All patterns of a block, after no flag and after three flags.
#[test]
fn all_blocks_are_ranked() {
    let (kind, mut coins) = (Kind::Fresh, Coins::new("blocks"));
    let one = |i: usize| {
        (0..BLOCK).filter(move |t| i >> t & 1 == 1).map(|t| 296 + t).chain(spread(0, 200, i / 256 * 3))
    };
    let cases: Vec<_> = (0..512).map(|i| Case::new(kind, one(i).collect(), &mut coins)).collect();
    assert_eq!(check(kind, &cases), 0);
}

/// All payloads near the ends of the zone, in a part that fits and in one that overflows.
#[test]
fn the_zone_is_trimmed() {
    for kind in KINDS {
        let (s, mut coins, mut cases) = (kind.shape(), Coins::new("trim"), Vec::new());
        for i in 0..2 << width(kind) {
            let value = i as u64 / 2;
            if value & 511 < 6 || value & 511 > 508 || (value & 511).is_power_of_two() {
                let mut case = Case::new(kind, spread(5, s.places - 5, 2 + i % 2 * s.slots), &mut coins);
                case.payload.fill(value);
                // A borrow comes with side 0 only.
                cases.extend((kind != Kind::Low || value >> 9 != 3).then_some(case));
            }
        }
        let lone = cases.iter().filter(|c| class(kind, c.payload[0]).0).count();
        assert_eq!((check(kind, &cases), lone), (0, 2 * (kind == Kind::Low) as usize));
    }
}

/// The control: a fault at any one place shows, so no place is idle and the tests above can fail.
#[test]
fn a_fault_at_each_place_shows() {
    for kind in [Kind::Low, Kind::Fresh] {
        let (mut cases, mut at) = (random(kind, 8, &mut Coins::new("faults")), 0);
        for top in [9, width(kind) - 1] {
            let mut case = Case::new(kind, spread(0, kind.shape().places, 10), &mut Coins::new("ends"));
            case.near.iter().enumerate().for_each(|(i, &n)| case.payload[n] = 1 << top | 1 << i >> 1);
            cases.push(case);
        }
        loop {
            let mut c = Clear { flip: Some(at), ..Clear::default() };
            let out = run(&mut c, kind, &cases);
            assert_eq!(wrong(&c, kind, &cases, &out) > 0, at < c.made, "place {at}");
            if at == c.made {
                break;
            }
            at += 1;
        }
    }
}

#[test]
fn counts_are_those_of_the_specification() {
    let mut got = Vec::new();
    for kind in KINDS {
        let (mut c, cases) = (Clear::default(), random(kind, 2, &mut Coins::new("counts")));
        let out = run(&mut c, kind, &cases);
        let trim = kind.shape().slots * (10 + 2 * (kind == Kind::Low) as usize);
        let rounds = (c.ready(out.payload[0]), c.ready(out.live));
        got.push((c.kept / 2 - trim, c.products / 2, c.joined / 2, rounds));
    }
    assert_eq!(
        got,
        [(12307, 3620, 4425, (27, 31)), (5711, 1991, 2014, (24, 28)), (4100, 1529, 1315, (23, 27))]
    );
}

#[test]
fn tables_are_one_hot() {
    let mut c = Clear::default();
    let n: Vec<u64> = (0..2 * 1088).map(|i| i / 2).collect();
    let (digits, live) = (c.inputs(&n, 11, 0), c.input((0..2 * 1088).map(|i| i as u8 & 1).collect(), 0));
    let (a, b) = tables(&mut c, &digits, live);
    assert_eq!((a.len(), b.len(), c.kept / n.len()), (34, 32, 60));
    for (l, &x) in n.iter().enumerate() {
        assert!((0..34).all(|h| c.bits(a[h])[l] == (l % 2 == 1 && x as usize / 32 == h) as u8));
        assert!((0..32).all(|k| c.bits(b[k])[l] == (x as usize % 32 == k) as u8));
    }
}

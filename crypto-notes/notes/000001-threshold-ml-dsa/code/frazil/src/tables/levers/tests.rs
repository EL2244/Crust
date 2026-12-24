//! The circuits on bits in the clear, one byte to a lane.
use super::super::{alias, digits};
use super::*;

/// Masks from the bits of the number of a lane, and replies that may be false.
struct Hidden {
    /// The bit of the next mask, and that of the last one.
    next: usize,
    last: usize,
    lie: u64,
    /// The true replies so far, by lane.
    seen: Vec<u64>,
}

#[derive(Default)]
struct Clear {
    bits: Vec<(Vec<u8>, usize)>,
    sent: usize,
    kept: usize,
    hidden: Option<Hidden>,
}

impl Clear {
    fn put(&mut self, x: Vec<u8>, ready: usize) -> usize {
        self.bits.push((x, ready));
        self.bits.len() - 1
    }

    /// The low n digits of the numbers, lowest first.
    fn word(&mut self, v: &[u64], n: usize, ready: usize) -> Vec<usize> {
        (0..n).map(|b| self.put(v.iter().map(|x| (x >> b & 1) as u8).collect(), ready)).collect()
    }

    fn numbers(&self, digits: &[usize]) -> Vec<u64> {
        let one = |lane| digits.iter().rev().fold(0, |s, &d: &usize| 2 * s + self.bits[d].0[lane] as u64);
        (0..self.bits[digits[0]].0.len()).map(one).collect()
    }

    fn rounds(&self, of: &[usize]) -> usize {
        of.iter().map(|&w| self.bits[w].1).max().unwrap()
    }

    fn send(&mut self, mut x: Vec<u8>, ready: usize, masked: bool) -> usize {
        (self.sent, self.kept) = (self.sent + x.len(), self.kept + masked as usize);
        if let Some(h) = &mut self.hidden {
            for (lane, (x, seen)) in x.iter_mut().zip(&mut h.seen).enumerate() {
                *seen = 2 * *seen + (*x as u64 ^ (lane >> h.next.min(h.last)) as u64 & masked as u64);
                *x ^= (seen.wrapping_mul(h.lie) >> 62 == 1) as u8;
            }
            h.next += masked as usize;
        }
        self.put(x, ready + 1)
    }
}

impl Gates for Clear {
    type Bits = usize;
    fn sum(&mut self, parts: &[usize], one: bool) -> usize {
        let mut x = vec![one as u8; self.bits[parts[0]].0.len()];
        for &a in parts {
            assert_eq!(x.len(), self.bits[a].0.len());
            x.iter_mut().zip(&self.bits[a].0).for_each(|(x, y)| *x ^= y);
        }
        self.put(x, self.rounds(parts))
    }
    fn keep(&mut self, products: Vec<(usize, usize)>, linear: Option<usize>) -> usize {
        let mut parts: Vec<_> = products.iter().map(|&(a, b)| self.times(a, b)).collect();
        parts.extend(linear);
        let sum = self.sum(&parts, false);
        self.bits.truncate(sum + 1);
        let (x, ready) = self.bits.pop().unwrap();
        self.bits.truncate(sum - products.len());
        self.send(x, ready, true)
    }
}

impl Lanes for Clear {
    type Shown = usize;
    fn join(&mut self, parts: &[(usize, usize, usize)]) -> usize {
        let x = parts.iter().flat_map(|&(a, from, len)| self.bits[a].0[from..from + len].to_vec()).collect();
        self.put(x, parts.iter().map(|p| self.bits[p.0].1).max().unwrap())
    }
    fn open(&mut self, x: usize) -> usize {
        self.send(self.bits[x].0.clone(), self.bits[x].1, false)
    }
    fn times(&mut self, x: usize, by: usize) -> usize {
        assert_eq!(self.bits[x].0.len(), self.bits[by].0.len());
        let both = self.bits[x].0.iter().zip(&self.bits[by].0).map(|(x, y)| x & y).collect();
        self.put(both, self.rounds(&[x, by]))
    }
}

fn draws(i: u64) -> impl FnMut() -> u64 {
    let mut s = seed_engine::hash::oracle("frazil/test", &[&i.to_le_bytes()]);
    move || u64::from_le_bytes(core::array::from_fn(|_| s.byte()))
}

/// Fair bits whose first 1 lies at these places, from 0, with t for none.
fn fair(first: &[u64], t: usize, next: &mut impl FnMut() -> u64) -> Vec<u64> {
    first.iter().map(|&g| if g as usize == t { 0 } else { next() << g << 1 | 1 << g }).collect()
}

/// All tables, with their variance and whether they lie on half integers.
fn all() -> impl Iterator<Item = (Deeper, f64, bool)> {
    let rows = [(Row::Three, 8.0), (Row::Two, 8.0), (Row::Small, 6.8)];
    let both = rows.into_iter().flat_map(|(row, var)| [(row, var, false), (row, var, true)]);
    both.flat_map(|(row, var, half)| {
        tables(row, half).into_iter().zip([var / 3.0, var]).map(move |x| (x.0, x.1, half))
    })
}

fn masses(table: &Table) -> Vec<u128> {
    let mut out = vec![0; table.cells.len()];
    for (j, &(t, alias)) in table.cells.iter().enumerate() {
        out[j] += t as u128;
        out[alias as usize] += (1 << table.bits) - t as u128;
    }
    out
}

#[test]
fn rows_and_cells_have_the_masses_of_the_gaussians() {
    for (k, var, half) in all() {
        let (w, t) = (k.width(), k.cells.bits + 1);
        let (mut mass, size) = (vec![0u128; 1 << w], 1 << (w - 1));
        for (i, &m) in k.own.iter().enumerate() {
            let g = i / (size / 2);
            mass[m as usize] += 1 << (t - 1 - g);
            mass[if i % (size / 2) == 0 { k.halves[g] } else { m } as usize] += 1 << (t - 1 - g);
        }
        let deep = k.deep.iter().enumerate();
        deep.for_each(|(i, &m)| mass[m as usize] += 1 << (t - OWN - 1).saturating_sub(i / size));
        assert_eq!((t, k.deep.len()), (4 + 12 * w, (t - OWN + 1) * size));
        assert_eq!(mass, masses(&k.cells));
        let at = |m: i32, half: bool| m as f64 + half as u8 as f64 / 2.0;
        let weight = |m: i32| (-at(m, half).powi(2) / (2.0 * var)).exp();
        let (whole, sum) = (2f64.powi((t + w - 1) as i32), (-60..61).map(weight).sum::<f64>());
        for m in 0..1 << w {
            let want = (1 + (half || m > 0) as u8) as f64 * weight(m) * whole / sum;
            assert!((mass[m as usize] as f64 - want).abs() <= 1.0 + want * 1e-13);
        }
        // Masses of the other kind miss the variance by a quarter or more.
        let spread = |half| (0..1 << w).map(|m| mass[m as usize] as f64 * at(m, half).powi(2)).sum::<f64>();
        let off = |half| (spread(half) / whole / var - 1.0).abs();
        assert!(off(half) < 1e-9 && off(!half) > 0.25);
    }
}

#[test]
fn each_cell_is_read_at_its_first_one() {
    for (k, _, _) in all() {
        let (table, w, mut c) = (&k.cells, k.width(), Clear::default());
        let (t, cases) = (table.bits, 0..(table.bits as u64 + 1) << w);
        let (index, first): (Vec<_>, Vec<_>) = cases.map(|x| (x % (1 << w), x >> w)).unzip();
        let (j, d) = (c.word(&index, w, 0), c.word(&fair(&first, t, &mut draws(1)), t, 0));
        let terms = alias(&mut c, table, &digits(w), &j, &d);
        let out = kept(&mut c, terms);
        for (i, got) in c.numbers(&out).into_iter().enumerate() {
            let ((threshold, other), at) = (table.cells[index[i] as usize], first[i] as usize);
            let keeps = at < t && threshold >> (t - 1 - at) & 1 == 1;
            assert_eq!(got, if keeps { index[i] } else { other as u64 });
        }
        assert_eq!((c.kept, c.rounds(&out)), [(66, 11), (94, 13)][w - 4]);
    }
}

/// A draw: the place of the first 1, the index and the bit that picks.
type Draw = (u64, u64, u64);

/// The magnitudes by lane, the bits sent for a place and the rounds.
fn run(k: &Deeper, own: &[Draw], coins: &[Draw]) -> (Vec<u64>, f64, usize) {
    let (mut c, mut next, w) = (Clear::default(), draws(2), k.width());
    let part = |x: &[Draw], i: usize| x.iter().map(|x| [x.0, x.1, x.2][i]).collect::<Vec<_>>();
    let (deep, picks) = (k.coin_bits() + 1 - w, k.own_bits() + 2 - w - OWN);
    let mut a =
        [c.word(&part(own, 1), w - 2, 0), c.word(&fair(&part(own, 0), OWN, &mut next), OWN, 0)].concat();
    a.extend(c.word(&part(own, 2), picks, 0));
    let b = [c.word(&part(coins, 1), w - 1, 0), c.word(&fair(&part(coins, 0), deep, &mut next), deep, 0)]
        .concat();
    let terms = shared(&mut c, k, (&a, &b), own.len() / GROUP);
    let out = kept(&mut c, terms);
    (c.numbers(&out), c.sent as f64 / own.len() as f64, c.rounds(&out))
}

#[test]
fn groups_meet_the_rule() {
    let gates = [30.1, 35.7, 30.1, 35.7, 30.1, 35.7, 30.1, 35.7, 30.1, 34.7, 29.1, 34.7];
    for ((k, _, _), gates) in all().zip(gates) {
        let (mut next, g, size, cases) = (draws(3), 256, 1 << (k.width() - 1), k.deep.len() as u64);
        // One group in four has few deep places, and the coins of the others run through all rows and cells.
        let mut place = |lane: u64| {
            let deep = next().is_multiple_of(if lane.is_multiple_of(4) { 32 } else { 4 });
            (if deep { OWN as u64 } else { next() % OWN as u64 }, next() % (size / 2), next() % 2)
        };
        let own: Vec<Draw> = (0..64 * g).map(&mut place).collect();
        let case = |lane: u64| (5 * (lane % g - lane % g / 4) + lane / g) % cases;
        let coins: Vec<Draw> = (0..5 * g).map(|x| (case(x) / size, case(x) % size, 0)).collect();
        let (got, sent, rounds) = run(&k, &own, &coins);
        let (mut seen, mut read) = (vec![0; g as usize], std::collections::BTreeSet::new());
        for (lane, &(first, index, pick)) in own.iter().enumerate() {
            let (group, deep) = (lane % g as usize, first as usize == OWN);
            let (want, draw) = match (deep, seen[group]) {
                (true, 5..) => (0, (99, 0, 0)),
                (true, j) => {
                    let coin = coins[g as usize * j + group];
                    (k.deep[(coin.0 * size + coin.1) as usize], (OWN as u64 + coin.0, coin.1, 0))
                }
                _ if index == 0 && pick == 1 => (k.halves[first as usize], (first, 0, 1)),
                _ => (k.own[(first * size / 2 + index) as usize], (first, index, 0)),
            };
            assert_eq!(got[lane], want as u64);
            seen[group] += deep as usize;
            read.insert(draw);
        }
        assert_eq!(read.len(), k.own.len() + OWN + k.deep.len() + 1);
        assert!((0..7).all(|count| seen.contains(&count)));
        assert!((sent - gates).abs() < 0.05 && rounds == 80, "{sent} {rounds}");
    }
}

/// The share of lanes among the first g whose magnitude is that of the lane this far on.
fn agree(got: &[u64], g: usize, far: usize) -> f64 {
    (0..g - 1).filter(|&i| got[i] == got[i + far]).count() as f64 / (g - 1) as f64
}

#[test]
fn a_coin_serves_one_group_and_a_pick_one_place() {
    let ([k, _], mut next, g) = (tables(Row::Three, true), draws(4), 200);
    let split = (0..OWN).find(|&row| k.own[4 * row] != k.halves[row]).unwrap() as u64;
    let coins: Vec<Draw> =
        (0..5 * g).map(|_| (next().trailing_zeros().min(35) as u64, next() % 8, 0)).collect();
    let picks: Vec<Draw> = (0..64 * g).map(|_| (split, 0, next() % 2)).collect();
    let deep = vec![(OWN as u64, 0, 0); 64 * g];
    // Under one coin for two groups their first deep places agree. Two deep places of a group take two coins.
    let paired: Vec<Draw> = (0..5 * g).map(|i| coins[i / g * g]).collect();
    let [apart, alike] = [&coins, &paired].map(|coins| run(&k, &deep, coins).0);
    assert!(agree(&apart, g, 1) < 0.4 && agree(&alike, g, 1) == 1.0 && agree(&apart, g, g) < 0.4);
    // Under one bit for a group its places agree in a split cell.
    let common: Vec<Draw> = (0..64 * g).map(|i| picks[i % g]).collect();
    let [apart, alike] = [&picks, &common].map(|own| agree(&run(&k, own, &coins).0, g, g));
    assert!((apart - 0.5).abs() < 0.15 && alike == 1.0);
}

/// The opened bits and the kept bits above them, for x on w columns, with its sign in column 0 on whole integers.
fn added(c: &mut Clear, x: &[u64], pieces: &[Vec<u64>], w: usize, whole: bool) -> [Vec<usize>; 2] {
    let (bits, by_set) = (c.word(x, w, 80), pieces.iter().map(|p| c.word(p, w, 0)).collect::<Vec<_>>());
    let by_column: Vec<_> = (0..w).flat_map(|i| by_set.iter().map(move |p| p[i])).collect();
    let sign = c.word(&x.iter().map(|x| 1 - (x >> (w - 1))).collect::<Vec<_>>(), whole as usize, 0);
    let (shown, top) = adders(c, &bits, &by_column, sign);
    [shown, kept(c, top)]
}

#[test]
fn adders_return_the_value() {
    for (sets, n, w, bits) in [(3, 17, 5, 42), (4, 17, 5, 58), (3, 16, 6, 42), (4, 16, 6, 57)] {
        for whole in [false, true] {
            let (mut c, mut next) = (Clear::default(), draws(5));
            let mut any = || (0..4000).map(|_| next() % (1 << w)).collect::<Vec<_>>();
            let (x, pieces) = (any(), (0..sets).map(|_| any()).collect::<Vec<_>>());
            let [shown, top] = added(&mut c, &x, &pieces, w, whole);
            let wrong = |carries: &[usize]| {
                let (e, low) = (c.numbers(&shown), c.numbers(&top[..1]));
                let up = |i: usize| low[i] + carries.iter().map(|&k| 2 * c.bits[k].0[i] as u64).sum::<u64>();
                let sum = |i: usize| x[i] + pieces.iter().map(|p| p[i]).sum::<u64>();
                let sign = |i: usize| (whole && x[i] >> (w - 1) == 0) as u64;
                (0..4000).filter(|&i| e[i] + (up(i) << w) != sum(i) + sign(i)).count()
            };
            assert!(wrong(&top[1..]) == 0 && wrong(&top[2..]) > 200);
            let squares = n - w + (top.len() - 1) * (n - w - 1);
            assert_eq!((c.sent / 4000 + squares, c.rounds(&top)), (bits + whole as usize, 81 + w));
        }
    }
}

/// The true replies over all values of the hidden piece and all masks, in order.
fn replies(
    w: usize,
    x: u64,
    known: &[u64],
    whole: bool,
    (short, shared): (usize, usize),
    lie: u64,
) -> Vec<u64> {
    let mut c = Clear::default();
    added(&mut c, &[0], &vec![vec![0]; known.len() + 1], w, whole);
    let (next, last) = (w - short, w - short + c.kept - 1 - shared);
    let mut pieces: Vec<Vec<u64>> = known.iter().map(|&p| vec![p; 2 << last]).collect();
    pieces.push((0..2 << last).map(|lane| lane % (1 << next)).collect());
    c = Clear { hidden: Some(Hidden { next, last, lie, seen: vec![0; 2 << last] }), ..Clear::default() };
    added(&mut c, &vec![x; 2 << last], &pieces, w, whole);
    let mut seen = c.hidden.unwrap().seen;
    seen.sort();
    seen
}

#[test]
fn true_replies_are_uniform_for_each_value() {
    for (w, sets, whole) in
        [(2, 3, false), (2, 3, true), (2, 4, false), (2, 4, true), (3, 3, false), (3, 3, true)]
    {
        let same = |twin: (usize, usize)| {
            let mut next = draws(6);
            (0..8).all(|trial| {
                let known: Vec<u64> = (1..sets).map(|_| next() % (1 << w)).collect();
                let lie = (next() | 1) * (trial > 0) as u64;
                let laws: Vec<_> = (0..1 << w).map(|x| replies(w, x, &known, whole, twin, lie)).collect();
                assert!(twin != (0, 0) || laws[0].iter().copied().eq(0..laws[0].len() as u64));
                laws.iter().all(|law| *law == laws[0])
            })
        };
        assert_eq!([(0, 0), (1, 0), (0, 1)].map(same), [true, false, false]);
    }
}

#[test]
fn a_short_piece_shows_the_sign() {
    let ([k, _], mut next, count) = (tables(Row::Three, true), draws(7), 100_000);
    let mut draw = |_| {
        let (j, coin, sign) = (next() % 16, next() >> (64 - k.cells.bits), next() % 2);
        let (threshold, other) = k.cells.cells[j as usize];
        let m = if coin < threshold { j } else { other as u64 };
        if sign == 1 { 15 - m } else { 16 + m }
    };
    let x: Vec<u64> = (0..count).map(&mut draw).collect();
    let mut guess = |bits: usize| {
        let mut c = Clear::default();
        let pieces: Vec<Vec<u64>> =
            (0..4).map(|_| (0..count).map(|_| next() % (1 << bits)).collect()).collect();
        let (shown, mut seen) = (added(&mut c, &x, &pieces, 5, false), [[0; 2]; 32]);
        for (i, e) in c.numbers(&shown[0]).into_iter().enumerate() {
            seen[((e + 96 - pieces[1][i] - pieces[2][i] - pieces[3][i]) % 32) as usize]
                [(x[i] >> 4) as usize] += 1;
        }
        seen.iter().map(|s| s[0].max(s[1])).sum::<usize>() as f64 / count as f64
    };
    let (whole, short) = (guess(5), guess(4));
    assert!(whole < 0.515 && (short - 0.58).abs() < 0.015, "{whole} {short}");
}

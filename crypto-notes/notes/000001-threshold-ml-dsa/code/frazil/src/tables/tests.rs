//! The circuits on bits in the clear, 64 cases to a word.
use super::*;

#[derive(Default)]
struct Clear {
    bits: Vec<(u64, usize)>,
    kept: usize,
    products: usize,
}

impl Clear {
    fn put(&mut self, x: u64, ready: usize) -> usize {
        self.bits.push((x, ready));
        self.bits.len() - 1
    }

    /// The low n digits of 64 numbers, lowest first.
    fn word(&mut self, v: &[u64; 64], n: usize) -> Vec<usize> {
        (0..n).map(|b| self.put((0..64).map(|i| (v[i] >> b & 1) << i).sum(), 0)).collect()
    }

    fn all(&mut self, terms: Vec<Terms<usize>>, further: Option<usize>) -> Vec<usize> {
        let keep = |t: Terms<usize>| {
            let (products, linear) = t.form(self, further);
            self.keep(products, linear)
        };
        terms.into_iter().map(keep).collect()
    }

    fn number(&self, digits: &[usize], lane: usize) -> u128 {
        digits.iter().enumerate().map(|(i, &d)| ((self.bits[d].0 >> lane & 1) as u128) << i).sum()
    }

    fn rounds(&self, of: &[usize]) -> usize {
        of.iter().map(|&w| self.bits[w].1).max().unwrap()
    }
}

impl Gates for Clear {
    type Bits = usize;
    fn sum(&mut self, parts: &[usize], one: bool) -> usize {
        let start = ((one as u64).wrapping_neg(), 0);
        let (x, ready) = parts.iter().fold(start, |(x, r), &a| (x ^ self.bits[a].0, r.max(self.bits[a].1)));
        self.put(x, ready)
    }
    fn keep(&mut self, products: Vec<(usize, usize)>, linear: Option<usize>) -> usize {
        (self.kept, self.products) = (self.kept + 1, self.products + products.len());
        let start = linear.map_or((0, 0), |l| self.bits[l]);
        let (x, ready) = products.iter().fold(start, |(x, r), &(a, b)| {
            (x ^ (self.bits[a].0 & self.bits[b].0), r.max(self.bits[a].1).max(self.bits[b].1))
        });
        self.put(x, ready + 1)
    }
}

fn draws(i: u64) -> impl FnMut() -> u64 {
    let mut s = seed_engine::hash::oracle("frazil/test", &[&i.to_le_bytes()]);
    move || u64::from_le_bytes(core::array::from_fn(|_| s.byte()))
}

/// Fair bits whose first 1 lies at these places, from 0, with t for none.
fn fair(first: &[u64; 64], t: usize, next: &mut impl FnMut() -> u64) -> [u64; 64] {
    first.map(|g| if g as usize == t { 0 } else { next() << g << 1 | 1 << g })
}

fn masses(table: &Table) -> Vec<u128> {
    let mut out = vec![0; table.cells.len()];
    for (j, &(t, alias)) in table.cells.iter().enumerate() {
        out[j] += t as u128;
        out[alias as usize] += (1 << table.bits) - t as u128;
    }
    out
}

fn drawn(table: &Table, j: u64, first: u64) -> u64 {
    let (t, alias) = table.cells[j as usize];
    if (first as usize) < table.bits && t >> (table.bits - 1 - first as usize) & 1 == 1 {
        j
    } else {
        alias as u64
    }
}

const ROWS: [Row; 3] = [Row::Three, Row::Two, Row::Small];

#[test]
fn rows_and_cells_have_the_masses_of_the_gaussians() {
    for (row, part) in ROWS.iter().flat_map(|r| [(*r, 0), (*r, 1)]) {
        let (k, size) = (constants(row), 8 << part);
        let (t, mut mass) = (k.rows[part].len() / size - 1, vec![0u128; 2 * size]);
        k.rows[part]
            .iter()
            .enumerate()
            .for_each(|(i, &m)| mass[m as usize] += 1 << (t - 1).saturating_sub(i / size));
        assert_eq!((t, &mass), (k.cells[part].bits + 1, &masses(&k.cells[part])));
        let var = if row == Row::Small { 6.8 } else { 8.0 } / if part == 0 { 3.0 } else { 1.0 };
        let weight = |x: i32| (-(x * x) as f64 / (2.0 * var)).exp();
        let unit = 2f64.powi((t + 3 + part) as i32) / (-60..61).map(weight).sum::<f64>();
        for m in 0..2 * size {
            let want = (1 + (m > 0) as u8) as f64 * weight(m as i32) * unit;
            assert!((mass[m] as f64 - want).abs() <= 1.0 + want * 1e-13);
        }
    }
}

#[test]
fn each_row_is_read_at_its_first_one() {
    for (row, part) in ROWS.iter().flat_map(|r| [(*r, 0), (*r, 1)]) {
        let (all, size) = (&constants(row).rows[part], 8 << part);
        let t = all.len() / size - 1;
        for run in 0..((t + 1) * size).div_ceil(64) as u64 {
            let (mut c, mut next) = (Clear::default(), draws(run));
            let case: [u64; 64] = core::array::from_fn(|i| (64 * run + i as u64) % all.len() as u64);
            let (index, first) = (case.map(|x| x % size as u64), case.map(|x| x / size as u64));
            let (j, d, sign) = (c.word(&index, 3 + part), c.word(&fair(&first, t, &mut next), t), next());
            let (s, terms) = (c.put(sign, 0), rows(&mut c, all, &j, &d));
            let out = c.all(terms, Some(s));
            let flip = |i: usize| (sign >> i & 1) as u128 * (2 * size as u128 - 1);
            (0..64).for_each(|i| assert_eq!(c.number(&out, i) ^ flip(i), all[case[i] as usize] as u128));
            assert_eq!((c.kept, c.rounds(&out)), (t + [7, 15][part], t));
        }
    }
}

#[test]
fn each_cell_is_read_at_its_first_one() {
    for row in ROWS {
        let k = constants(row);
        for table in k.cells.iter().chain(&k.digits) {
            let (size, t) = (table.cells.len() as u64, table.bits);
            for run in 0..((t as u64 + 1) * size).div_ceil(64) {
                let (mut c, mut next) = (Clear::default(), draws(run));
                let case: [u64; 64] =
                    core::array::from_fn(|i| (64 * run + i as u64) % ((t as u64 + 1) * size));
                let (index, first) = (case.map(|x| x % size), case.map(|x| x / size));
                let (j, d) = (c.word(&index, table.index()), c.word(&fair(&first, t, &mut next), t));
                let terms = alias(&mut c, table, &digits(table.index()), &j, &d);
                let out = c.all(terms, None);
                (0..64).for_each(|i| assert_eq!(c.number(&out, i), drawn(table, index[i], first[i]) as u128));
                assert!(c.kept <= size as usize - 1 + t && c.rounds(&out) <= 12);
            }
        }
    }
}

#[test]
fn the_verdict_bits_are_those_of_the_rule() {
    for (row, ahead, gates) in [(Row::Three, 4, 535), (Row::Two, 1, 96), (Row::Small, 1, 158)] {
        let top = &constants(row).top;
        let g = top.cells.len() as u64;
        for run in 0..100 {
            let (mut c, mut next) = (Clear::default(), draws(run));
            let mut any = |under: u64| -> [u64; 64] { core::array::from_fn(|_| next() % under) };
            let (index, first, cell) = (any(g), any(45), any(g));
            let (j, d) = (c.word(&index, top.index()), c.word(&fair(&first, 44, &mut next), 44));
            let x = c.word(&cell, top.index());
            let out = verdicts(&mut c, top, ahead, &x, (&j, &d));
            for (i, j) in (0..64).flat_map(|i| (0..g).map(move |j| (i, j))) {
                let back = g - 1 - ahead as u64;
                let lifted = ((cell[i] + g + back - j) % g) as i64 - back as i64;
                let want = lifted + drawn(top, index[i], first[i]) as i64 >= 0;
                assert_eq!(c.number(&out, i) >> j & 1 == 1, want);
            }
            assert!(c.kept <= gates && c.kept + 2 >= gates && c.rounds(&out) <= 12, "{}", c.kept);
        }
    }
}

#[test]
fn the_coin_has_its_tail() {
    for (row, n, step, ahead) in
        [(Row::Three, 17, 8.0 * 43.0, 4), (Row::Two, 18, 8.0 * 86.0, 1), (Row::Small, 17, 6.8 * 44.0, 1)]
    {
        let (k, mut at) = (constants(row), 1);
        let u = 4f64.powi(n) / (4.0 * step * 8380417.0) / 2f64.powi(22);
        for table in k.digits.iter().chain([&k.top]) {
            let (mass, ratio) = (masses(table), (-u * 2f64.powi(at)).exp());
            let last = mass.len() - if at + table.index() as i32 == 22 { 2 + ahead } else { 1 };
            let near = |a: f64, b: f64| (a - b).abs() <= mass.len() as f64 + 1e-12 * b;
            assert!((0..last).all(|j| near(mass[j + 1] as f64, mass[j] as f64 * ratio)));
            if last + 1 < mass.len() {
                assert!(near(mass[last + 1] as f64 * (1.0 - ratio), mass[last] as f64 * ratio));
                assert!(mass[last + 2..].iter().all(|m| *m == 0));
            }
            at += table.index() as i32;
        }
        assert_eq!(at, 22);
    }
}

//! The rows and their numbers (specs/glaze-joined.md).
use crate::form::{Form, NARROW};
use crate::relation::Numbers;
use glaze::comb;
use glaze::fixed;
use glaze::fixed::ONE;
use glaze::params;
use glaze::params::Derived;
use glaze::params::Format;

/// The modulus of the responses, 2^20 - 3.
pub const RESPONSE_PRIME: i64 = 1_048_573;
/// Trials of the test of a file.
pub const TRIALS: usize = 1024;
/// Bytes of the 27 numbers with which the record of each row begins.
pub const RECORD: usize = 8 * 27;
/// ln 2 with 126 bits after the point, rounded.
const LN2_WIDE: i128 = 58_966_440_806_378_323_534_486_035_691_038_621_100;
/// S m0 ln 2.
const SCALE: i128 = 6 << 21;
/// Bits after the point of the values behind the widening.
const FINE: u32 = 120;

/// One row.
#[derive(Clone, Copy, Debug)]
pub struct Row {
    /// The columns that Glaze's rows have too. Its b is not read.
    pub core: params::Row,
    /// B in units of 10^-5.
    pub b5: i64,
    /// The widening m1.
    pub m1: i64,
    /// The slack in units.
    pub slack: i64,
    /// Points of the comb, 128 or 64.
    pub comb: usize,
    /// D_0 in units of 10^-4.
    pub d0: i64,
    /// log2 of the count of centrings.
    pub centrings: u32,
    /// The count of moves.
    pub moves: u32,
    /// For a key on small groups, the size h of a group and the variance of a rest, as in rest_variance. Else zero.
    pub groups: [i64; 2],
    /// The form of the key.
    pub form: Form,
}

/// A format and the widths of a key.
type Kind = (Format, [i64; 2]);
const G65: Kind = (Format::MlDsa65, params::WIDTHS_65);
const G87: Kind = (Format::MlDsa87, params::WIDTHS_RIME_87);
const N87: Kind = (Format::MlDsa87, [700, 450]);

/// A row as the table prints it: T, N and T'; dev1, dev2 and dev0; B, m1, D_0 and the slack in millions of units;
/// level, chain, block, comb and bar.
const fn listed(
    number: u8,
    kind: Kind,
    size: [usize; 3],
    dev: [i64; 3],
    pad: [i64; 4],
    test: [i64; 5],
) -> Row {
    let core = params::Row {
        format: kind.0,
        t: size[0],
        n: size[1],
        signers: size[2],
        widths: kind.1,
        dev1: dev[0],
        dev2: dev[1],
        b: 0,
        level: test[0],
        chain: test[1] as usize,
        cell_bits: 11,
        per_block: test[2] as usize,
        number,
        dev0: dev[2],
        bar: test[4],
    };
    let (comb, slack, form) = (test[3] as usize, pad[3] * 1_000_000, Form::PLAIN);
    Row {
        core,
        b5: pad[0],
        m1: pad[1],
        slack,
        comb,
        d0: pad[2],
        centrings: 5,
        moves: 10,
        groups: [0; 2],
        form,
    }
}

/// The same row for a key on groups of h, with the variance of a rest.
const fn on(h: i64, rest: i64, row: Row) -> Row {
    Row { groups: [h, rest], ..row }
}

/// The rows.
#[rustfmt::skip]
pub const ROWS: [Row; 15] = [
    listed(201, G87, [7, 10, 7], [97_500, 24_000, 50_000], [4646, 160, 164, 911], [1141, 9, 3, 128, 1008]),
    listed(202, G87, [13, 19, 13], [105_000, 25_500, 50_000], [6497, 160, 162, 1167], [2196, 12, 9, 128, 988]),
    listed(203, G87, [17, 25, 17], [107_500, 26_500, 55_000], [7438, 157, 160, 1305], [2883, 14, 18, 128, 958]),
    listed(204, G87, [13, 19, 19], [102_500, 24_500, 55_000], [3299, 67, 0, 746], [1354, 10, 4, 128, 1000]),
    listed(205, G87, [17, 25, 25], [102_500, 24_500, 50_000], [3670, 62, 0, 788], [1733, 11, 6, 128, 1000]),
    listed(206, G87, [17, 17, 17], [100_000, 25_000, 50_000], [5013, 106, 161, 959], [1945, 11, 7, 128, 996]),
    listed(207, G87, [5, 5, 5], [95_000, 23_500, 45_000], [3146, 129, 163, 730], [647, 8, 2, 128, 1010]),
    listed(211, G65, [7, 10, 7], [117_500, 27_000, 55_000], [9225, 320, 163, 1577], [2262, 13, 10, 128, 988]),
    listed(212, G65, [13, 19, 13], [130_000, 29_500, 60_000], [12_893, 321, 260, 2145], [4335, 18, 79, 64, 895]),
    listed(213, G65, [17, 25, 17], [135_000, 31_000, 60_000], [14_828, 315, 0, 2450], [5692, 22, 306, 64, 795]),
    listed(214, G65, [17, 25, 25], [125_000, 28_500, 55_000], [7328, 126, 0, 1288], [3436, 16, 32, 64, 946]),
    listed(221, N87, [17, 25, 17], [102_500, 25_000, 55_000], [5480, 115, 161, 1023], [2128, 12, 9, 128, 996]),
    listed(222, N87, [13, 19, 13], [100_000, 24_500, 50_000], [4745, 117, 162, 923], [1606, 10, 5, 128, 1000]),
    listed(223, N87, [7, 10, 7], [97_500, 23_500, 50_000], [3429, 118, 163, 761], [842, 8, 2, 128, 1010]),
    listed(225, N87, [17, 25, 25], [100_000, 24_000, 50_000], [2556, 44, 0, 670], [1212, 9, 3, 128, 1008]),
];

/// The rows for keys on small groups (specs/glaze-groups.md). No deal or load of this crate takes them, and only glaze-groups
/// may call keys::checked on them.
#[rustfmt::skip]
pub const GROUPED: [Row; 10] = [
    on(2, 2377, listed(140, N87, [7, 10, 7], [102_500, 25_000, 50_000], [3603, 123, 163, 781], [885, 8, 2, 128, 996])),
    on(3, 3598, listed(141, N87, [17, 25, 17], [100_000, 26_000, 50_000], [6411, 137, 161, 1154], [2486, 13, 12, 128, 978])),
    on(4, 3034, listed(142, N87, [17, 25, 17], [105_000, 25_500, 60_000], [5981, 125, 161, 1093], [2320, 13, 10, 128, 984])),
    on(5, 2736, listed(143, N87, [17, 25, 17], [105_000, 25_500, 50_000], [5718, 121, 161, 1055], [2219, 12, 9, 128, 988])),
    on(3, 440, listed(144, N87, [17, 25, 25], [100_000, 24_000, 50_000], [2856, 49, 0, 699], [1351, 10, 4, 128, 1006])),
    on(4, 404, listed(145, N87, [17, 25, 25], [100_000, 24_000, 50_000], [2737, 44, 0, 687], [1295, 9, 4, 128, 1006])),
    on(2, 3869, listed(146, N87, [13, 19, 13], [102_500, 25_500, 50_000], [5858, 146, 162, 1076], [1980, 12, 7, 128, 988])),
    on(3, 2939, listed(147, N87, [13, 19, 13], [102_500, 24_500, 50_000], [5343, 132, 162, 1004], [1807, 11, 6, 128, 1002])),
    on(3, 1971, listed(148, N87, [7, 10, 7], [97_500, 23_500, 50_000], [3510, 120, 163, 770], [861, 8, 2, 128, 1010])),
    on(4, 3034, listed(149, G87, [17, 25, 17], [110_000, 27_000, 55_000], [8191, 173, 0, 1417], [3171, 15, 25, 128, 938])),
];

/// The numbers that follow from a row.
#[derive(Clone, Copy, Debug)]
pub struct Follows {
    /// On the true scale S, for the score, the samplers, the level and the window.
    pub score: Derived,
    /// On the scale S sqrt(1 + t), for the key check.
    pub check: Derived,
    /// For the relation.
    pub numbers: Numbers,
    /// t / 2 with 96 bits after the point.
    pub half_t: i128,
    /// B^2 / 2 + C_t with 80 bits after the point.
    pub lift: i128,
    /// sqrt(1 + t) with 96 bits after the point.
    pub root: i128,
    /// The value far of a chain of ones.
    pub far: u64,
}

/// The row of this number.
pub fn row(number: u8) -> Option<Row> {
    let mut found = None;
    for i in 0..ROWS.len() {
        if ROWS[i].core.number == number {
            found = Some(ROWS[i]);
        }
    }
    for i in 0..GROUPED.len() {
        if GROUPED[i].core.number == number {
            found = Some(GROUPED[i]);
        }
    }
    found
}

/// The row of this number in a form of the specification. Rows on groups have the plain and the tossed form alone.
pub fn formed(number: u8, form: Form) -> Option<Row> {
    form.layout()?;
    let plain = row(number)?;
    if plain.groups[0] > 0 && form != Form::PLAIN && form != Form::TOSSED {
        None
    } else {
        Some(Row { form, ..plain })
    }
}

/// The scale of the shares and rests of a row: D, times the steps of the grid.
pub fn scale(row: &Row) -> i64 {
    glaze::list::scale(&row.core) << crate::grid::bits(row)
}

/// The variance of a rest at the sizes of a row, in thousandths of the squared widths and rounded down.
pub fn rest_variance(row: &Row) -> i64 {
    if row.groups[0] > 0 {
        return row.groups[1];
    }
    match (row.core.t, row.core.n, row.core.signers) {
        (7, 10, 7) => 1856,
        (13, 19, 13) => 2246,
        (13, 19, 19) => 389,
        (17, 25, 17) => 2402,
        (17, 25, 25) => 353,
        _ => 1000,
    }
}

/// x / 2^s, rounded to the nearest.
fn down(x: i128, s: u32) -> i128 {
    (x + (1 << (s - 1))) >> s
}

/// ln(1 + t) for t below 2^-8, by sixteen terms of its series.
fn log_one_plus(t: i128) -> i128 {
    let (mut sum, mut power) = (0, t);
    for i in 1..17 {
        sum += if i % 2 == 1 { power / i } else { -(power / i) };
        power = fixed::mul_shift(power, t, FINE);
    }
    sum
}

/// Its numbers.
pub fn follows(row: &Row) -> Follows {
    let m0 = (4017 * row.b5 + 999_999) / 1_000_000;
    let scale = fixed::div(SCALE * ONE, m0 as i128 * fixed::LN2);
    let inverse_scale = fixed::mul_div(LN2_WIDE, m0 as i128, SCALE);
    let b = ((scale * row.b5 as i128 / 100_000) >> fixed::FRAC) as i64;
    // t, 1 + t, its root, B^2 and C_t have FINE bits after the point.
    let (one, t) = (1i128 << FINE, fixed::mul_div(LN2_WIDE, row.m1 as i128, 3 << 22));
    let root = fixed::isqrt_wide(((one + t) >> (128 - FINE)) as u128, ((one + t) as u128) << FINE) as i128;
    let big_b = (b as i128 * inverse_scale) >> (params::INVERSE_BITS - FINE);
    let b2 = fixed::mul_shift(big_b, big_b, FINE);
    let constant = 257 * (log_one_plus(t) / 2) - fixed::mul_div(b2, one, one + t) / 2;
    let d2 = fixed::mul_div(one, (row.d0 * row.d0) as i128, 100_000_000);
    let room = fixed::mul_div(b2 - d2, one, one + t) >> (FINE - fixed::FRAC);
    let mut score = params::derive(&params::Row { b: 1000, ..row.core });
    (score.m0, score.scale, score.inverse_scale, score.b) = (m0, scale, inverse_scale, b);
    score.half_b2 = down(b2, FINE - fixed::FRAC + 1);
    score.half_b2_units = params::units_of_nats(score.half_b2);
    score.slack = row.slack;
    let mut check = score;
    check.scale = fixed::mul_shift(scale, root, FINE);
    check.inverse_scale = fixed::mul_div(inverse_scale, one, root);
    // The check takes 2^72 / 10^6, the square of Glaze's D_0, from twice this value.
    check.half_b2 = (room + (1i128 << 72) / 1_000_000) / 2;
    let numbers = Numbers {
        m0,
        m1: row.m1,
        b,
        constant: params::units_of_nats(down(constant, FINE - fixed::FRAC)),
        slack: row.slack,
        n1: (b * 25_998_000 + (1 << 20) - 1) >> 20,
        layout: row.form.layout().unwrap_or(NARROW),
    };
    Follows {
        score,
        check,
        numbers,
        half_t: down(t, FINE - 96 + 1),
        lift: down(b2 / 2 + constant, FINE - 80),
        root: down(root, FINE - 96),
        far: comb::far(score.level, score.window),
    }
}

/// The record of a row: each number that a pool reads, in 8 bytes. Kind and level follow, off the plain form,
/// and h and the variance of a rest on groups.
pub fn record(row: &Row) -> Vec<u8> {
    let (c, f) = (row.core, follows(row));
    let format = if c.format == Format::MlDsa65 { 65 } else { 87 };
    let numbers = [
        c.number as i64,
        format,
        c.widths[0],
        c.widths[1],
        c.t as i64,
        c.n as i64,
        c.signers as i64,
        c.cell_bits as i64,
        c.dev1,
        c.dev2,
        c.dev0,
        row.b5,
        row.m1,
        row.d0,
        row.slack,
        c.level,
        c.chain as i64,
        c.per_block as i64,
        row.comb as i64,
        row.centrings as i64,
        row.moves as i64,
        c.bar,
        f.numbers.m0,
        f.numbers.b,
        f.numbers.constant,
        f.numbers.n1,
        f.far as i64,
    ];
    let mut out = Vec::with_capacity(RECORD);
    for i in 0..numbers.len() {
        out.extend_from_slice(&(numbers[i] as u64).to_le_bytes());
    }
    for i in 0..2 * (row.groups[0] > 0) as usize {
        out.extend_from_slice(&(row.groups[i] as u64).to_le_bytes());
    }
    if row.form != Form::PLAIN {
        out.extend_from_slice(&(row.form.kind as u64).to_le_bytes());
        out.extend_from_slice(&(row.form.level as u64).to_le_bytes());
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn real(x: i128, bits: u32) -> f64 {
        x as f64 / 2f64.powi(bits as i32)
    }

    #[test]
    fn numbers_agree_with_floating_point_and_keep_their_ranges() {
        let (ln2, p) = (core::f64::consts::LN_2, params::P as i128);
        let unit = ln2 / params::UNITS_PER_LN2 as f64;
        for r in ROWS.iter().chain(&GROUPED) {
            let (f, n) = (follows(r), follows(r).numbers);
            let (s, t) = (SCALE as f64 / (n.m0 as f64 * ln2), 2f64.powi(21) * unit * r.m1 as f64);
            let b = n.b as f64 / s;
            let c = 128.5 * t.ln_1p() - b * b / (2.0 * (1.0 + t));
            let near = |x: f64, y: f64| (x - y).abs() <= 1e-12 * y.abs();
            assert!(n.m0 == (401.7 * r.b5 as f64 / 1e5).ceil() as i64 && n.b <= 45_200 && n.b > 40_000);
            assert!(b <= r.b5 as f64 / 1e5 && near(real(f.score.scale, 64), s));
            assert!(near(real(f.half_t, 96), t / 2.0) && near(real(f.root, 96), (1.0 + t).sqrt()));
            assert!(near(real(f.lift, 80), b * b / 2.0 + c) && (n.constant as f64 - c / unit).abs() < 1.0);
            assert!(near(real(f.check.scale, 64), s * (1.0 + t).sqrt()));
            let d0 = r.d0 as f64 / 1e4;
            assert!(near(real(2 * f.check.half_b2, 64), (b * b - d0 * d0) / (1.0 + t) + 0.000256));
            for d in [f.score, f.check] {
                assert!((fixed::mul_shift(d.scale, d.inverse_scale, params::INVERSE_BITS) - ONE).abs() <= 1);
            }
            // The root squares to 1 + t within 3 * 2^-96; inverse scales differ by it to a relative 2^-95.
            let one = 1i128 << 96;
            assert!((fixed::mul_shift(f.root, f.root, 96) - one - 2 * f.half_t).abs() <= 3);
            let back = fixed::mul_shift(f.check.inverse_scale, f.root, 96);
            assert!((back - f.score.inverse_scale).abs() < f.score.inverse_scale >> 95);
            // The cut holds for denominators up to 6, and not for 7.
            let norm = (8192 + 257 + 1) * n.b as i128 * 4101;
            let sides = ((n.n1 as i128) << 20) + (1 << 19) + norm;
            assert!(6 * sides < p && 7 * sides > p, "{}", r.core.number);
            assert!(2 * n.n1 < 1 << 22 && 2 * n.slack < 1 << 33);
            assert!((rest_variance(r) == 1000) == (r.core.n == r.core.t));
            assert!(
                record(r).len() == RECORD + 16 * (r.groups[0] > 0) as usize && row(r.core.number).is_some()
            );
        }
        assert!(row(26).is_none());
    }

    #[test]
    fn a_record_tells_t_n_signers_and_moves_apart() {
        let r = Row { core: params::Row { t: 7, n: 12, signers: 9, ..ROWS[0].core }, moves: 6, ..ROWS[0] };
        let at = |i: usize| i64::from_le_bytes(record(&r)[8 * i..8 * i + 8].try_into().unwrap());
        assert_eq!([at(4), at(5), at(6), at(20)], [7, 12, 9, 6]);
    }

    #[test]
    fn records_differ_in_each_column() {
        let r = ROWS[0];
        let changed = [
            Row { b5: r.b5 + 1, ..r },
            Row { m1: r.m1 + 1, ..r },
            Row { slack: r.slack + 1, ..r },
            Row { comb: 64, ..r },
            Row { d0: r.d0 + 1, ..r },
            Row { centrings: 3, ..r },
            Row { moves: 6, ..r },
        ];
        for c in changed.iter() {
            assert!(record(c) != record(&r));
        }
        let forms = [(1, 192), (1, 228), (2, 192), (2, 228), (3, 192), (3, 228)];
        let all: Vec<Vec<u8>> =
            forms.iter().map(|&(kind, level)| record(&formed(201, Form { kind, level }).unwrap())).collect();
        assert!(
            all[0] == record(&r) && all[1..].iter().all(|x| x.len() == RECORD + 16 && x[..RECORD] == all[0])
        );
        assert!((0..6).all(|i| (0..i).all(|j| all[i] != all[j])));
        assert!(formed(201, Form { kind: 9, level: 192 }).is_none() && formed(26, Form::PLAIN).is_none());
        let (c, f) = (r.core, follows(&r));
        let columns =
            [201, 87, 1000, 663, 7, 10, 7, 11, c.dev1, c.dev2, c.dev0, r.b5, r.m1, r.d0, r.slack, c.level];
        let more = [
            9,
            3,
            128,
            5,
            10,
            c.bar,
            f.numbers.m0,
            f.numbers.b,
            f.numbers.constant,
            f.numbers.n1,
            f.far as i64,
        ];
        let want: Vec<u8> = columns.iter().chain(&more).flat_map(|x| x.to_le_bytes()).collect();
        assert!(record(&r) == want);
    }
}

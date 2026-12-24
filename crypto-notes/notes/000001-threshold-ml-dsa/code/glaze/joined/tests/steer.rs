//! Steering against a plain program of the rule, and the test of a file.
#[allow(dead_code)]
mod common;

use common::keys::Listed;
use common::keys::REDUCED;
use glaze::centred::File;
use glaze::centred::Refused;
use glaze::draw::Draw;
use glaze::fips;
use glaze::fips::Public;
use glaze::params::Q;
use glaze_joined::install;
use glaze_joined::rows;
use glaze_joined::rows::Row;
use glaze_joined::steer;
use glaze_joined::steer::Table;

type Ints = Vec<[i64; 256]>;

/// X^e a, for e below 512.
fn turned(a: &[i64; 256], e: usize) -> [i64; 256] {
    let (sign, e) = if e < 256 { (1, e) } else { (-1, e - 256) };
    core::array::from_fn(|i| if i >= e { sign * a[i - e] } else { -sign * a[i + 256 - e] })
}

/// The rule as the specification writes it, in wide integers: U, w1, the commitment hash and the score.
fn plain(
    p: &Public,
    row: &Row,
    file: &File,
    mu: &[u8; 64],
    x: &[[u16; 256]],
) -> Option<(Ints, Ints, [u8; 64], u64)> {
    let (k, l, dev2) = (p.format.k(), p.format.l(), row.core.dev2);
    let image = |u: &Ints| -> Ints {
        let mut y = u.clone();
        y.resize(l + k, [0; 256]);
        p.image(&y).iter().map(|r| r.map(|v| v as i64)).collect()
    };
    let phase = |v: i64| (((v << 16) + Q / 2) / Q) % 65536;
    let coarse = |v: i64| (v + 8).rem_euclid(65536) / 16 % 256;
    let w: Ints =
        x.iter().map(|r| r.map(|v| (4092 * v as i64 + 2046 * row.core.signers as i64) % Q)).collect();
    let add = |a: &Ints, b: &Ints| -> Ints {
        a.iter().zip(b).map(|(s, t)| core::array::from_fn(|i| (s[i] + t[i]) % Q)).collect()
    };
    let r0 = ((((dev2 * dev2 + p.format.tau() as i64 * (1 << 26) / 12).isqrt() * 24 / 10) << 16) / Q) >> 4;
    let (v0, one) = (file.v0().map(|v| v as i64), core::array::from_fn(|i| (i == 0) as i64));
    let phases: Ints = image(&vec![v0]).iter().map(|r| r.map(phase)).collect();
    let mut best = (i64::MAX, Vec::new());
    for b in 0..1usize << row.centrings {
        let v = add(&w, &image(&vec![[0; 256], turned(&one, b)]));
        let y = file.centre(&v[0].map(|s| s as u32)).map(|s| s as i64);
        let c1: Ints = add(&v, &image(&vec![y])).iter().map(|r| r.map(|s| coarse(phase(s) + 2048))).collect();
        for e in 0..512 {
            let mut score = 0;
            for r in 0..k {
                for (s, t) in c1[r].iter().zip(turned(&phases[r], e)) {
                    let u = (s + coarse(t)) % 256;
                    score += (r0 - u.min(256 - u)).max(0).pow(2);
                }
            }
            if score < best.0 {
                let (step, half) = (turned(&v0, e), (Q - 1) / 2);
                let first = core::array::from_fn(|i| (y[i] + step[i] + half).rem_euclid(Q) - half);
                best = (score, vec![first, turned(&one, b)]);
            }
        }
    }
    let mut u = best.1;
    let parts: Vec<_> =
        add(&w, &image(&u)).iter().map(|r| fips::decompose(p.format, &r.map(|s| s as u32))).collect();
    u.resize(l, [0; 256]);
    let mut near: Vec<usize> = (0..256 * k).collect();
    near.sort_by_key(|&s| (-parts[s / 256].1[s % 256].abs(), s));
    let (r1, mut pick) = ((dev2 * 24 / 10) >> 6, None::<(Ints, [u8; 64], u64)>);
    for choice in 0..1usize << row.moves {
        let mut w1: Vec<_> = parts.iter().map(|s| s.0).collect();
        let mut low: Ints = parts.iter().map(|s| s.1.map(|v| (v >> 6) as i64)).collect();
        for n in (0..row.moves as usize).filter(|n| choice >> n & 1 == 1) {
            let (r, i) = (near[n] / 256, near[n] % 256);
            let m = if parts[r].1[i] >= 0 { 1 } else { -1 };
            w1[r][i] = (w1[r][i] as i64 + m).rem_euclid(16) as u32;
            low[r][i] -= 8184 * m;
        }
        let (c_tilde, c) = fips::challenge(p.format, mu, &w1);
        if !glaze::steer::admissible(p.format, &c) {
            continue;
        }
        let mut score = 0;
        for r in 0..k {
            for (s, t) in low[r].iter().zip(glaze::ring::mul_sparse(&c, &p.t0[r].map(|v| (v + 32) >> 6))) {
                let g = 4092 - (s + t).abs();
                let close = (r1 - g.abs()).max(0);
                score += (if g >= 0 { close * close } else { 2 * r1 * r1 - close * close }) as u64;
            }
        }
        if pick.as_ref().is_none_or(|best| score < best.2) {
            pick = Some((w1.iter().map(|r| r.map(|v| v as i64)).collect(), c_tilde, score));
        }
        if x[0][0].is_multiple_of(256) {
            break;
        }
    }
    pick.map(|(w1, c_tilde, score)| (u, w1, c_tilde, score))
}

fn public(row: &Row) -> Public {
    let mut d = Draw::new("glaze-joined/test", &[b"key"]);
    let key: Ints = (0..row.core.format.l() + row.core.format.k())
        .map(|_| [0; 256].map(|_: i64| d.below(9) as i64 - 4))
        .collect();
    Public::of_key(row.core.format, [1; 32], &key)
}

fn cells(d: &mut Draw, k: usize) -> Vec<[u16; 256]> {
    (0..k).map(|_| [0; 256].map(|_: u16| d.below(2048) as u16)).collect()
}

#[test]
fn the_pick_is_that_of_the_plain_rule() {
    let mut stream = vec![0u8; REDUCED.len()];
    Draw::new("glaze/test-file", &[]).fill(&mut stream);
    for number in [203, 213] {
        let row = rows::row(number).unwrap();
        let (p, mut d) = (public(&row), Draw::new("glaze-joined/test", &[b"cells", &[number]]));
        for (n, bytes) in [REDUCED, REDUCED, &stream[..], REDUCED].into_iter().enumerate() {
            let (table, file) =
                (Table::new(&p, &row, File::read(bytes).unwrap()), File::read(bytes).unwrap());
            let (mut x, mu) = (cells(&mut d, p.format.k()), [n as u8; 64]);
            if n == 3 {
                x[0][0] = 768;
            }
            let pick = steer::steer(&table, &mu, &x).expect("a pick");
            let (u, w1, c_tilde, score) = plain(&p, &row, &file, &mu, &x).expect("a pick");
            let high: Ints = pick.w1.iter().map(|r| r.map(|v| v as i64)).collect();
            assert!(pick.offset == u && high == w1 && pick.c_tilde == c_tilde && pick.score == score);
            assert!(fips::challenge(p.format, &mu, &pick.w1) == (pick.c_tilde, pick.c));
            // Controls: fewer centrings or fewer moves give another pick.
            let fewer = [Row { centrings: 0, ..row }, Row { moves: 1, ..row }];
            let other = |r: &Row| plain(&p, r, &file, &mu, &x).map(|s| s.2) != Some(c_tilde);
            assert!(n != 0 || fewer.iter().all(other));
        }
    }
}

#[test]
fn edge_sums_and_lengths() {
    let row = rows::row(207).unwrap();
    let (p, file) = (public(&row), || File::read(REDUCED).unwrap());
    let table = Table::new(&p, &row, file());
    for value in [0, 1, 2047, u16::MAX] {
        let x = vec![[value; 256]; 8];
        let pick = steer::steer(&table, &[3; 64], &x).map(|s| s.c_tilde);
        assert!(pick == plain(&p, &row, &file(), &[3; 64], &x).map(|s| s.2));
    }
    assert!(steer::steer(&table, &[3; 64], &vec![[0; 256]; 7]).is_none());
    // With no move there is one point, which is void four times in five.
    let (table, mut d) =
        (Table::new(&p, &Row { moves: 0, ..row }, file()), Draw::new("glaze-joined/test", &[]));
    let void = (0..40).filter(|_| steer::steer(&table, &[4; 64], &cells(&mut d, 8)).is_none()).count();
    assert!((20..40).contains(&void), "{void}");
}

#[test]
fn install_tests_the_file_and_names_it() {
    let key = Listed::passing(&[207], 1, 1).under_reduced();
    let (p, refused) = (key.public(), |r: Result<install::Installed, Refused>| r.err());
    let good = install::install(&p, &key.list, 207, REDUCED, None).expect("a true file passes");
    let again = install::install(&p, &key.list, 207, REDUCED, Some(good.passed())).expect("a kept pass");
    assert!(good.name() == again.name() && good.name()[0] == 207);
    let mut other = REDUCED.to_vec();
    other[300_000] ^= 1;
    let assumed = install::install(&p, &key.list, 207, &other, key.assumed(207, &other)).expect("assumed");
    let twin = install::install(&p, &key.list, 207, REDUCED, key.assumed(207, REDUCED)).expect("assumed");
    assert!(assumed.name() != twin.name() && twin.name() != good.name());
    // A file of zeros with one unit centres nothing, and a pass for other bytes does not serve it.
    let mut unit = vec![0u8; REDUCED.len()];
    unit[618_304] = 1;
    assert!(refused(install::install(&p, &key.list, 207, &unit, Some(good.passed()))) == Some(Refused::Rate));
    let other_row = key.assumed(206, &unit);
    assert!(refused(install::install(&p, &key.list, 207, &unit, other_row)) == Some(Refused::Rate));
    let named = |row: &Row, bd, pd| install::name(row, &[bd; 64], &[pd; 64]);
    let row = rows::row(207).unwrap();
    assert!(named(&row, 1, 2) != named(&row, 3, 2));
    assert!(
        named(&row, 1, 2) != named(&row, 1, 3) && named(&row, 1, 2) != named(&Row { moves: 9, ..row }, 1, 2)
    );
    // The test gives the kept digest again, and the tables hold the key's t0 again after the test.
    let mut table = Table::new(&p, &row, File::read(REDUCED).unwrap());
    let (count, pd) = install::rate(&mut table, &row, &good.passed().bd).unwrap();
    assert!(pd == good.passed().pd && (row.core.bar..1024).contains(&count));
    let group = glaze_joined::keys::group(key.public(), None, good).unwrap();
    let (fresh, x) = (Table::new(&p, &row, File::read(REDUCED).unwrap()), vec![[5; 256]; 8]);
    let score = |t: &Table| steer::steer(t, &[1; 64], &x).map(|s| s.score);
    assert!(score(&group.steering) == score(&fresh) && score(&table) != score(&fresh));
    assert!(refused(install::install(&p, &key.list, 207, &REDUCED[1..], None)) == Some(Refused::Length));
    assert!(refused(install::install(&p, &key.list, 206, REDUCED, None)) == Some(Refused::Row));
    // A t0 of another length or range is refused, and a group takes the t0 of its tables.
    let with = |change: &dyn Fn(&mut Public)| {
        let mut p = key.public();
        change(&mut p);
        install::install(&p, &key.list, 207, REDUCED, key.assumed(207, REDUCED))
    };
    assert!(with(&|p| p.t0[7][255] = 4096).is_ok() && with(&|p| p.t0[0][0] = -4095).is_ok());
    assert!(with(&|p| p.t0[7][255] = 4097).is_err() && with(&|p| p.t0[0][0] = -4096).is_err());
    assert!(with(&|p| p.t0.truncate(7)).is_err());
    let tables = with(&|p| p.t0[1][1] = (p.t0[1][1] + 1) / 2 + 7).unwrap();
    assert!(glaze_joined::keys::group(key.public(), None, tables).is_err());
    assert!(refused(install::install(&p, &key.list, 26, REDUCED, None)) == Some(Refused::Row));
}

/// The count of Rate on each row under files that the maker makes for four seeds of A, in each format.
#[test]
#[ignore = "minutes"]
fn bars_hold_on_made_files() {
    let one = |number: u8, seed: u8| {
        let class = rows::row(number).unwrap();
        let k = class.core.format.k();
        let p = Public::from_parts(class.core.format, [seed; 32], &vec![[0; 256]; k], &vec![[0; 256]; k]);
        let mut basis = glaze_centred::Basis::make(&p, &glaze_centred::Alone).expect("a basis");
        let file = basis.file(&[seed; 32], &glaze_centred::Alone, |_| true).expect("a file");
        let bd = glaze::centred::digest(&p.rho, &file);
        for row in rows::ROWS.iter().chain(&rows::GROUPED).filter(|r| r.core.format == p.format) {
            let mut table = Table::new(&p, row, File::read(&file).unwrap());
            let count =
                (0..rows::TRIALS).filter(|&r| install::trial(&mut table, row, &bd, r as u16).0).count();
            println!("row {}, seed {seed}: {count} against {}", row.core.number, row.core.bar);
            assert!(count as i64 >= row.core.bar);
        }
    };
    std::thread::scope(|s| {
        for (number, seed) in [201, 211].into_iter().flat_map(|n| (21..25).map(move |seed| (n, seed))) {
            s.spawn(move || one(number, seed));
        }
    });
}

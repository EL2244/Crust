//! The lines of vectors/parts.txt: values of single functions on each row.
#![allow(missing_docs)]
use crate::admit::Admit;
use crate::file::File;
use crate::frame::{FIRST, bytes};
use crate::group::Group;
use crate::params::{CELL, Kind, Places, Row};
use crate::round::Grid;
use crate::spectrum::Tables;
use crate::test::Long;
use mldsa::{Q, SignedPoly};

pub type Lines = Vec<(String, String)>;

pub fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}
pub fn text<T: ToString>(x: impl IntoIterator<Item = T>) -> String {
    x.into_iter().map(|v| v.to_string()).collect::<Vec<_>>().join(" ")
}
pub fn stream(seed: &[u8], n: usize) -> Vec<u8> {
    let mut out = vec![0; n];
    crate::hash::shake256(seed, &mut out);
    out
}
/// The first 32 bytes of SHAKE256.
pub fn digest(b: &[u8]) -> String {
    hex(&stream(b, 32))
}
/// n values below the modulus: two bytes each of SHAKE256 on the seed, reduced.
fn below(seed: &[u8], n: usize, modulus: impl Fn(usize) -> u32) -> Vec<u16> {
    let b = stream(seed, 2 * n);
    (0..n).map(|p| (u32::from(u16::from_le_bytes([b[2 * p], b[2 * p + 1]])) % modulus(p)) as u16).collect()
}
/// The least value below end from which a test holds, or end.
fn least(end: u128, holds: impl Fn(u128) -> bool) -> u128 {
    let (mut lo, mut hi) = (0, end);
    while lo < hi {
        let mid = (lo + hi) / 2;
        if holds(mid) { hi = mid } else { lo = mid + 1 }
    }
    lo
}
/// The sums of the first 1 to 2 h weights of Round at eight centres, for a grid with N, D, e and h.
fn sums(g: &Grid, [n, d, e, h]: [u64; 4]) -> Vec<u8> {
    let (end, h, mut out) = (n * d + e, h as i32, Vec::new());
    for centre in [0, d - 1, 2 * d + d / 3, end / 3 + 17, end / 2, end - 3 * d, end - e - 1, end - 1] {
        let k0 = (centre / d).min(n - 1) as i32;
        let passed = |coin| match g.round(centre, coin) {
            (_, 1) => 2 * h,
            (k, _) if k <= k0 => k0 - k,
            (k, _) => k - k0 - 1 + h,
        };
        (0..2 * h).for_each(|i| out.extend(least(1 << 96, |coin| passed(coin) > i).to_le_bytes()));
    }
    out
}
/// In scored row number rho, from 0, the places 7 i + 11 rho + n mod 256 for i below m.
fn places(r: &Row, n: usize) -> Places {
    let mut at: Vec<u8> = (0..r.refined()).map(|x| (7 * (x % r.m) + 11 * (x / r.m) + n) as u8).collect();
    at.chunks_mut(r.m).for_each(|row| row.sort());
    Places { m: r.m, at }
}
/// (a p^2 + p) mod size - size // 2 at place p.
fn values(polys: usize, a: usize, size: usize) -> Vec<SignedPoly> {
    let value = |p: usize| ((a * p * p + p) % size) as i32 - size as i32 / 2;
    (0..polys).map(|l| core::array::from_fn(|i| value(256 * l + i))).collect()
}
pub fn words(x: &[SignedPoly]) -> Vec<u8> {
    x.iter().flatten().flat_map(|v| v.to_le_bytes()).collect()
}
pub fn longs(x: &[Long]) -> Vec<u8> {
    x.iter().flatten().flat_map(|v| v.to_le_bytes()).collect()
}
/// The value of the format's length that holds a number in its first four bytes and zeros after them.
fn value(r: &Row, x: u32) -> Vec<u8> {
    [&x.to_le_bytes()[..], &vec![0; r.tilde() - 4]].concat()
}
/// The files that the lines read.
fn files(stored: &[u8]) -> [(&'static str, Vec<u8>); 3] {
    let len = crate::FILE_BYTES;
    [("stored", stored.to_vec()), ("stream", stream(b"file", len)), ("ones", vec![255; len])]
}
/// A group on the matrix of the stored file, with t1 and t0 from formulas.
fn group(r: &Row) -> Box<Group> {
    let t1: Vec<[u32; 256]> =
        values(r.k2(), 5, 1024).iter().map(|p| core::array::from_fn(|i| (p[i] + 512) as u32)).collect();
    let mut pk = vec![0; r.set.pk_len()];
    mldsa::encode::pk_encode(r.set, &[1; 32], &t1, &mut pk);
    Group::new(r, &[2; 64], &[r.number; 64], &pk, values(r.k2(), 7, 8191), Vec::new()).unwrap()
}

/// The record, grids, the first part, encodings, filters, admission, the test and the samples.
fn of_numbers(r: &Row, put: &mut impl FnMut(&str, String)) {
    let (l, l0, fine) = (u64::from(r.l), u64::from(r.l0), u64::from(r.l * r.ratio));
    put("record", format!("{} {}", r.record().len(), hex(&r.digest())));
    put("wide", digest(&sums(&Grid::coarse(&r.wide()), [16 * l0, u64::from(CELL) / l0, 1, r.hw as u64])));
    put("coarse", digest(&sums(&Grid::coarse(r), [16 * l, r.coarse_step().into(), 1, r.ha as u64])));
    let step = r.bb * u64::from(r.fine_step());
    put("fine", digest(&sums(&Grid::fine(r), [16 * fine, step, r.bb, r.hb as u64])));
    let (first, mut y) = (gauss::Planes::new((1 << 40, r.b1), r.l1()), vec![[0; 256]; r.l1()]);
    let b = bytes(&[r.number; 64], FIRST, 0, 0, 0, 8 * first.words());
    let planes: Vec<u64> = b.0.chunks(8).map(|x| u64::from_le_bytes(x.try_into().unwrap())).collect();
    assert!(first.sample(&planes, &mut y));
    put("first", format!("{} {}", b.0.len(), digest(&words(&y))));
    let (mut a, mut b) = (Vec::new(), Vec::new());
    crate::pack::put_coarse(&mut a, r, &below(b"a", r.places(), |p| 16 * r.steps(p)));
    crate::pack::put_fine(&mut b, r, &below(b"b", r.refined(), |_| r.fine));
    put("enc", format!("{} {} {} {}", a.len(), digest(&a), b.len(), digest(&b)));
    let moves: Vec<u8> = crate::pick::moves(r.listed).iter().flat_map(|x| x.to_le_bytes()).collect();
    put("moves", digest(&moves));
    let tables = Tables::new();
    let fit = |x: &u32| crate::pick::fit(r, &tables, &value(r, *x));
    let found: Vec<u32> = (0..).filter(|x| fit(x).is_some()).take(4).collect();
    put("fit", text(&found));
    for (n, x) in found.iter().enumerate() {
        let (admit, spec, set) = (Admit::new(r), fit(x).unwrap().spec, places(r, n));
        let margin =
            admit.product(&tables, &spec, &set).map_or("none".into(), |p| format!("{} {}", p.v, p.x));
        put(&format!("admit {n}"), format!("{margin} {}", u8::from(admit.admits(&tables, &spec, &set))));
    }
    let (y, n, den) = (values(r.l1(), 3, 90_001), values(r.k2(), 5, 30_001), r.den() as i64);
    for (name, sign) in [("up", 1), ("down", -1)] {
        let long = |p: &SignedPoly| core::array::from_fn(|i| sign * (i64::from(p[i]) * den + i as i64 % den));
        let x: Vec<Long> = values(r.both(), 7, 2001).iter().map(long).collect();
        let (c, set) = (fit(&found[0]).unwrap().c, places(r, 0));
        let power = crate::test::power(r, &y, &n, &crate::test::shift(&c, &x).0, &set);
        let e = crate::test::exponent(r, &x, &c, &y, &n, &set);
        put(&format!("exponent {name}"), format!("{power} {e}"));
    }
    let d2 = i128::from(den * den);
    put("reduced", text([-1, 0, 1, d2 - 1, d2, d2 + 1, (d2 << 60) + 5].map(|e| crate::test::reduced(r, e))));
    let edge = |p: usize, sign: i64| {
        least(1 << 50, |v| {
            let mut x = vec![[0; 256]; r.both()];
            x[p / 256][p % 256] = sign * v as i64;
            !crate::test::in_range(r, &x)
        })
    };
    let last = 256 * r.l1();
    put(
        "range",
        text([den as u128, edge(0, 1), edge(last - 1, -1), edge(last, 1), edge(256 * r.both() - 1, -1)]),
    );
    for first in [0, (1 << 20) + 62, (999 << 20) + 5] {
        let count = crate::samples::batch_len(first, first + 3);
        let (found, short) = crate::samples::batch(r, &tables, &[1; 32], &[2; 64], first, count as usize);
        let one = |s: &crate::samples::Sample| {
            let c: Vec<u8> = (0..256).map(|i| s.c.back[255 - i] as u8).collect();
            [&c[..], &s.sets[..r.refined()]].concat()
        };
        let all: Vec<u8> = found.iter().flat_map(one).collect();
        put(&format!("samples {first}"), format!("{count} {short} {}", digest(&all)));
    }
    for (name, b) in [("zeros", [0; 136]), ("short", [255; 136])] {
        let c = crate::samples::terms(&b, r.terms());
        put(&format!("terms {name}"), c.map_or("none".into(), |c| digest(&c.map(|x| x as u8))));
    }
}

/// All picks in the order of their ranks, on the row with nk = ng, and the pick under one label on the row itself.
fn picks(g: &mut Group, mu: &[u8; 64], label: &[u8; 64], a: &[u32], set: &Places) -> String {
    let show = |x: Option<crate::pick::Pick>| {
        let w1 = |x: &crate::pick::Pick| x.w1.iter().flatten().map(|&v| v as u8).collect::<Vec<_>>();
        x.map_or("none".to_string(), |x| digest(&[x.ctilde.clone(), w1(&x)].concat())[..16].to_string())
    };
    let (own, nk) = (show(crate::pick::pick(g, mu, label, a, set)), g.row.nk);
    g.row.nk = g.row.ng;
    let rank = |u: usize| core::array::from_fn(|i| if i == 0 { u as u8 } else { 0 });
    let all = text((0..g.row.ng).map(|u| show(crate::pick::pick(g, mu, &rank(u), a, set))));
    g.row.nk = nk;
    format!("{all} / {own}")
}

/// Pads, files, offsets, places and picks under a group.
fn of_group(r: &Row, stored: &[u8], put: &mut impl FnMut(&str, String)) {
    let mut g = group(r);
    let (low, high) =
        (crate::view::low(&g, 3, &[4; 48]).unwrap(), crate::view::high(&g, 3, &[5; 48]).unwrap());
    put("low", digest(&[&low.cm[..], &low.pads.0].concat()));
    put("high", digest(&[&high.cm[..], &high.top.0, &high.fine.0].concat()));
    let x = crate::nonce::draw(&g, &[r.number; 64], 1).unwrap();
    let k: Vec<u8> = x.k.0.iter().flatten().flat_map(|v| v.to_le_bytes()).collect();
    put("nonce", digest(&[words(&x.y.0), words(&x.n.0), k].concat()));
    let files = files(stored).map(|(name, b)| (name, File::install(&g, &b).unwrap()));
    let base = below(&[r.number], r.places(), |p| 16 * r.steps(p));
    for (name, f) in &files {
        let w = core::array::from_fn(|p| (p * p * p * 7919 % Q as usize) as u32);
        put(&format!("file {name}"), format!("{} {}", hex(&f.name()[..16]), digest(&words(&[f.centre(&w)]))));
        for e in [0, 511, 40_000, 65_535] {
            let x = f.off(&g, e, &base);
            let o: Vec<u8> = x.o.iter().flat_map(|v| v.to_le_bytes()).collect();
            put(&format!("off {name} {e}"), digest(&[words(&[x.u0]), o].concat()));
        }
    }
    for (name, f) in &files[..2] {
        let rate = f.rate(&g, &[r.number; 32]).unwrap();
        put(
            &format!("rate {name}"),
            text([rate.hints, rate.squares, rate.largest.into(), rate.most, rate.passes().into()]),
        );
    }
    let top: Vec<u8> = below(b"top", r.places(), |_| 16).iter().map(|&x| x as u8).collect();
    let (sum, pads) = (below(b"sum", r.refined(), |_| r.fine), below(b"pads", r.refined(), |_| 9 * r.fine));
    for n in 0..2u8 {
        let (set, o) = (places(r, n.into()), files[0].1.off(&g, 1000 * u16::from(n), &base).o);
        let a = crate::pick::point(r, &base, &top, &sum, &pads, &set, &o);
        let label = crate::pick::label(&[n; 64], &[n; 96], n.into());
        put(&format!("pick {n}"), picks(&mut g, &[n; 64], &label, &a, &set));
    }
    // The name of this line holds the sums and the index that the search gives.
    let (file, search) = (&files[0].1, crate::steer::Steering::new(&g, &files[0].1));
    let base = |n: u8| below(&[r.number, n], r.places(), |p| 16 * r.steps(p));
    let (n, e) = (0..).find_map(|n| Some((n, search.steer(&g, file, &base(n))?))).unwrap();
    let o = file.off(&g, e, &base(n)).o;
    let score = crate::view::score(r, &crate::view::gains(r, &base(n), &o));
    let set = crate::view::places(r, &[1; 64], &[2; 48], 3, &base(n), &o).unwrap();
    put(&format!("set {n} {e}"), format!("{score} {}", digest(&set.at)));
    // All places lie at one distance from an edge and t0 is zero, so places and scores tie.
    g.low = vec![[0; 256]; r.k2()];
    let a: Vec<u32> = (0..r.places()).map(|p| if p % 2 == 0 { 1000 } else { CELL - 999 }).collect();
    put("ties", picks(&mut g, &[6; 64], &[7; 64], &a, &places(r, 0)));
    put("centres", picks(&mut g, &[6; 64], &[7; 64], &vec![0; r.places()], &places(r, 0)));
    // A list that ends at the last candidate that the pick needs, and one that ends before it.
    let (all, set) = (g.moves.clone(), places(r, 0));
    let need = least(all.len() as u128, |len| {
        let mut twin = group(r);
        (twin.low, twin.moves) = (g.low.clone(), all[..len as usize].to_vec());
        crate::pick::pick(&twin, &[6; 64], &[7; 64], &a, &set).is_some()
    });
    put("needs", need.to_string());
}

/// The lines of one row.
pub fn of_row(number: u8, stored: &[u8], out: &mut Lines) {
    let r = Row::find(number).unwrap();
    let mut put = |name: &str, value: String| out.push((format!("{number} {name}"), value));
    of_numbers(&r, &mut put);
    of_group(&r, stored, &mut put);
    match r.kind {
        Kind::Fixed => crate::fixed_set::vectors::of_row(&r, &mut put),
        Kind::Pieces => crate::pieces::vectors::of_row(&r, &mut put),
        Kind::Groups => crate::groups::vectors::of_row(&r, &mut put),
    }
}

/// The lines that read no row: Tri, Accept, and residues modulo p'.
pub fn of_no_row(out: &mut Lines) {
    for square in [1u64, 6 << 28, 25_350_000_000] {
        let w = crate::pick::Width::new(square);
        let at = [0, 1, 100_000, 250_000, 261_887, 261_888, 261_889, 270_000, 400_000, -261_888, -900_000];
        out.push((format!("tri {square}"), text(at.map(|v| w.tri(v)))));
    }
    for e in [-1i128, 0, 1 << 20, 1 << 80, 3 << 80, (1 << 87) - (1 << 20), 1 << 87, 1 << 125] {
        let refused = least(1 << 96, |coin| !crate::test::accept(e, &coin.to_le_bytes()[..12]));
        out.push((format!("accept {e}"), refused.to_string()));
    }
    let at = [0i64, 1, -1, 1_048_572, 1_048_573, -1_048_573, 1 << 30, -(1 << 30), (1 << 60) + 7];
    out.push(("residues".into(), text(at.map(crate::prime::reduce_signed))));
    out.push(("inverses".into(), text([1, 2, 25, 1_048_572].map(crate::prime::inverse))));
}

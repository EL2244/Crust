//! Each case is a function of words that calls one part of Rust's library, of zeroize, subtle or ct. The first four
//! words of the input are numbers, and the words after them are a list of any length.
// The cases call the library in the forms under test, which lints would rewrite.
#![allow(clippy::all)]
use core::cmp::Ordering;
use core::time::Duration;
use std::collections::BTreeMap;
use std::sync::Arc;

use subtle::Choice;
use subtle::ConditionallySelectable;
use subtle::ConstantTimeEq;
use zeroize::Zeroize;
use zeroize::Zeroizing;

fn opt(o: Option<u64>) -> Vec<u64> {
    match o {
        Some(x) => vec![x],
        None => Vec::new(),
    }
}
fn size(o: Option<usize>) -> Option<u64> {
    match o {
        Some(x) => Some(x as u64),
        None => None,
    }
}
fn result(a: &[u64]) -> Result<u64, u64> {
    if a[0] & 1 == 1 { Ok(a[1]) } else { Err(a[2]) }
}
fn wide(low: u64, high: u64) -> u128 {
    low as u128 | (high as u128) << 64
}
fn halves(x: u128) -> Vec<u64> {
    vec![x as u64, (x >> 64) as u64]
}
fn widen(out: &mut Vec<u64>, b: &[u8]) {
    for &x in b {
        out.push(x as u64);
    }
}
fn bytes(a: &[u64]) -> Vec<u8> {
    let mut out = Vec::new();
    for &x in &a[4..] {
        out.push(x as u8);
    }
    out
}
fn zip_chunks(out: &mut Vec<u64>, x: &[u64], y: &[u64]) {
    for (&p, w) in x.iter().zip(y.chunks_exact(2)) {
        out.push(p);
        out.push(w[1]);
    }
}
fn zip_places(out: &mut Vec<u64>, x: &[u64], y: &[u64]) {
    for (j, (&p, q)) in x.iter().zip(y).enumerate() {
        out.push(j as u64);
        out.push(p ^ *q);
    }
}
fn order(o: Ordering) -> u64 {
    match o {
        Ordering::Less => 0,
        Ordering::Equal => 1,
        Ordering::Greater => 2,
    }
}
fn flip(v: &mut [u64]) {
    for p in v.iter_mut() {
        *p ^= 1;
    }
}
#[derive(Clone)]
struct Both<'a> {
    p: u64,
    q: &'a [u64],
    r: usize,
}
fn fill(out: &mut [u64], k: usize, x: &[u64; 3]) {
    out[k..k + 3].copy_from_slice(x);
}
fn option_step(o: Option<u64>, y: u64) -> Option<u64> {
    let x = o?;
    Some(x + y)
}
fn result_step(r: Result<u64, u64>, y: u64) -> Result<u64, u64> {
    let x = r?;
    Ok(x + y)
}
/// A type whose cleared value is not zero.
#[derive(Clone, Copy)]
struct Own(u64);
impl Default for Own {
    fn default() -> Self {
        Own(7)
    }
}
impl zeroize::DefaultIsZeroes for Own {}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Id(u64);
fn live(m: &mut BTreeMap<Id, u64>, k: Id) -> &mut u64 {
    match m.get_mut(&k) {
        Some(at) => at,
        None => panic!("a live key"),
    }
}
fn level(m: &mut BTreeMap<Vec<u8>, (u64, u64)>, k: Vec<u8>, d: u64) -> &mut u64 {
    let a = m.entry(k).or_insert((0, d));
    a.1 += 1;
    &mut a.0
}
fn above(m: &BTreeMap<Id, u64>, v: u64) -> Vec<Id> {
    let all = m.iter();
    all.filter(|(_, x)| **x >= v).map(|(&k, _)| k).collect()
}
fn number_step(m: &mut BTreeMap<Id, u64>, out: &mut Vec<u64>, x: u64) {
    let (k, v) = (Id(x >> 4 & 7), x >> 8 & 15);
    match x & 15 {
        0 | 1 | 2 | 3 | 4 | 5 => out.push(m.insert(k, v).map_or(99, |y| y)),
        6 | 7 => out.push(m.remove(&k).map_or(99, |y| y)),
        8 => out.push(m.get(&k).map_or(99, |y| *y)),
        9 => out.push(u64::from(m.contains_key(&k))),
        10 => {
            if let Some(y) = m.get_mut(&k) {
                *y += v;
            }
        }
        11 => {
            if m.contains_key(&k) || v == 0 {
                *live(m, k) = v;
            }
        }
        12 => {
            if m.contains_key(&k) || v == 0 {
                out.push(m[&k]);
            }
        }
        13 => {
            *m.entry(k).or_insert(v) += 1;
        }
        14 => {
            for j in above(m, v) {
                out.push(j.0);
            }
        }
        _ => {
            if v < 3 {
                m.clear();
            }
            out.push(u64::from(m.is_empty()));
        }
    }
}
/// Each word is one call on a map, and the entries are given at the end.
fn map_numbers(a: &[u64]) -> Vec<u64> {
    let mut m = BTreeMap::new();
    let mut out = Vec::new();
    for &x in a {
        number_step(&mut m, &mut out, x);
    }
    for (k, v) in m.iter() {
        out.push(k.0);
        out.push(*v);
    }
    out
}
fn bytes_step(m: &mut BTreeMap<Vec<u8>, (u64, u64)>, out: &mut Vec<u64>, x: u64) {
    let key = [(x & 1) as u8, (x >> 1 & 1) as u8 * 200, (x >> 2 & 1) as u8];
    let unit = level(m, key[..(x >> 3 & 3) as usize].to_vec(), x >> 5 & 15);
    *unit += 2;
    out.push(*unit);
}
fn map_bytes(a: &[u64]) -> Vec<u64> {
    let mut m = BTreeMap::new();
    let mut out = Vec::new();
    for &x in a {
        bytes_step(&mut m, &mut out, x);
    }
    for (k, v) in m.iter() {
        widen(&mut out, k);
        out.push(v.0);
        out.push(v.1);
    }
    out
}

/// The calls on Duration. main.rs makes the two values, since no translated code makes one.
pub fn time(case: u32, x: Duration, y: Duration, n: u32) -> Vec<u64> {
    match case {
        0 => vec![
            u64::from(x == y),
            order(x.cmp(&y)),
            x.partial_cmp(&y).map_or(9, |o| order(o)),
            u64::from(x.is_zero()),
        ],
        1 => halves(x.max(y).as_nanos()),
        2 => match x.checked_sub(y) {
            Some(z) => halves(z.as_nanos()),
            None => Vec::new(),
        },
        3 => {
            let mut z = x;
            z += y;
            halves(z.as_nanos())
        }
        _ => halves((x * n).as_nanos()),
    }
}
/// The names of the cases of time.
pub const TIMES: &[&str] = &["time_order", "time_max", "time_checked_sub", "time_add_assign", "time_mul"];

/// The calls on String. main.rs makes the two values, since no translated code makes one.
pub fn text(case: u32, x: &String, y: &String) -> Vec<u64> {
    let mut out = Vec::new();
    match case {
        0 => widen(&mut out, x.as_bytes()),
        1 => widen(&mut out, y.clone().as_bytes()),
        _ => out.push(u64::from(*x == *y)),
    }
    out
}
/// The names of the cases of text.
pub const TEXTS: &[&str] = &["text_bytes", "text_clone", "text_eq"];

fn c_then_some(a: &[u64]) -> Vec<u64> {
    opt((a[0] & 1 == 1).then_some(a[1]))
}
fn c_then(a: &[u64]) -> Vec<u64> {
    opt((a[0] & 1 == 1).then(|| a[1] + a[2]))
}
fn c_option_try(a: &[u64]) -> Vec<u64> {
    opt(option_step((a[0] & 1 == 1).then_some(a[1]), a[2]))
}
fn c_result_try(a: &[u64]) -> Vec<u64> {
    match result_step((a[0] & 1 == 1).then_some(a[1]).ok_or(a[2]), a[3]) {
        Ok(x) => vec![0, x],
        Err(e) => vec![1, e],
    }
}
fn c_is_ok_and(a: &[u64]) -> Vec<u64> {
    let y = a[2];
    vec![u64::from(result(a).is_ok_and(|x| x + 1 > y))]
}
fn c_unwrap_or(a: &[u64]) -> Vec<u64> {
    vec![result(a).unwrap_or(a[3])]
}
fn c_result_ok(a: &[u64]) -> Vec<u64> {
    opt(result(a).ok())
}
fn c_map_err(a: &[u64]) -> Vec<u64> {
    let y = a[3];
    match result(a).map_err(|e| e + y) {
        Ok(x) => vec![0, x],
        Err(e) => vec![1, e],
    }
}
fn c_expect_unwrap(a: &[u64]) -> Vec<u64> {
    let x = result(a).ok().expect("a value");
    let y = u32::try_from(u128::from(a[3] as u32) + a[2] as u128).expect("fits");
    vec![x, y as u64]
}
fn c_u8_try_from(a: &[u64]) -> Vec<u64> {
    vec![
        u8::try_from(a[0] as usize).unwrap_or(u8::MAX) as u64,
        u64::from(u8::try_from(a[0] as usize).ok().is_some()),
    ]
}
fn c_usize_try_from(a: &[u64]) -> Vec<u64> {
    match usize::try_from(a[0] as u32) {
        Ok(x) => vec![x as u64],
        Err(_) => vec![],
    }
}
fn c_u32_try_from(a: &[u64]) -> Vec<u64> {
    match u32::try_from(wide(a[0], a[1])) {
        Ok(x) => vec![x as u64],
        Err(_) => vec![],
    }
}
fn c_contains(a: &[u64]) -> Vec<u64> {
    let (lo, hi, x) = (a[0], a[1], a[2]);
    vec![
        u64::from((lo as u8..=hi as u8).contains(&(x as u8))),
        u64::from((lo as u16..=hi as u16).contains(&(x as u16))),
        u64::from((lo as u32..=hi as u32).contains(&(x as u32))),
        u64::from((lo as usize..=hi as usize).contains(&(x as usize))),
    ]
}
fn c_contains_spent(a: &[u64]) -> Vec<u64> {
    let mut r = (a[0] % 4) as u16..=(a[1] % 4) as u16;
    let mut out = Vec::new();
    for _ in 0..a[2] as usize % 6 {
        out.push(r.next().map_or(99, |x| x as u64));
    }
    out.push(u64::from(r.contains(&((a[3] % 5) as u16))));
    out
}
fn c_range_inclusive(a: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    for j in (a[0] as u16)..=(a[0] as u16).saturating_add(a[1] as u16 % 4) {
        out.push(j as u64);
    }
    for j in 1..=(a[2] % 5) as u16 {
        out.push(j as u64);
    }
    out
}
fn c_ranges(a: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    for j in a[0] as u8..a[1] as u8 {
        out.push(j as u64);
    }
    for j in (a[2] % 9) as u16..(a[3] % 9) as u16 {
        out.push(j as u64);
    }
    out
}
fn c_slice_all(a: &[u64]) -> Vec<u64> {
    let y = a[0];
    let mut it = a[4..].iter();
    let b = it.all(|&x| x + 1 != y);
    let mut out = vec![u64::from(b)];
    for &x in it {
        out.push(x);
    }
    out
}
fn c_slice_any(a: &[u64]) -> Vec<u64> {
    let y = a[0];
    let mut it = a[4..].iter();
    let b = it.any(|&x| x + 1 == y);
    let mut out = vec![u64::from(b)];
    for &x in it {
        out.push(x);
    }
    out
}
fn c_range_any(a: &[u64]) -> Vec<u64> {
    let k = &a[4..];
    vec![u64::from((1..k.len()).any(|i| k[..i].contains(&k[i])))]
}
fn c_windows_all(a: &[u64]) -> Vec<u64> {
    vec![u64::from(a[4..].windows(2).all(|w| w[0] < w[1]))]
}
fn c_windows(a: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    for w in a[4..].windows(a[0] as usize % 5) {
        out.push(w.len() as u64);
        out.extend_from_slice(w);
    }
    out
}
fn c_chunks(a: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    for w in a[4..].chunks(a[0] as usize % 5) {
        out.push(w.len() as u64);
        out.extend_from_slice(w);
    }
    out
}
fn c_chunks_large(a: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    for w in a[4..].chunks(a[0] as usize) {
        out.push(w.len() as u64);
    }
    for w in a[4..].windows(a[1] as usize) {
        out.push(w.len() as u64);
    }
    out
}
fn c_chunks_map_collect(a: &[u64]) -> Vec<u64> {
    let b = bytes(a);
    let w: Vec<u16> = b.chunks(2).map(|w| u16::from_le_bytes([w[0], w[1]]) % 512).collect();
    let mut out = Vec::new();
    for x in w {
        out.push(x as u64);
    }
    out
}
fn c_chunks_exact(a: &[u64]) -> Vec<u64> {
    let b = bytes(a);
    let w: Vec<u16> = b.chunks_exact(2).map(|w| u16::from_le_bytes([w[0], w[1]])).collect();
    let mut out = Vec::new();
    for &x in w.iter() {
        out.push(x as u64);
    }
    for w in a[4..].chunks_exact(a[0] as usize % 4) {
        out.extend_from_slice(w);
    }
    out
}
fn c_zip_enumerate(a: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    let (x, y) = (&a[..4], &a[4..]);
    zip_places(&mut out, x, y);
    zip_chunks(&mut out, x, y);
    out
}
fn c_position(a: &[u64]) -> Vec<u64> {
    let y = a[0];
    opt(size(a[4..].iter().position(|&x| x == y)))
}
fn c_filter_map_collect(a: &[u64]) -> Vec<u64> {
    let y = a[0];
    a[4..].iter().filter(|x| **x != y).map(|&x| x + 1).collect()
}
fn c_array_into_iter(a: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    for x in [a[0], a[1], a[2]] {
        out.push(x);
    }
    for s in [&a[..1], &a[4..]] {
        out.extend_from_slice(s);
    }
    out
}
fn c_split_first_chunk(a: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    if let Some((h, r)) = a[4..].split_first_chunk::<3>() {
        out.extend_from_slice(h);
        out.push(77);
        out.extend_from_slice(r);
    }
    if let Some((h, r)) = a[4..].split_first_chunk::<0>() {
        out.extend_from_slice(h);
        out.push(r.len() as u64);
    }
    out
}
fn c_as_chunks(a: &[u64]) -> Vec<u64> {
    let (x, r) = a[4..].as_chunks::<3>();
    let mut out = vec![x.len() as u64];
    for p in x {
        out.extend_from_slice(p);
    }
    out.push(77);
    out.extend_from_slice(r);
    if let Some(p) = x.get(a[0] as usize % 4) {
        out.push(p[2]);
    }
    out
}
fn c_as_flattened(a: &[u64]) -> Vec<u64> {
    let (x, _) = a[4..].as_chunks::<2>();
    x.as_flattened().to_vec()
}
fn c_first_last(a: &[u64]) -> Vec<u64> {
    let s = &a[4..];
    vec![
        s.first().map_or(99, |&x| x),
        s.last().map_or(99, |&x| x),
        u64::from(s.first().is_some_and(|&x| x >= 1)),
        u64::from(s.is_empty()),
    ]
}
fn c_split(a: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    if let Some((x, y)) = a[4..].split_at_checked(a[0] as usize) {
        out.extend_from_slice(y);
        out.push(77);
        out.extend_from_slice(x);
    }
    if let Some((&x, y)) = a[4..].split_first() {
        out.extend_from_slice(y);
        out.push(x);
    }
    out
}
fn c_split_at_mut(a: &[u64]) -> Vec<u64> {
    let mut v = a[4..].to_vec();
    let s = &mut v[..];
    let (x, y) = s.split_at_mut(a[0] as usize % 6);
    x[0] = 5;
    y[a[1] as usize % 3] = 6;
    v
}
fn c_slice_index(a: &[u64]) -> Vec<u64> {
    let s = &a[4..];
    let (i, j) = (a[0] as usize % 8, a[1] as usize % 8);
    let mut out = Vec::new();
    match a[2] % 4 {
        0 => out.extend_from_slice(&s[i..j]),
        1 => out.extend_from_slice(&s[i..]),
        2 => out.extend_from_slice(&s[..j]),
        _ => out.push(s[i]),
    }
    out
}
fn c_array_index_mut(a: &[u64]) -> Vec<u64> {
    let mut x = [1u64; 8];
    let (i, j) = (a[0] as usize % 10, a[1] as usize % 10);
    match a[2] % 4 {
        0 => x[i..j].copy_from_slice(&a[4..]),
        1 => x[i..].copy_from_slice(&a[4..]),
        2 => x[..j].copy_from_slice(&a[4..]),
        _ => x[i] = a[3],
    }
    x.to_vec()
}
fn c_try_into_array(a: &[u64]) -> Vec<u64> {
    let b = a[0].to_le_bytes();
    let y: [u8; 4] = b[..a[1] as usize % 3 + 3].try_into().unwrap();
    vec![u32::from_le_bytes(y) as u64]
}
fn c_try_from_slice(a: &[u64]) -> Vec<u64> {
    let b = bytes(a);
    let mut out = Vec::new();
    if let Ok(x) = <&[u8; 3]>::try_from(&b[..]) {
        out.push(x[2] as u64);
    }
    out
}
fn c_iter_mut(a: &[u64]) -> Vec<u64> {
    let mut x = [a[0], a[1], a[2]];
    for p in x.iter_mut() {
        *p += a[3];
    }
    let mut v = a[4..].to_vec();
    flip(&mut v);
    v.extend_from_slice(&x);
    v
}
fn c_from_fn(a: &[u64]) -> Vec<u64> {
    let x: [u64; 5] = core::array::from_fn(|i| a[i] + i as u64);
    let y: [[u64; 2]; 2] = core::array::from_fn(|i| core::array::from_fn(|j| a[2 * i + j]));
    vec![x[0], x[1], x[2], x[3], x[4], y[0][1], y[1][0]]
}
fn c_from_fn_order(a: &[u64]) -> Vec<u64> {
    let mut n = a[0] % 1000;
    let x: [u64; 4] = core::array::from_fn(move |i| {
        n = 3 * n + i as u64;
        n
    });
    x.to_vec()
}
fn c_map_or(a: &[u64]) -> Vec<u64> {
    let y = a[2];
    vec![(a[0] & 1 == 1).then_some(a[1]).map_or(a[3], |x| x + y)]
}
fn c_option_calls(a: &[u64]) -> Vec<u64> {
    let y = a[2];
    let mut o = (a[0] & 1 == 1).then_some(a[1]);
    let mut out = vec![u64::from(o.as_ref().is_some_and(|x| *x > y)), u64::from(o.is_none())];
    out.extend_from_slice(&opt(o.filter(|x| *x + 1 > y)));
    out.extend_from_slice(&opt(o.take()));
    out.extend_from_slice(&opt(o));
    out
}
fn c_sum_i64(a: &[u64]) -> Vec<u64> {
    let s: i64 = (4..a.len()).map(|j| a[j] as i64).sum();
    vec![s as u64]
}
fn c_sum_u128(a: &[u64]) -> Vec<u64> {
    let y = a[0];
    let s: u128 = a[4..].iter().map(|&x| wide(x, y)).sum();
    halves(s)
}
fn c_sum_u64(a: &[u64]) -> Vec<u64> {
    vec![a[4..].iter().sum()]
}
fn c_reverse_bits(a: &[u64]) -> Vec<u64> {
    vec![(a[0] as u8).reverse_bits() as u64, (a[0] as u32).reverse_bits() as u64]
}
fn c_abs(a: &[u64]) -> Vec<u64> {
    vec![(a[0] as i32).abs() as u64]
}
fn c_wrapping_neg(a: &[u64]) -> Vec<u64> {
    vec![(a[0] as u32).wrapping_neg() as u64, (a[0] as i16).wrapping_neg() as u64]
}
fn c_div_ceil(a: &[u64]) -> Vec<u64> {
    halves(wide(a[0], a[1]).div_ceil(wide(a[2], a[3])))
}
fn c_black_box(a: &[u64]) -> Vec<u64> {
    vec![core::hint::black_box(a[0])]
}
fn c_wrapping_i32(a: &[u64]) -> Vec<u64> {
    let (x, y) = (a[0] as i32, a[1] as i32);
    vec![
        x.wrapping_add(y) as u64,
        x.wrapping_sub(y) as u64,
        x.wrapping_mul(y) as u64,
        (a[2] as i64).wrapping_sub(a[3] as i64) as u64,
    ]
}
fn c_wrapping_unsigned(a: &[u64]) -> Vec<u64> {
    let (x, y) = (a[0], a[1]);
    let mut out = vec![
        (x as u32).wrapping_add(y as u32) as u64,
        (x as u32).wrapping_sub(y as u32) as u64,
        x.wrapping_add(y),
        x.wrapping_sub(y),
        x.wrapping_mul(y),
        (x as usize).wrapping_add(y as usize) as u64,
        (x as usize).wrapping_mul(y as usize) as u64,
    ];
    let (p, q) = (wide(a[0], a[1]), wide(a[2], a[3]));
    out.extend_from_slice(&halves(p.wrapping_mul(q)));
    out.extend_from_slice(&halves(p.wrapping_sub(q)));
    out
}
fn c_saturating_checked(a: &[u64]) -> Vec<u64> {
    let (x, y) = (a[0], a[1]);
    let mut out = vec![x.saturating_add(y), x.saturating_sub(y), (x as u32).saturating_add(y as u32) as u64];
    out.extend_from_slice(&opt(size((x as usize).checked_sub(y as usize))));
    out.push((x as u32).checked_sub(y as u32).map_or(1 << 40, |z| z as u64));
    out
}
fn c_min_max(a: &[u64]) -> Vec<u64> {
    let (x, y) = (a[0], a[1]);
    vec![
        (x as i32).max(y as i32) as u64,
        (x as u32).min(y as u32) as u64,
        (x as usize).min(y as usize) as u64,
        order(x.cmp(&y)),
    ]
}
fn c_bits(a: &[u64]) -> Vec<u64> {
    vec![
        a[0].rotate_left(a[1] as u32),
        a[0].rotate_left(a[1] as u32 % 64),
        a[0].leading_zeros() as u64,
        u64::from((a[2] as usize).is_multiple_of(a[3] as usize)),
        u64::from((a[2] as usize).is_multiple_of(8)),
    ]
}
fn c_byte_orders(a: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    widen(&mut out, &a[0].to_le_bytes());
    widen(&mut out, &a[0].to_be_bytes());
    widen(&mut out, &(a[1] as u32).to_le_bytes());
    widen(&mut out, &(a[1] as u16).to_le_bytes());
    out.push(u64::from_le_bytes(a[2].to_be_bytes()));
    let mut w = [0u8; 16];
    w[..8].copy_from_slice(&a[2].to_le_bytes());
    w[8..].copy_from_slice(&a[3].to_be_bytes());
    out.extend_from_slice(&halves(u128::from_le_bytes(w)));
    out
}
fn c_casts(a: &[u64]) -> Vec<u64> {
    let x = a[0];
    let (s, t) = (x as i32, x as i64);
    vec![
        x as u8 as u64,
        x as u16 as u64,
        s as u64,
        s as u32 as u64,
        s as i64 as u64,
        t as i32 as u64,
        s as i128 as u128 as u64,
        (s as u128 >> 64) as u64,
        (t as i128 >> 70) as u64,
        x as i64 as i32 as u32 as u64,
        u128::from(x as u32) as u64,
        usize::from(x as u16) as u64,
        u16::from(x as u8) as u64,
    ]
}
fn c_add(a: &[u64]) -> Vec<u64> {
    vec![(a[0] as i32 + a[1] as i32) as u64, (a[2] as u32 + a[3] as u32) as u64]
}
fn c_sub(a: &[u64]) -> Vec<u64> {
    vec![(a[0] as i32 - a[1] as i32) as u64, a[2] - a[3]]
}
fn c_mul(a: &[u64]) -> Vec<u64> {
    vec![(a[0] as i32 * a[1] as i32) as u64, (a[2] as i32 as i64 * a[3] as i64) as u64]
}
/// The remainder is taken on pairs whose quotient fits.
fn c_div_rem_signed(a: &[u64]) -> Vec<u64> {
    let (x, y) = (a[0] as i64, a[1] as i64);
    let z = if x == i64::MIN && y == -1 { 1 } else { y };
    if a[2] & 1 == 1 { vec![(x / y) as u64] } else { vec![(x % z) as u64] }
}
fn c_div_rem_i32(a: &[u64]) -> Vec<u64> {
    let (x, y) = (a[0] as i32, a[1] as i32);
    let z = if x == i32::MIN && y == -1 { 1 } else { y };
    if a[2] & 1 == 1 { vec![(x / y) as u64] } else { vec![(x % z) as u64] }
}
fn c_div_rem_unsigned(a: &[u64]) -> Vec<u64> {
    vec![a[0] / a[1], a[2] % a[3]]
}
fn c_negate(a: &[u64]) -> Vec<u64> {
    vec![-(a[0] as i32) as u64, !(a[1] as u32) as u64, !a[1], (!wide(a[2], a[3]) >> 60) as u64]
}
fn c_shift_left(a: &[u64]) -> Vec<u64> {
    let n = (a[1] % 70) as u32;
    match a[2] % 4 {
        0 => vec![((a[0] as i32) << n) as u64],
        1 => vec![((a[0] as u32) << n) as u64],
        2 => vec![a[0] << n],
        _ => vec![((a[0] as i64) << (n as usize)) as u64],
    }
}
fn c_shift_right(a: &[u64]) -> Vec<u64> {
    let n = (a[1] % 140) as u32;
    match a[2] % 5 {
        0 => vec![((a[0] as i32) >> n) as u64],
        1 => vec![((a[0] as u32) >> n) as u64],
        2 => vec![a[0] >> n],
        3 => vec![((a[0] as i64) >> n) as u64],
        _ => halves(wide(a[0], a[3]) >> n),
    }
}
fn c_bitwise(a: &[u64]) -> Vec<u64> {
    let (x, y) = (a[0] as i32, a[1] as i32);
    vec![(x & y) as u64, (x | y) as u64, (x ^ y) as u64, ((x >> 31) & y) as u64, a[2] & a[3], a[2] | a[3]]
}
fn c_zeroize_values(a: &[u64]) -> Vec<u64> {
    let (mut p, mut q, mut r, mut s) = (a[0], a[1] as u32, a[2] as i32, wide(a[2], a[3]));
    p.zeroize();
    q.zeroize();
    r.zeroize();
    s.zeroize();
    vec![p, q as u64, r as u64, s as u64]
}
fn c_zeroize_containers(a: &[u64]) -> Vec<u64> {
    let mut x = [a[0], a[1]];
    x.zeroize();
    let mut y = [[a[0] as u8; 2]; 2];
    y.zeroize();
    let mut v = bytes(a);
    let mut w = v.clone();
    let mut z = [a[2] as u8; 4];
    z[..].zeroize();
    v.zeroize();
    let s = &mut w[..];
    s.zeroize();
    let mut out = vec![x[0], x[1], y[1][0] as u64, z[3] as u64, v.len() as u64];
    widen(&mut out, &w);
    out
}
fn c_zeroizing(a: &[u64]) -> Vec<u64> {
    let mut x = Zeroizing::new([a[0], a[1]]);
    x[1] = a[2];
    let mut y = Box::new(Zeroizing::new([0u64; 4]));
    y[..].copy_from_slice(&a[..4]);
    let z = **y;
    vec![x[0], x[1], z[0], z[3]]
}
fn c_zeroize_option(a: &[u64]) -> Vec<u64> {
    let mut x = if a[1] & 1 == 0 { Some(a[0]) } else { None };
    let before = x.is_some();
    x.zeroize();
    vec![u64::from(before), u64::from(x.is_some())]
}
fn c_own_default(a: &[u64]) -> Vec<u64> {
    let mut x = [Own(a[0]), Own(a[1])];
    x.zeroize();
    vec![x[0].0, x[1].0]
}
fn c_choice_and(a: &[u64]) -> Vec<u64> {
    let (x, y) = (Choice::from(a[0] as u8 & 1), Choice::from(a[1] as u8 & 1));
    let same = (a[2] as u8).ct_eq(&(a[3] as u8));
    vec![u64::from(bool::from(x & y)), u64::from(bool::from(x & same)), u64::from(bool::from(same & same))]
}
fn c_bool_choice(a: &[u64]) -> Vec<u64> {
    vec![
        u64::from(bool::from(Choice::from(a[0] as u8))),
        u64::from(bool::from((a[1] as u8).ct_eq(&(a[2] as u8)))),
    ]
}
fn c_option_map(a: &[u64]) -> Vec<u64> {
    let y = a[2];
    opt((a[0] & 1 == 1).then_some(a[1]).map(|x| x ^ y))
}
fn c_more_calls(a: &[u64]) -> Vec<u64> {
    let b = a[0] & 1 == 1;
    let c = (a[1] as u8).clone();
    let x = a[2] as i32;
    vec![
        usize::from(b) as u64,
        i32::from(b) as u64,
        c as u64,
        u32::from(a[1] as u8) as u64,
        x.wrapping_neg() as u64,
        (a[1] as u16).trailing_zeros() as u64,
        (a[1] as u16).wrapping_add(a[2] as u16) as u64,
    ]
}
fn c_sum_i32(a: &[u64]) -> Vec<u64> {
    let xs: Vec<i32> = a[4..].iter().map(|&x| x as i32).collect();
    let s: i32 = xs.iter().sum();
    vec![s as u64]
}
fn c_sum_u16(a: &[u64]) -> Vec<u64> {
    let s: u16 = [a[0] as u16, a[1] as u16, a[2] as u16].into_iter().sum();
    vec![s as u64]
}
fn c_sum_usize(a: &[u64]) -> Vec<u64> {
    let s: usize = [a[0] as usize, a[1] as usize].into_iter().sum();
    vec![s as u64]
}
fn c_rem_euclid_i32(a: &[u64]) -> Vec<u64> {
    vec![(a[0] as i32).rem_euclid(a[1] as i32) as u64]
}
fn c_bool_casts(a: &[u64]) -> Vec<u64> {
    let (b, c) = (a[0] & 1 == 1, a[1] < a[2]);
    vec![
        b as i32 as u64,
        b as u16 as u64,
        b as usize as u64,
        c as i32 as u64,
        c as u16 as u64,
        c as usize as u64,
    ]
}
fn c_pair_ne(a: &[u64]) -> Vec<u64> {
    vec![u64::from((a[0] as u32, a[1]) != (a[2] as u32, a[3]))]
}
fn c_equalities(a: &[u64]) -> Vec<u64> {
    let k = (a.len() - 4) / 2;
    let (x, y) = (a[4..4 + k].to_vec(), &a[4 + k..]);
    let (p, q) = ([a[0], a[1]], [a[2], a[3]]);
    vec![
        u64::from(x == y),
        u64::from(x == y.to_vec()),
        u64::from(&x[..] != y),
        u64::from(p == q),
        u64::from(p != q),
        u64::from(&p != &q),
        u64::from(x.is_empty()),
    ]
}
fn c_vec_order(a: &[u64]) -> Vec<u64> {
    let b = bytes(a);
    let k = a[0] as usize % (b.len() + 1);
    let (x, y) = (b[..k].to_vec(), b[k..].to_vec());
    vec![order(x.cmp(&y)), x.partial_cmp(&y).map_or(9, |o| order(o))]
}
fn c_vec_calls(a: &[u64]) -> Vec<u64> {
    // The capacity stays small, since the model never fails to allocate.
    let mut v: Vec<u64> = Vec::with_capacity(a[0] as usize % 9);
    v.push(a[1]);
    v.extend_from_slice(&vec![a[2]; a[3] as usize % 4]);
    let w = v.clone();
    v.push(w[a[0] as usize % 4]);
    v.push(w.len() as u64);
    for x in w {
        v.push(x);
    }
    v
}
fn c_arc(a: &[u64]) -> Vec<u64> {
    let x = Arc::new(a[4..].to_vec());
    let y = x.clone();
    vec![y.len() as u64, x[a[0] as usize % 4]]
}
fn c_map_numbers(a: &[u64]) -> Vec<u64> {
    map_numbers(&a[4..])
}
fn c_map_bytes(a: &[u64]) -> Vec<u64> {
    map_bytes(&a[4..])
}
fn c_ct_eq(a: &[u64]) -> Vec<u64> {
    let b = bytes(a);
    let k = a[0] as usize % (b.len() + 1);
    let h = b.len() / 2;
    let mut out = Vec::new();
    for c in [
        b[..k].ct_eq(&b[k..]),
        b[..h].ct_eq(&b[b.len() - h..]),
        (a[1] as u8).ct_eq(&(a[2] as u8)),
        Choice::from(a[3] as u8 & 1),
    ] {
        let mut x = a[1] as u16;
        x.conditional_assign(&(a[2] as u16 ^ 1), c);
        out.push(x as u64);
    }
    out
}
fn c_clones(a: &[u64]) -> Vec<u64> {
    let (x, y) = ([a[0], a[1]].clone(), (a[2] as usize).clone());
    let t = Both { p: a[3], q: &a[4..], r: y }.clone();
    let mut out = vec![x[0], x[1], t.p, t.r as u64];
    out.extend_from_slice(t.q);
    out
}
fn c_conversions(a: &[u64]) -> Vec<u64> {
    let x: u16 = (a[0] as u8).into();
    let (h, t) = a.split_at(a[3] as usize % (a.len() + 2));
    vec![
        x as u64,
        u64::from(a[1] as u8),
        usize::from(a[2] as u8) as u64,
        u64::from((a[1] as u16).clone()),
        u64::from(a[2] as u32),
        (a[0] & 1 == 1).then_some(a[1]).unwrap_or(a[2]),
        h.len() as u64,
        t.len() as u64,
    ]
}
fn c_nested_index_mut(a: &[u64]) -> Vec<u64> {
    let mut x = [[1u64; 3]; 2];
    x[a[0] as usize % 3][a[1] as usize % 4] = a[2];
    let mut v = a.to_vec();
    fill(&mut v, a[3] as usize % 5, &x[1]);
    v.extend_from_slice(&x[0]);
    v
}
fn c_asserts(a: &[u64]) -> Vec<u64> {
    assert!(a[0] < a[1], "rising");
    vec![a[0]]
}
fn c_assert_eq(a: &[u64]) -> Vec<u64> {
    assert_eq!(a[0] as u32 & 3, a[1] as u32 & 3, "equal");
    vec![a[0]]
}

fn c_step_by(a: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    for i in ((a[0] % 40) as usize..(a[1] % 40) as usize).step_by((a[2] % 10) as usize) {
        out.push(i as u64);
    }
    out
}

fn c_counts(a: &[u64]) -> Vec<u64> {
    let w = wide(a[1], a[2]);
    vec![
        a[0].count_ones() as u64,
        a[0].trailing_zeros() as u64,
        w.count_ones() as u64,
        w.trailing_zeros() as u64,
        a[3].wrapping_neg(),
        (a[3] as usize).wrapping_neg() as u64,
    ]
}
fn c_ilog2(a: &[u64]) -> Vec<u64> {
    vec![(a[0] as usize).ilog2() as u64]
}
fn c_next_power_of_two(a: &[u64]) -> Vec<u64> {
    vec![(a[0] as usize).next_power_of_two() as u64]
}
fn c_div_ceil_small(a: &[u64]) -> Vec<u64> {
    vec![(a[0] as usize).div_ceil(a[1] as usize) as u64, (a[2] as u32).div_ceil(a[3] as u32) as u64]
}
fn c_signed(a: &[u64]) -> Vec<u64> {
    vec![(a[0] as i64).rem_euclid(a[1] as i64) as u64, i64::from(a[2] as u32) as u64]
}
fn c_pow(a: &[u64]) -> Vec<u64> {
    vec![(a[0] as i64).pow(a[1] as u32 % 70) as u64]
}
fn c_pairs(a: &[u64]) -> Vec<u64> {
    let (x, y) = ((a[0], a[1]), (a[2], a[3]));
    vec![u64::from(x == y), u64::from(x < y), order(x.cmp(&y)), x.partial_cmp(&y).map_or(9, |o| order(o))]
}
fn c_array_order(a: &[u64]) -> Vec<u64> {
    let x = [a[0], a[1]];
    let y = if a[2] & 1 == 1 { [a[0], a[3]] } else { [a[1], a[0]] };
    vec![
        u64::from(x < y),
        u64::from(x <= y),
        u64::from(x > y),
        u64::from(x >= y),
        order(x.cmp(&y)),
        u64::from(x == &a[4..]),
    ]
}
fn c_defaults(a: &[u64]) -> Vec<u64> {
    let mut v = a[4..].to_vec();
    let w = core::mem::take(&mut v);
    let mut o = Some(a[0]);
    let p = core::mem::take(&mut o);
    let q: (u64, u32) = Default::default();
    let r: Arc<u64> = Default::default();
    let m: BTreeMap<u64, u64> = Default::default();
    let out = vec![
        v.len() as u64,
        w.len() as u64,
        u64::from(o.is_none()),
        u64::from(p == Some(a[1])),
        q.0,
        q.1 as u64,
        *r,
        u64::from(m.is_empty()),
    ];
    drop(w);
    out
}
fn c_vec_ends(a: &[u64]) -> Vec<u64> {
    let mut v = a[4..].to_vec();
    v.reserve(a[0] as usize % 9);
    v.truncate(a[1] as usize % 9);
    let last = v.pop();
    v.extend_from_slice(&opt(last.clone()));
    v.extend_from_slice(&opt(last));
    v
}
fn c_result_calls(a: &[u64]) -> Vec<u64> {
    let y = a[3];
    vec![u64::from(result(a).is_err()), result(a).map(|x| x + y).unwrap_or(5)]
}
fn c_and_then(a: &[u64]) -> Vec<u64> {
    let y = a[2];
    opt((a[0] & 1 == 1).then_some(a[1]).and_then(|x| x.checked_sub(y)))
}
fn c_filter_map(a: &[u64]) -> Vec<u64> {
    let y = a[0];
    a[4..].iter().filter_map(|x| x.checked_sub(y)).collect()
}
fn c_literal(_: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    widen(&mut out, "label/ab".as_bytes());
    out
}

fn c_unsigned_abs(a: &[u64]) -> Vec<u64> {
    vec![
        (a[0] as i32).unsigned_abs() as u64,
        (a[1] as i64).unsigned_abs(),
        (a[0] as i16).unsigned_abs() as u64,
    ]
}

fn c_clamp(a: &[u64]) -> Vec<u64> {
    vec![Id(a[0]).clamp(Id(a[2]), Id(a[1])).0, Id(a[0]).max(Id(a[1])).0]
}
fn c_clamp_numbers(a: &[u64]) -> Vec<u64> {
    vec![(a[0] as i32).clamp(a[2] as i32, a[1] as i32) as u64]
}
fn c_div_euclid(a: &[u64]) -> Vec<u64> {
    vec![(a[0] as i64).div_euclid(a[1] as i64) as u64]
}
fn c_abs_i64(a: &[u64]) -> Vec<u64> {
    vec![(a[0] as i64).abs() as u64]
}
fn c_bool_ne(a: &[u64]) -> Vec<u64> {
    let (b, c) = (a[0] & 1 == 1, a[1] & 1 == 1);
    vec![u64::from(b.ne(&c)), u64::from((b, a[2]) != (c, a[3]))]
}
fn c_as_mut(a: &[u64]) -> Vec<u64> {
    let mut o = (a[0] & 1 == 1).then_some(a[1]);
    if let Some(x) = o.as_mut() {
        *x ^= a[2];
    }
    opt(o)
}
fn c_zeroizing_more(a: &[u64]) -> Vec<u64> {
    let x: Zeroizing<Own> = Zeroizing::default();
    let y = Zeroizing::new(a[4..].to_vec());
    let z = y.clone();
    let mut out = vec![x.0];
    out.extend_from_slice(&z);
    out
}
fn c_marks(a: &[u64]) -> Vec<u64> {
    ct::open_slice(&a[4..]);
    zeroize::zeroize_stack::<64>();
    vec![ct::open(a[0]), ct::secret(a[1])]
}
fn c_resize(a: &[u64]) -> Vec<u64> {
    let mut v = a[4..].to_vec();
    v.resize(a[0] as usize % 7, a[1]);
    v.push(u64::from(v != a[..2].to_vec()));
    v
}
fn c_swap_reverse(a: &[u64]) -> Vec<u64> {
    let mut v = a.to_vec();
    let s = &mut v[..];
    s.swap(a[0] as usize % 6, a[1] as usize % 6);
    s.reverse();
    v
}
fn c_replace(a: &[u64]) -> Vec<u64> {
    let mut v = a[4..].to_vec();
    let mut old = core::mem::replace(&mut v, vec![a[0]]);
    old.extend_from_slice(&v);
    old
}
fn c_isqrt(a: &[u64]) -> Vec<u64> {
    vec![wide(a[0], a[1]).isqrt() as u64, (a[2] as u128).isqrt() as u64]
}
fn c_signed_neg(a: &[u64]) -> Vec<u64> {
    let w = (wide(a[1], a[2]) as i128).wrapping_neg() as u128;
    vec![(a[0] as i64).wrapping_neg() as u64, w as u64, (w >> 64) as u64]
}
fn c_count_ones(a: &[u64]) -> Vec<u64> {
    vec![(a[0] as u32).count_ones() as u64]
}
fn c_swap_remove(a: &[u64]) -> Vec<u64> {
    let mut v = a.to_vec();
    let x = v.swap_remove((a[0] & 7) as usize);
    v.push(x);
    v
}
fn c_slice_vec_ne(a: &[u64]) -> Vec<u64> {
    let (s, v) = (&a[..2], vec![a[0], a[2]]);
    vec![u64::from(s != v), u64::from(a != v)]
}
fn c_try_reserve(a: &[u64]) -> Vec<u64> {
    let mut v = a.to_vec();
    let room = v.try_reserve_exact((a[0] & 255) as usize).is_ok();
    v.push(u64::from(room));
    v
}
fn c_result_and(a: &[u64]) -> Vec<u64> {
    let x: Result<u64, u64> = if a[0] & 1 == 1 { Ok(a[1]) } else { Err(a[1]) };
    let y: Result<u64, u64> = if a[2] & 1 == 1 { Ok(a[3]) } else { Err(a[3]) };
    match x.and(y) {
        Ok(v) => vec![1, v],
        Err(e) => vec![0, e],
    }
}
fn c_vec_eq_more(a: &[u64]) -> Vec<u64> {
    let x = [a[0] & 3, a[1] & 3];
    let v = if a[2] & 1 == 1 { x.to_vec() } else { a[4..].to_vec() };
    let (r, s) = (&x, &x[..]);
    vec![u64::from(v == r), u64::from(v != *s)]
}
fn c_isqrt_words(a: &[u64]) -> Vec<u64> {
    vec![a[0].isqrt(), (a[1] as usize).isqrt() as u64]
}
fn c_wrapping_128(a: &[u64]) -> Vec<u64> {
    let (p, q) = (wide(a[0], a[1]), wide(a[2], a[3]));
    let (x, y) = (p as i128, q as i128);
    let mut out = halves(p.wrapping_add(q));
    out.extend_from_slice(&halves(x.wrapping_add(y) as u128));
    out.extend_from_slice(&halves(x.wrapping_sub(y) as u128));
    out.extend_from_slice(&halves(x.wrapping_mul(y) as u128));
    out.push(p.leading_zeros() as u64);
    widen(&mut out, &q.to_le_bytes());
    out
}
fn c_checked_128(a: &[u64]) -> Vec<u64> {
    let (p, q) = (wide(a[0], a[1]), wide(a[1], a[3] >> 32));
    let (x, y) = (p as i128, q as i128);
    match a[2] % 8 {
        0 => halves(p + q),
        1 => halves(p - q),
        2 => halves(p * a[3] as u128),
        3 => halves((x + y) as u128),
        4 => halves((x - y) as u128),
        5 => halves((x * a[3] as i64 as i128) as u128),
        6 => halves((x / a[3] as i64 as i128) as u128),
        _ => halves(p % a[3] as u128),
    }
}
fn c_wrapping_small(a: &[u64]) -> Vec<u64> {
    let (x, y) = (a[0], a[1]);
    vec![
        (x as u8).wrapping_add(y as u8) as u64,
        (x as u8).wrapping_sub(y as u8) as u64,
        (x as u8).saturating_add(y as u8) as u64,
        (x as u8).saturating_sub(y as u8) as u64,
        (x as u16).wrapping_sub(y as u16) as u64,
        (x as u16).wrapping_mul(y as u16) as u64,
        (x as u16).saturating_sub(y as u16) as u64,
        (x as i16).wrapping_add(y as i16) as u64,
        (x as i16).wrapping_sub(y as i16) as u64,
        (x as i16).wrapping_mul(y as i16) as u64,
        (x as u32).wrapping_mul(y as u32) as u64,
        (x as u32).leading_zeros() as u64,
        (x as i64).wrapping_add(y as i64) as u64,
        (x as i64).wrapping_mul(y as i64) as u64,
        (x as usize).wrapping_sub(y as usize) as u64,
        (x as usize).saturating_sub(y as usize) as u64,
        x.checked_add(y).unwrap_or(7),
        x.checked_mul(y).unwrap_or(7),
    ]
}
fn c_more_ranges(a: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    let (x, y) = (a[0] as i32, a[1] as u32);
    for j in x..x.saturating_add(a[2] as i32 % 4) {
        out.push(j as u64);
    }
    for j in y..y.saturating_add(a[2] as u32 % 4) {
        out.push(j as u64);
    }
    for j in a[1]..a[1].saturating_add(a[3] % 4) {
        out.push(j);
    }
    out
}
fn c_more_conversions(a: &[u64]) -> Vec<u64> {
    let b = a[0] & 1 == 1;
    let zero: [u32; 2] = Default::default();
    vec![
        u8::from(b) as u64,
        u16::from(b) as u64,
        u32::from(a[1] as u16) as u64,
        (u128::from(a[1]) << 1 >> 1) as u64,
        u128::from(a[1] as u8) as u64,
        zero[1] as u64,
        u64::from(bool::default()),
        u64::from(result(a).is_ok()),
    ]
}
fn c_get_mut(a: &[u64]) -> Vec<u64> {
    let mut v = a[4..].to_vec();
    let s = &mut v[..];
    if let Some(x) = s.get_mut(a[0] as usize % 4) {
        *x = a[1];
    }
    v
}
fn c_signed_ranges(a: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    for j in (i32::MAX - (a[0] % 3) as i32)..=i32::MAX {
        out.push(j as u64);
    }
    for j in -(a[1] as i32 & 3)..2 {
        out.push(j as u64);
    }
    out
}
fn c_checked_div(a: &[u64]) -> Vec<u64> {
    opt(match (a[0] as i64).checked_div(a[1] as i64) {
        Some(x) => Some(x as u64),
        None => None,
    })
}

fn c_mixed_eq(a: &[u64]) -> Vec<u64> {
    let x = [a[0] & 3, a[1] & 3];
    let v = if a[2] & 1 == 1 { x.to_vec() } else { a[4..].to_vec() };
    let (s, w) = (&v[..], x.to_vec());
    vec![
        u64::from(x == *s),
        u64::from(x != *s),
        u64::from(*s == x),
        u64::from(*s != x),
        u64::from(s == x),
        u64::from(*s == w),
        u64::from(v == x),
        u64::from(w == *s),
        u64::from(w != s),
        x.partial_cmp(&[a[2] & 3, a[3] & 3]).map_or(9, |o| order(o)),
    ]
}
fn c_option_eq(a: &[u64]) -> Vec<u64> {
    let (x, y) = ((a[0] & 1 == 1).then_some(a[2] & 1), (a[1] & 1 == 1).then_some(a[3] & 1));
    vec![u64::from(x == y)]
}
fn c_derived_order(a: &[u64]) -> Vec<u64> {
    let (x, y) = (Id(a[0]), Id(a[1]));
    vec![u64::from(x < y), u64::from(x <= y), u64::from(x > y), u64::from(x >= y)]
}
fn c_small_calls(a: &[u64]) -> Vec<u64> {
    let r = (a[1]..a[2]).clone();
    let text = if a[0] & 1 == 1 { "" } else { "ab" };
    let mut out = vec![r.start, r.end, u64::from(text.is_empty())];
    out.push((a[0] & 1 == 1).then_some(Own(a[1])).unwrap_or_default().0);
    out.extend_from_slice(&opt(result(a).err()));
    out.extend_from_slice(core::slice::from_ref(&a[3]));
    out
}
fn c_append(a: &[u64]) -> Vec<u64> {
    let (mut v, mut w) = (a[..2].to_vec(), a[4..].to_vec());
    v.append(&mut w);
    v.push(w.len() as u64);
    v
}

/// A type whose != is not the opposite of its ==, and whose clone differs from it.
struct Odd(u64);
impl PartialEq for Odd {
    fn eq(&self, other: &Odd) -> bool {
        self.0 & 1 == other.0 & 1
    }
    fn ne(&self, other: &Odd) -> bool {
        self.0 & 2 != other.0 & 2
    }
}
impl Clone for Odd {
    fn clone(&self) -> Odd {
        Odd(self.0 ^ 5)
    }
}
/// Sets of two bits, under inclusion, which leaves some pairs of values unordered.
#[derive(Clone, Copy, PartialEq)]
struct Bits(u64);
impl PartialOrd for Bits {
    fn partial_cmp(&self, other: &Bits) -> Option<Ordering> {
        let both = self.0 & other.0;
        if self.0 == other.0 {
            Some(Ordering::Equal)
        } else if both == self.0 {
            Some(Ordering::Less)
        } else if both == other.0 {
            Some(Ordering::Greater)
        } else {
            None
        }
    }
}
fn odds(a: &[u64]) -> Vec<Odd> {
    let mut out = Vec::new();
    for &x in a {
        out.push(Odd(x));
    }
    out
}
fn small_map(a: &[u64], shift: u64) -> BTreeMap<u64, u64> {
    let mut m = BTreeMap::new();
    for &x in a {
        m.insert(x >> shift & 3, x >> 8 & 1);
    }
    m
}
fn odd_map(a: &[u64], shift: u64) -> BTreeMap<u64, Odd> {
    let mut m = BTreeMap::new();
    for &x in a {
        m.insert(x & 15, Odd(x >> shift & 7));
    }
    m
}
fn c_box_ne(a: &[u64]) -> Vec<u64> {
    let (x, y) = (Box::new([a[0] as u8, a[2] as u8]), Box::new([a[1] as u8, a[3] as u8]));
    vec![u64::from(x != y), u64::from(Box::new(Odd(a[0])) != Box::new(Odd(a[1])))]
}
fn c_map_len(a: &[u64]) -> Vec<u64> {
    vec![odd_map(&a[4..], 8).len() as u64]
}
fn c_map_clone(a: &[u64]) -> Vec<u64> {
    let m = odd_map(&a[4..], 8).clone();
    let mut out = Vec::new();
    for (k, v) in m.iter() {
        out.push(*k);
        out.push(v.0);
    }
    out
}
fn c_map_eq(a: &[u64]) -> Vec<u64> {
    let b = &a[4..];
    let k = b.len() / 8;
    let h = b.len() / 2;
    vec![
        u64::from(small_map(&b[..k], 0) == small_map(&b[k..2 * k], 0)),
        u64::from(small_map(&b[..h], 0) == small_map(&b[h..], 0)),
        u64::from(small_map(&b[..k], 0) == small_map(&b[..k], 2)),
        u64::from(small_map(&b[..k], 0) == small_map(&b[..h], 0)),
        u64::from(odd_map(&b[..k], 8) == odd_map(&b[..k], 9)),
    ]
}
fn c_map_debug(a: &[u64]) -> Vec<u64> {
    let r = if a.len() & 1 == 1 { Ok(a[0]) } else { Err(small_map(&a[4..], 0)) };
    vec![r.unwrap()]
}
fn c_boxed_slice(a: &[u64]) -> Vec<u64> {
    let b = bytes(a);
    let x: Box<[u8]> = b[..].into();
    let v = odds(&a[4..]);
    let y: Box<[Odd]> = Box::from(&v[..]);
    let z = y.clone();
    let mut out = Vec::new();
    widen(&mut out, &x);
    widen(&mut out, &x.clone());
    for i in 0..y.len() {
        out.push(y[i].0);
    }
    for i in 0..z.len() {
        out.push(z[i].0);
    }
    out
}
fn c_arc_eq(a: &[u64]) -> Vec<u64> {
    let (x, y) = (Arc::new(a[0]), Arc::new(a[1]));
    let (p, q) = (Arc::new(Odd(a[0])), Arc::new(Odd(a[1])));
    let z = x.clone();
    vec![
        u64::from(x == y),
        u64::from(x != y),
        u64::from(x == z),
        u64::from(x != z),
        u64::from(p == q),
        u64::from(p != q),
    ]
}
fn c_triples(a: &[u64]) -> Vec<u64> {
    let x = (a[0] as u8 & 1, a[0] as u32 >> 1 & 1, Odd(a[2]));
    let y = (a[1] as u8 & 1, a[1] as u32 >> 1 & 1, Odd(a[3]));
    vec![u64::from(x == y), u64::from(x != y)]
}
fn c_option_cmp(a: &[u64]) -> Vec<u64> {
    let (x, y) = ((a[0] & 1 == 1).then_some(a[2]), (a[1] & 1 == 1).then_some(a[3]));
    vec![order(x.cmp(&y))]
}
fn c_pair_ge(a: &[u64]) -> Vec<u64> {
    let (x, y) = ((Bits(a[0] & 3), Bits(a[2] & 3)), (Bits(a[1] & 3), Bits(a[3] & 3)));
    vec![u64::from((a[0], a[2]) >= (a[1], a[3])), u64::from(x >= y)]
}
fn c_trailing_words(a: &[u64]) -> Vec<u64> {
    vec![(a[0] as usize).trailing_zeros() as u64, (a[1] as u32).trailing_zeros() as u64]
}
fn c_saturating_pow(a: &[u64]) -> Vec<u64> {
    vec![(a[0] as usize).saturating_pow(a[1] as u32 % 130) as u64]
}
fn c_power_of_two(a: &[u64]) -> Vec<u64> {
    vec![u64::from((a[0] as u32).is_power_of_two()), (a[1] as u32).ilog2() as u64]
}
fn c_str_len(a: &[u64]) -> Vec<u64> {
    let text = match a[0] & 3 {
        0 => "",
        1 => "a",
        2 => "label/ab",
        _ => "a b c",
    };
    vec![text.len() as u64]
}
fn c_sort_unstable(a: &[u64]) -> Vec<u64> {
    let mut v = a[4..].to_vec();
    v.sort_unstable();
    // A long list, which Rust sorts in another way than a short one.
    let mut w = Vec::new();
    for i in 0..40 {
        w.push(a[i % a.len()].wrapping_mul(i as u64 + 1) >> (a[2] & 63));
    }
    w.sort_unstable();
    v.extend_from_slice(&w);
    v
}
/// A type whose == is neither symmetric nor transitive.
#[derive(Clone, Copy)]
struct Next(u64);
impl PartialEq for Next {
    fn eq(&self, other: &Next) -> bool {
        self.0 & 3 == (other.0 & 3) + 1
    }
}
fn c_dedup(a: &[u64]) -> Vec<u64> {
    let mut v = a[4..].to_vec();
    v.dedup();
    let mut w = Vec::new();
    for &x in a {
        w.push(Next(x));
    }
    w.dedup();
    v.push(99);
    for i in 0..w.len() {
        v.push(w[i].0);
    }
    v
}
fn c_vec_remove(a: &[u64]) -> Vec<u64> {
    let mut v = a.to_vec();
    let x = v.remove((a[0] & 7) as usize);
    v.push(x);
    v
}
fn c_vec_clear(a: &[u64]) -> Vec<u64> {
    let mut v = a[4..].to_vec();
    v.clear();
    v.push(a[0]);
    v
}
fn c_as_flattened_mut(a: &[u64]) -> Vec<u64> {
    let mut rows = Vec::new();
    for &x in &a[4..] {
        rows.push([x, a[1], x ^ 1]);
    }
    let flat = rows.as_flattened_mut();
    let mut out = flat.to_vec();
    flip(flat);
    flat[(a[0] & 7) as usize] = a[2];
    for i in 0..rows.len() {
        out.extend_from_slice(&rows[i]);
    }
    let mut none = [[0u64; 0]; 2];
    out.push(none.as_flattened_mut().len() as u64);
    out
}
fn c_slice_default(a: &[u64]) -> Vec<u64> {
    let mut s: &[u64] = Default::default();
    if a[0] & 1 == 1 {
        s = &a[4..];
    }
    s.to_vec()
}
fn c_zeroize_zeroizing(a: &[u64]) -> Vec<u64> {
    let mut x = Zeroizing::new([a[0], a[1]]);
    let mut y = Zeroizing::new(Own(a[2]));
    let mut z = Zeroizing::new(a[4..].to_vec());
    x.zeroize();
    y.zeroize();
    z.zeroize();
    vec![x[0], x[1], y.0, z.len() as u64]
}
fn c_count_ones_size(a: &[u64]) -> Vec<u64> {
    vec![(a[0] as usize).count_ones() as u64]
}
fn c_neg_byte(a: &[u64]) -> Vec<u64> {
    vec![(a[0] as u8).wrapping_neg() as u64]
}
fn c_signed_from(a: &[u64]) -> Vec<u64> {
    let w = i128::from(a[0]) as u128;
    vec![w as u64, (w >> 64) as u64, i32::from(a[1] as u8) as u64]
}
fn c_shared_mul(a: &[u64]) -> Vec<u64> {
    let x = &(a[0] as usize);
    vec![(x * (a[1] as usize)) as u64]
}
fn c_abs_wide(a: &[u64]) -> Vec<u64> {
    halves((wide(a[0], a[1]) as i128).abs() as u128)
}
fn c_unsigned_abs_wide(a: &[u64]) -> Vec<u64> {
    halves((wide(a[0], a[1]) as i128).unsigned_abs())
}
fn c_signed_from_short(a: &[u64]) -> Vec<u64> {
    vec![i64::from(a[0] as u8) as u64, i64::from(a[1] as u16) as u64]
}
fn c_reverse_more(a: &[u64]) -> Vec<u64> {
    vec![(a[0] as u16).reverse_bits() as u64, a[1].reverse_bits(), (a[2] as usize).reverse_bits() as u64]
}
fn c_pow_size(a: &[u64]) -> Vec<u64> {
    vec![(a[0] as usize).pow(a[1] as u32 % 70) as u64]
}
fn c_pow_wide(a: &[u64]) -> Vec<u64> {
    let x = if a[2] & 1 == 1 { wide(a[0], a[3]) } else { a[0] as u128 };
    halves(x.pow(a[1] as u32 % 140))
}
fn c_neg_short(a: &[u64]) -> Vec<u64> {
    vec![(a[0] as u16).wrapping_neg() as u64, (a[1] as i32).wrapping_abs() as u64]
}
fn c_isqrt_signed(a: &[u64]) -> Vec<u64> {
    vec![(a[0] as i64).isqrt() as u64]
}
fn c_trailing_signed(a: &[u64]) -> Vec<u64> {
    vec![(a[0] as i64).trailing_zeros() as u64]
}
fn c_signed_bytes(a: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    widen(&mut out, &(a[0] as i64).to_le_bytes());
    widen(&mut out, &(wide(a[1], a[2]) as i128).to_le_bytes());
    out
}
fn c_zeroize_tuples(a: &[u64]) -> Vec<u64> {
    let mut x = (Own(a[0]), a[1]);
    let mut y = (a[0], Own(a[1]), a[2] as u8, a[4..].to_vec());
    x.zeroize();
    y.zeroize();
    vec![x.0.0, x.1, y.0, y.1.0, y.2 as u64, y.3.len() as u64]
}
fn c_default_triple(a: &[u64]) -> Vec<u64> {
    let x: (Own, u64, bool) = Default::default();
    vec![x.0.0, x.1 ^ a[0], u64::from(x.2)]
}
fn c_reserve_exact(a: &[u64]) -> Vec<u64> {
    let mut v = a[4..].to_vec();
    v.reserve_exact((a[0] & 255) as usize);
    v.push(a[1]);
    v
}
fn c_spare_capacity(a: &[u64]) -> Vec<u64> {
    let mut v = Vec::with_capacity(a.len() + (a[0] & 7) as usize);
    v.extend_from_slice(&a[4..]);
    v.spare_capacity_mut().zeroize();
    v.push(a[1]);
    v
}
fn c_array_from_vec(a: &[u64]) -> Vec<u64> {
    match <[u64; 2]>::try_from(a[4..].to_vec()) {
        Ok(x) => vec![x[1], x[0]],
        Err(v) => v,
    }
}
fn c_nonzero_min(a: &[u64]) -> Vec<u64> {
    vec![core::num::NonZeroU64::MIN.get() ^ a[0]]
}
fn c_arc_from_box(a: &[u64]) -> Vec<u64> {
    let x: Arc<[u64; 2]> = Arc::from(Box::new([a[0], a[1]]));
    vec![x[1], x[0]]
}
/// Rust fixes the item at n and the items of each side, and not their order.
fn c_select_nth(a: &[u64]) -> Vec<u64> {
    let mut v = a.to_vec();
    let n = (a[0] % 9) as usize;
    let (low, x, high) = v.select_nth_unstable(n);
    low.sort_unstable();
    high.sort_unstable();
    let seen = [low.len() as u64, *x, high.len() as u64];
    flip(low);
    *x ^= 1;
    flip(high);
    v.extend_from_slice(&seen);
    v
}
/// Both calls on the empty cell pass one function, as the model asks.
fn c_once_lock(a: &[u64]) -> Vec<u64> {
    let cell = std::sync::OnceLock::new();
    let first = *cell.get_or_init(|| a[0] ^ 1);
    let full = std::sync::OnceLock::from(a[1]);
    vec![first, *cell.get_or_init(|| a[0] ^ 1), *full.get_or_init(|| a[2])]
}
fn c_vec_of_branch(a: &[u64]) -> Vec<u64> {
    vec![if a[0] == a[1] { a[2] } else { a[3] }]
}

/// The case of this number, in the order of NAMES.
pub fn run(case: u32, a: &[u64]) -> Vec<u64> {
    match case {
        0 => c_then_some(a),
        1 => c_then(a),
        2 => c_option_try(a),
        3 => c_result_try(a),
        4 => c_is_ok_and(a),
        5 => c_unwrap_or(a),
        6 => c_result_ok(a),
        7 => c_map_err(a),
        8 => c_expect_unwrap(a),
        9 => c_u8_try_from(a),
        10 => c_usize_try_from(a),
        11 => c_u32_try_from(a),
        12 => c_contains(a),
        13 => c_contains_spent(a),
        14 => c_range_inclusive(a),
        15 => c_ranges(a),
        16 => c_slice_all(a),
        17 => c_slice_any(a),
        18 => c_range_any(a),
        19 => c_windows_all(a),
        20 => c_windows(a),
        21 => c_chunks(a),
        22 => c_chunks_large(a),
        23 => c_chunks_map_collect(a),
        24 => c_chunks_exact(a),
        25 => c_zip_enumerate(a),
        26 => c_position(a),
        27 => c_filter_map_collect(a),
        28 => c_array_into_iter(a),
        29 => c_split_first_chunk(a),
        30 => c_as_chunks(a),
        31 => c_as_flattened(a),
        32 => c_first_last(a),
        33 => c_split(a),
        34 => c_split_at_mut(a),
        35 => c_slice_index(a),
        36 => c_array_index_mut(a),
        37 => c_try_into_array(a),
        38 => c_iter_mut(a),
        39 => c_from_fn(a),
        40 => c_from_fn_order(a),
        41 => c_map_or(a),
        42 => c_option_calls(a),
        43 => c_sum_i64(a),
        44 => c_sum_u128(a),
        45 => c_sum_u64(a),
        46 => c_reverse_bits(a),
        47 => c_abs(a),
        48 => c_wrapping_neg(a),
        49 => c_div_ceil(a),
        50 => c_black_box(a),
        51 => c_wrapping_i32(a),
        52 => c_wrapping_unsigned(a),
        53 => c_saturating_checked(a),
        54 => c_min_max(a),
        55 => c_bits(a),
        56 => c_byte_orders(a),
        57 => c_casts(a),
        58 => c_add(a),
        59 => c_sub(a),
        60 => c_mul(a),
        61 => c_div_rem_signed(a),
        62 => c_div_rem_i32(a),
        63 => c_div_rem_unsigned(a),
        64 => c_negate(a),
        65 => c_shift_left(a),
        66 => c_shift_right(a),
        67 => c_bitwise(a),
        68 => c_zeroize_values(a),
        69 => c_zeroize_containers(a),
        70 => c_zeroizing(a),
        71 => c_own_default(a),
        72 => c_choice_and(a),
        73 => c_bool_choice(a),
        74 => c_option_map(a),
        75 => c_more_calls(a),
        76 => c_bool_casts(a),
        77 => c_pair_ne(a),
        78 => c_equalities(a),
        79 => c_vec_order(a),
        80 => c_vec_calls(a),
        81 => c_arc(a),
        82 => c_map_numbers(a),
        83 => c_map_bytes(a),
        84 => c_ct_eq(a),
        85 => c_clones(a),
        86 => c_conversions(a),
        87 => c_nested_index_mut(a),
        88 => c_asserts(a),
        89 => c_step_by(a),
        90 => c_counts(a),
        91 => c_ilog2(a),
        92 => c_next_power_of_two(a),
        93 => c_div_ceil_small(a),
        94 => c_signed(a),
        95 => c_pow(a),
        96 => c_pairs(a),
        97 => c_array_order(a),
        98 => c_defaults(a),
        99 => c_vec_ends(a),
        100 => c_result_calls(a),
        101 => c_and_then(a),
        102 => c_filter_map(a),
        103 => c_literal(a),
        104 => c_unsigned_abs(a),
        105 => c_try_from_slice(a),
        106 => c_sum_i32(a),
        107 => c_sum_u16(a),
        108 => c_sum_usize(a),
        109 => c_rem_euclid_i32(a),
        110 => c_assert_eq(a),
        111 => c_clamp(a),
        112 => c_clamp_numbers(a),
        113 => c_div_euclid(a),
        114 => c_abs_i64(a),
        115 => c_bool_ne(a),
        116 => c_as_mut(a),
        117 => c_zeroizing_more(a),
        118 => c_marks(a),
        119 => c_resize(a),
        120 => c_swap_reverse(a),
        121 => c_replace(a),
        122 => c_wrapping_128(a),
        123 => c_checked_128(a),
        124 => c_wrapping_small(a),
        125 => c_more_ranges(a),
        126 => c_more_conversions(a),
        127 => c_get_mut(a),
        128 => c_signed_ranges(a),
        129 => c_checked_div(a),
        130 => c_mixed_eq(a),
        131 => c_small_calls(a),
        132 => c_append(a),
        133 => c_option_eq(a),
        134 => c_derived_order(a),
        135 => c_box_ne(a),
        136 => c_map_len(a),
        137 => c_map_clone(a),
        138 => c_map_eq(a),
        139 => c_map_debug(a),
        140 => c_boxed_slice(a),
        141 => c_arc_eq(a),
        142 => c_triples(a),
        143 => c_option_cmp(a),
        144 => c_pair_ge(a),
        145 => c_isqrt(a),
        146 => c_zeroize_option(a),
        147 => c_isqrt_words(a),
        148 => c_signed_neg(a),
        149 => c_count_ones(a),
        150 => c_swap_remove(a),
        151 => c_slice_vec_ne(a),
        152 => c_trailing_words(a),
        153 => c_saturating_pow(a),
        154 => c_power_of_two(a),
        155 => c_str_len(a),
        156 => c_sort_unstable(a),
        157 => c_dedup(a),
        158 => c_vec_remove(a),
        159 => c_vec_clear(a),
        160 => c_as_flattened_mut(a),
        161 => c_slice_default(a),
        162 => c_zeroize_zeroizing(a),
        163 => c_try_reserve(a),
        164 => c_result_and(a),
        165 => c_vec_eq_more(a),
        166 => c_count_ones_size(a),
        167 => c_neg_byte(a),
        168 => c_signed_from(a),
        169 => c_shared_mul(a),
        170 => c_abs_wide(a),
        171 => c_unsigned_abs_wide(a),
        172 => c_signed_from_short(a),
        173 => c_reverse_more(a),
        174 => c_pow_size(a),
        175 => c_pow_wide(a),
        176 => c_neg_short(a),
        177 => c_isqrt_signed(a),
        178 => c_trailing_signed(a),
        179 => c_signed_bytes(a),
        180 => c_zeroize_tuples(a),
        181 => c_default_triple(a),
        182 => c_reserve_exact(a),
        183 => c_spare_capacity(a),
        184 => c_array_from_vec(a),
        185 => c_nonzero_min(a),
        186 => c_arc_from_box(a),
        187 => c_select_nth(a),
        188 => c_once_lock(a),
        189 => c_vec_of_branch(a),
        _ => Vec::new(),
    }
}
/// The names of the cases of run.
pub const NAMES: &[&str] = &[
    "then_some",
    "then",
    "option_try",
    "result_try",
    "is_ok_and",
    "unwrap_or",
    "result_ok",
    "map_err",
    "expect_unwrap",
    "u8_try_from",
    "usize_try_from",
    "u32_try_from",
    "contains",
    "contains_spent",
    "range_inclusive",
    "ranges",
    "slice_all",
    "slice_any",
    "range_any",
    "windows_all",
    "windows",
    "chunks",
    "chunks_large",
    "chunks_map_collect",
    "chunks_exact",
    "zip_enumerate",
    "position",
    "filter_map_collect",
    "array_into_iter",
    "split_first_chunk",
    "as_chunks",
    "as_flattened",
    "first_last",
    "split",
    "split_at_mut",
    "slice_index",
    "array_index_mut",
    "try_into_array",
    "iter_mut",
    "from_fn",
    "from_fn_order",
    "map_or",
    "option_calls",
    "sum_i64",
    "sum_u128",
    "sum_u64",
    "reverse_bits",
    "abs",
    "wrapping_neg",
    "div_ceil",
    "black_box",
    "wrapping_i32",
    "wrapping_unsigned",
    "saturating_checked",
    "min_max",
    "bits",
    "byte_orders",
    "casts",
    "add",
    "sub",
    "mul",
    "div_rem_signed",
    "div_rem_i32",
    "div_rem_unsigned",
    "negate",
    "shift_left",
    "shift_right",
    "bitwise",
    "zeroize_values",
    "zeroize_containers",
    "zeroizing",
    "own_default",
    "choice_and",
    "bool_choice",
    "option_map",
    "more_calls",
    "bool_casts",
    "pair_ne",
    "equalities",
    "vec_order",
    "vec_calls",
    "arc",
    "map_numbers",
    "map_bytes",
    "ct_eq",
    "clones",
    "conversions",
    "nested_index_mut",
    "asserts",
    "step_by",
    "counts",
    "ilog2",
    "next_power_of_two",
    "div_ceil_small",
    "signed",
    "pow",
    "pairs",
    "array_order",
    "defaults",
    "vec_ends",
    "result_calls",
    "and_then",
    "filter_map",
    "literal",
    "unsigned_abs",
    "try_from_slice",
    "sum_i32",
    "sum_u16",
    "sum_usize",
    "rem_euclid_i32",
    "assert_eq",
    "clamp",
    "clamp_numbers",
    "div_euclid",
    "abs_i64",
    "bool_ne",
    "as_mut",
    "zeroizing_more",
    "marks",
    "resize",
    "swap_reverse",
    "replace",
    "wrapping_128",
    "checked_128",
    "wrapping_small",
    "more_ranges",
    "more_conversions",
    "get_mut",
    "signed_ranges",
    "checked_div",
    "mixed_eq",
    "small_calls",
    "append",
    "option_eq",
    "derived_order",
    "box_ne",
    "map_len",
    "map_clone",
    "map_eq",
    "map_debug",
    "boxed_slice",
    "arc_eq",
    "triples",
    "option_cmp",
    "pair_ge",
    "isqrt",
    "zeroize_option",
    "isqrt_words",
    "signed_neg",
    "count_ones",
    "swap_remove",
    "slice_vec_ne",
    "trailing_words",
    "saturating_pow",
    "power_of_two",
    "str_len",
    "sort_unstable",
    "dedup",
    "vec_remove",
    "vec_clear",
    "as_flattened_mut",
    "slice_default",
    "zeroize_zeroizing",
    "try_reserve",
    "result_and",
    "vec_eq_more",
    "count_ones_size",
    "neg_byte",
    "signed_from",
    "shared_mul",
    "abs_wide",
    "unsigned_abs_wide",
    "signed_from_short",
    "reverse_more",
    "pow_size",
    "pow_wide",
    "neg_short",
    "isqrt_signed",
    "trailing_signed",
    "signed_bytes",
    "zeroize_tuples",
    "default_triple",
    "reserve_exact",
    "spare_capacity",
    "array_from_vec",
    "nonzero_min",
    "arc_from_box",
    "select_nth",
    "once_lock",
    "vec_of_branch",
];

#[test]
fn each_name_has_its_case() {
    let source = include_str!("lib.rs");
    for (number, name) in NAMES.iter().enumerate() {
        assert!(source.contains(&format!("        {number} => c_{name}(a),\n")), "{name}");
    }
    assert_eq!(source.matches("\nfn c_").count(), NAMES.len());
    assert!(run(NAMES.len() as u32, &[0; 4]).is_empty());
}

//! Each case is a function of words that calls parts of Rust's library, bytes or Commonware's ordered maps.
//! In `map_ends`, `set_calls` and `deque_calls` each word picks a step, and the items are given at the end.
// The cases call the library in the forms under test, which lints would rewrite.
#![allow(clippy::all)]
use bytes::{Bytes, BytesMut};
use commonware_utils::ordered::{Error, Map, Set};
use core::cmp::Ordering;
use core::num::{NonZeroU32, NonZeroU64, NonZeroUsize};
use core::ops::Bound;
use core::time::Duration;
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::Arc;

/// No value.
const NONE: u64 = 99;

fn or_none(o: Option<u64>) -> u64 {
    match o {
        Some(x) => x,
        None => NONE,
    }
}
fn at(o: Option<&u64>) -> u64 {
    match o {
        Some(x) => *x,
        None => NONE,
    }
}
fn place(o: Option<usize>) -> u64 {
    match o {
        Some(x) => x as u64,
        None => NONE,
    }
}
fn pair(out: &mut Vec<u64>, o: Option<(u64, u64)>) {
    match o {
        Some((k, v)) => {
            out.push(k);
            out.push(v);
        }
        None => out.push(NONE),
    }
}
fn pair_at(out: &mut Vec<u64>, o: Option<(&u64, &u64)>) {
    match o {
        Some((k, v)) => {
            out.push(*k);
            out.push(*v);
        }
        None => out.push(NONE),
    }
}
fn order(o: Ordering) -> u64 {
    match o {
        Ordering::Less => 0,
        Ordering::Equal => 1,
        Ordering::Greater => 2,
    }
}
fn flag(b: bool) -> u64 {
    if b { 1 } else { 0 }
}
fn widen(out: &mut Vec<u64>, b: &[u8]) {
    out.push(b.len() as u64);
    for i in 0..b.len() {
        out.push(b[i] as u64);
    }
}
fn narrow(a: &[u64], from: usize) -> Vec<u8> {
    let mut out = Vec::new();
    for i in from..a.len() {
        out.push(a[i] as u8 & 3);
    }
    out
}
fn maybe(x: u64) -> Option<u64> {
    if x & 1 == 1 { Some(x >> 1 & 7) } else { None }
}
fn map_of(a: &[u64]) -> BTreeMap<u64, u64> {
    let mut m = BTreeMap::new();
    for i in 0..a.len() {
        m.insert(a[i] & 15, a[i] >> 4 & 15);
    }
    m
}
fn set_of(a: &[u64]) -> BTreeSet<u64> {
    let mut s = BTreeSet::new();
    for i in 0..a.len() {
        s.insert(a[i] & 15);
    }
    s
}
fn deque_of(a: &[u64]) -> VecDeque<u64> {
    let mut d = VecDeque::new();
    for i in 0..a.len() {
        if a[i] & 16 == 0 {
            d.push_back(a[i] & 15);
        } else {
            d.push_front(a[i] & 15);
        }
    }
    d
}
fn entries(out: &mut Vec<u64>, m: &BTreeMap<u64, u64>) {
    for (k, v) in m.iter() {
        out.push(*k);
        out.push(*v);
    }
}
fn members(out: &mut Vec<u64>, s: &BTreeSet<u64>) {
    for x in s.iter() {
        out.push(*x);
    }
}
fn items(out: &mut Vec<u64>, d: &VecDeque<u64>) {
    for x in d.iter() {
        out.push(*x);
    }
}

fn map_ends_step(m: &mut BTreeMap<u64, u64>, out: &mut Vec<u64>, x: u64) {
    let (k, v) = (x >> 4 & 7, x >> 8 & 15);
    match x & 15 {
        0 | 1 | 2 | 3 | 4 | 5 | 6 => out.push(or_none(m.insert(k, v))),
        7 => pair_at(out, m.first_key_value()),
        8 => pair_at(out, m.last_key_value()),
        9 => pair(out, m.pop_first()),
        10 => pair(out, m.pop_last()),
        11 => *m.entry(k).or_default() += v,
        12 => *m.entry(k).or_insert_with(|| v + 20) += 1,
        13 => pair(out, m.remove_entry(&k)),
        _ => pair_at(out, m.get_key_value(&k)),
    }
}
fn c_map_ends(a: &[u64]) -> Vec<u64> {
    let mut m = BTreeMap::new();
    let mut out = Vec::new();
    for i in 0..a.len() {
        map_ends_step(&mut m, &mut out, a[i]);
    }
    entries(&mut out, &m);
    out
}
fn c_map_keys(a: &[u64]) -> Vec<u64> {
    let m = map_of(a);
    let mut out = Vec::new();
    for k in m.keys() {
        out.push(*k);
    }
    for v in m.values() {
        out.push(*v);
    }
    for (k, v) in &m {
        out.push(*k + *v);
    }
    out
}
fn c_map_into(a: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    for (k, v) in map_of(a) {
        out.push(k);
        out.push(v);
    }
    for k in map_of(a).into_keys() {
        out.push(k);
    }
    for v in map_of(a).into_values() {
        out.push(v);
    }
    out
}
fn c_map_values_mut(a: &[u64]) -> Vec<u64> {
    let mut m = map_of(a);
    let mut sum = 0;
    for v in m.values_mut() {
        sum += *v;
        *v = sum;
    }
    let mut out = Vec::new();
    entries(&mut out, &m);
    out
}
fn c_map_iter_mut(a: &[u64]) -> Vec<u64> {
    let mut m = map_of(a);
    let mut sum = 0;
    for (k, v) in m.iter_mut() {
        sum += *v + *k;
        *v = sum;
    }
    let mut out = Vec::new();
    entries(&mut out, &m);
    out
}
fn map_from(out: &mut Vec<u64>, m: &BTreeMap<u64, u64>, x: u64) {
    for (k, v) in m.range(x..) {
        out.push(*k + 16 * *v);
    }
    out.push(NONE);
}
fn map_below(out: &mut Vec<u64>, m: &BTreeMap<u64, u64>, x: u64) {
    for (k, v) in m.range(..x) {
        out.push(*k + 16 * *v);
    }
    out.push(NONE);
}
fn map_to(out: &mut Vec<u64>, m: &BTreeMap<u64, u64>, x: u64) {
    for (k, v) in m.range(..=x) {
        out.push(*k + 16 * *v);
    }
    out.push(NONE);
}
fn map_between(out: &mut Vec<u64>, m: &BTreeMap<u64, u64>, x: u64, y: u64) {
    for (k, v) in m.range(x..y) {
        out.push(*k + 16 * *v);
    }
    out.push(NONE);
}
fn map_within(out: &mut Vec<u64>, m: &BTreeMap<u64, u64>, x: u64, y: u64) {
    for (k, v) in m.range(x..=y) {
        out.push(*k + 16 * *v);
    }
    out.push(NONE);
}
fn c_map_range(a: &[u64]) -> Vec<u64> {
    let m = map_of(&a[2..]);
    let (x, y) = (a[0] & 15, a[1] & 15);
    let mut out = Vec::new();
    map_from(&mut out, &m, x);
    map_below(&mut out, &m, x);
    map_to(&mut out, &m, x);
    pair_at(&mut out, m.range(x..).next());
    pair_at(&mut out, m.range(..x).next_back());
    if a[0] & 16 == 0 {
        map_between(&mut out, &m, x, y);
    } else {
        map_within(&mut out, &m, x, y);
    }
    out
}
fn c_map_split(a: &[u64]) -> Vec<u64> {
    let mut m = map_of(&a[1..]);
    let mut high = m.split_off(&(a[0] & 15));
    let mut out = Vec::new();
    entries(&mut out, &m);
    out.push(NONE);
    entries(&mut out, &high);
    let mut other = map_of(&a[..a.len() / 2]);
    high.append(&mut other);
    out.push(NONE);
    entries(&mut out, &high);
    out.push(other.len() as u64);
    out
}
fn c_map_back(a: &[u64]) -> Vec<u64> {
    let m = map_of(a);
    let mut out = Vec::new();
    let mut it = m.iter();
    pair_at(&mut out, it.next_back());
    pair_at(&mut out, it.next());
    pair_at(&mut out, it.next_back());
    out.push(at(m.keys().next_back()));
    out.push(at(m.values().next_back()));
    out
}
fn set_step(s: &mut BTreeSet<u64>, out: &mut Vec<u64>, x: u64) {
    let k = x >> 4 & 7;
    match x & 15 {
        0 | 1 | 2 | 3 | 4 | 5 => out.push(flag(s.insert(k))),
        6 => out.push(flag(s.remove(&k))),
        7 => out.push(flag(s.contains(&k))),
        8 => out.push(s.len() as u64),
        9 => out.push(at(s.first())),
        10 => out.push(at(s.last())),
        11 => out.push(or_none(s.pop_first())),
        12 => out.push(or_none(s.pop_last())),
        13 => s.retain(|y| *y != k && *y != k + 2),
        14 => out.push(at(s.get(&k))),
        _ => {
            if k < 2 {
                s.clear();
            }
            out.push(flag(s.is_empty()));
        }
    }
}
fn c_set_calls(a: &[u64]) -> Vec<u64> {
    let mut s = BTreeSet::new();
    let mut out = Vec::new();
    for i in 0..a.len() {
        set_step(&mut s, &mut out, a[i]);
    }
    members(&mut out, &s);
    out
}
fn c_set_whole(a: &[u64]) -> Vec<u64> {
    let h = a.len() / 2;
    let (s, t) = (set_of(&a[..h]), set_of(&a[h..]));
    let empty: BTreeSet<u64> = Default::default();
    let mut out = vec![flag(s == t), flag(s == s.clone()), flag(s != t), empty.len() as u64];
    out.push(flag(set_of(&a[..(a[0] & 1) as usize]) == empty));
    out.push(flag(s.is_subset(&t)));
    out.push(flag(set_of(&a[..h / 2]).is_subset(&s)));
    for x in &s {
        out.push(*x);
    }
    for x in t {
        out.push(x);
    }
    out.push(at(s.iter().next_back()));
    out
}
fn c_set_range(a: &[u64]) -> Vec<u64> {
    let mut s = set_of(&a[2..]);
    let (x, y) = (a[0] & 15, a[1] & 15);
    let mut out = Vec::new();
    for k in s.range(x..) {
        out.push(*k);
    }
    out.push(NONE);
    for k in s.range(..x) {
        out.push(*k);
    }
    out.push(at(s.range(..=x).next_back()));
    let mut high = s.split_off(&y);
    members(&mut out, &s);
    out.push(NONE);
    members(&mut out, &high);
    let mut other = set_of(&a[a.len() / 2..]);
    high.append(&mut other);
    out.push(NONE);
    members(&mut out, &high);
    out.push(other.len() as u64);
    out
}
fn deque_step(d: &mut VecDeque<u64>, out: &mut Vec<u64>, x: u64) {
    let (v, i) = (x >> 5 & 7, (x >> 8 & 7) as usize);
    match x & 31 {
        0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => d.push_back(v),
        9 | 10 | 11 | 12 => d.push_front(v),
        13 => out.push(or_none(d.pop_front())),
        14 => out.push(or_none(d.pop_back())),
        15 => out.push(at(d.front())),
        16 => out.push(at(d.back())),
        17 => out.push(d.len() as u64),
        18 => out.push(at(d.get(i))),
        19 => out.push(or_none(d.remove(i))),
        20 => {
            if let Some(y) = d.front_mut() {
                *y += v;
            }
        }
        21 => {
            if let Some(y) = d.back_mut() {
                *y += v;
            }
        }
        22 => {
            if let Some(y) = d.get_mut(i) {
                *y += v;
            }
        }
        23 => {
            if i < d.len() || v == 0 {
                out.push(d[i]);
            }
        }
        24 => {
            if i < d.len() || v == 0 {
                d[i] = v;
            }
        }
        25 => d.retain(|y| *y != v),
        26 => d.truncate(i + 2),
        27 => out.push(flag(d.contains(&v))),
        28 => {
            if i <= d.len() || v == 0 {
                d.insert(i, v);
            }
        }
        _ => {
            if v < 1 {
                d.clear();
            }
            out.push(flag(d.is_empty()));
        }
    }
}
fn c_deque_calls(a: &[u64]) -> Vec<u64> {
    let mut d = VecDeque::new();
    let mut out = Vec::new();
    for i in 0..a.len() {
        deque_step(&mut d, &mut out, a[i]);
    }
    items(&mut out, &d);
    out
}
fn c_deque_whole(a: &[u64]) -> Vec<u64> {
    let h = a.len() / 2;
    let (d, e) = (deque_of(&a[..h]), deque_of(&a[h..]));
    let empty: VecDeque<u64> = Default::default();
    let sized: VecDeque<u64> = VecDeque::with_capacity(h);
    let mut out = vec![flag(d == e), flag(d == d.clone()), flag(d == empty), flag(sized == empty)];
    for x in &d {
        out.push(*x);
    }
    for x in e {
        out.push(x);
    }
    out
}
fn c_deque_iter_mut(a: &[u64]) -> Vec<u64> {
    let mut d = deque_of(a);
    let mut sum = 0;
    for v in d.iter_mut() {
        sum += *v;
        *v = sum;
    }
    let mut out = Vec::new();
    items(&mut out, &d);
    out
}
fn c_bytes_make(a: &[u64]) -> Vec<u64> {
    let v = narrow(a, 4);
    let x = Bytes::copy_from_slice(&v);
    let y = Bytes::from(v.clone());
    let z: Bytes = v.into();
    let empty: Bytes = Default::default();
    let mut out = vec![x.len() as u64, flag(y.is_empty()), Bytes::new().len() as u64, empty.len() as u64];
    widen(&mut out, &x);
    widen(&mut out, y.as_ref());
    widen(&mut out, &z.clone());
    widen(&mut out, &z.to_vec());
    widen(&mut out, &Vec::from(z));
    out
}
fn c_bytes_slice(a: &[u64]) -> Vec<u64> {
    let x = Bytes::from(narrow(a, 4));
    let (i, j) = ((a[0] & 7) as usize, (a[1] & 7) as usize);
    let mut out = Vec::new();
    match a[2] & 7 {
        0 | 1 => widen(&mut out, &x.slice(i..j)),
        2 => widen(&mut out, &x.slice(i..)),
        3 => widen(&mut out, &x.slice(..j)),
        4 => widen(&mut out, &x.slice(..)),
        5 => widen(&mut out, &x.slice(i..=j)),
        6 => widen(&mut out, &x.slice(..=j)),
        _ => widen(&mut out, &x.slice(a[0] as usize..=a[1] as usize)),
    }
    out
}
fn c_bytes_split(a: &[u64]) -> Vec<u64> {
    let mut x = Bytes::from(narrow(a, 4));
    let i = (a[0] & 7) as usize;
    let mut out = Vec::new();
    match a[2] & 3 {
        0 => widen(&mut out, &x.split_to(i)),
        1 => widen(&mut out, &x.split_off(i)),
        2 => x.truncate(i),
        _ => x.clear(),
    }
    widen(&mut out, &x);
    out
}
fn c_bytes_order(a: &[u64]) -> Vec<u64> {
    let mut v = narrow(a, 4);
    for i in 0..v.len() {
        v[i] *= 85;
    }
    let h = v.len() / 2;
    let (x, y) = (Bytes::copy_from_slice(&v[..h]), Bytes::copy_from_slice(&v[h..]));
    let mut out = vec![flag(x == y), flag(x != y), order(x.cmp(&y)), flag(x < y), flag(x >= y)];
    out.push(flag(x == v[h..]));
    out.push(flag(x != v[h..]));
    out.push(flag(v[h..] == x));
    out.push(flag(x == &v[h..]));
    out.push(flag(x == v));
    out.push(flag(v == x));
    out
}
fn c_bytes_keys(a: &[u64]) -> Vec<u64> {
    let mut m: BTreeMap<Bytes, u64> = BTreeMap::new();
    let mut out = Vec::new();
    for i in 0..a.len() {
        let key = [(a[i] & 1) as u8, (a[i] >> 1 & 1) as u8];
        let part = &key[..(a[i] >> 2 & 3) as usize % 3];
        out.push(at(m.get(part)));
        out.push(or_none(m.insert(Bytes::copy_from_slice(part), a[i] >> 4 & 7)));
    }
    for (k, v) in m.iter() {
        widen(&mut out, k);
        out.push(*v);
    }
    out
}
fn c_bytes_mut(a: &[u64]) -> Vec<u64> {
    let v = narrow(a, 4);
    let mut x = BytesMut::new();
    x.extend_from_slice(&v);
    let mut y = BytesMut::with_capacity(v.len());
    y.extend_from_slice(&v[v.len() / 2..]);
    y.extend_from_slice(&x);
    let z = BytesMut::from(&v[..]);
    let mut out = vec![x.len() as u64, flag(y.is_empty())];
    widen(&mut out, &x.freeze());
    widen(&mut out, &y.freeze());
    widen(&mut out, &z);
    out
}
fn c_time_make(a: &[u64]) -> Vec<u64> {
    let x = Duration::from_millis(a[0]);
    let y = Duration::from_secs(a[1]);
    let z = Duration::from_nanos(a[2]);
    let w = Duration::from_micros(a[3]);
    let zero: Duration = Default::default();
    let mut out = vec![x.as_secs(), y.as_secs(), z.as_secs(), w.as_secs(), flag(zero == Duration::ZERO)];
    out.push(x.as_millis() as u64);
    out.push(z.as_millis() as u64);
    out.push((y.as_millis() >> 64) as u64);
    out.push(w.as_micros() as u64);
    out.push(z.as_micros() as u64);
    out.push((y.as_micros() >> 64) as u64);
    out.push(z.clone().as_nanos() as u64);
    out
}
fn span(s: u64, n: u64) -> Duration {
    Duration::new(s, (n % 1_000_000_000) as u32)
}
fn shown(out: &mut Vec<u64>, d: Option<Duration>) {
    match d {
        Some(d) => {
            out.push(d.as_secs());
            out.push(d.subsec_nanos() as u64);
        }
        None => out.push(NONE),
    }
}
fn c_time_add(a: &[u64]) -> Vec<u64> {
    let (x, y) = (span(a[0], a[1]), span(a[2], a[3]));
    let mut out = Vec::new();
    match a.len() % 4 {
        0 => shown(&mut out, Some(x + y)),
        1 => {
            shown(&mut out, Some(x - x));
            shown(&mut out, Some(x - y));
        }
        2 => shown(&mut out, Some(x / a[3] as u32)),
        _ => {
            shown(&mut out, x.checked_add(y));
            shown(&mut out, Some(x.saturating_add(y)));
            shown(&mut out, Some(x.saturating_sub(y)));
            shown(&mut out, Some(x.saturating_mul(a[3] as u32)));
            shown(&mut out, x.checked_mul(a[3] as u32));
        }
    }
    out
}
fn c_time_new(a: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    shown(&mut out, Some(Duration::new(a[0], a[1] as u32)));
    shown(&mut out, Some(Duration::MAX));
    out
}
fn c_time_compare(a: &[u64]) -> Vec<u64> {
    let (x, y) = (span(a[0], a[1]), span(a[2], a[3]));
    let mut out = vec![flag(x < y), flag(x <= y), flag(x > y), flag(x >= y), flag(x != y)];
    shown(&mut out, Some(x.min(y)));
    shown(&mut out, Some(x.max(y)));
    out
}
fn c_option_more(a: &[u64]) -> Vec<u64> {
    let (x, y) = (maybe(a[0]), maybe(a[1]));
    let mut out =
        vec![flag(x.is_none_or(|v| v < 4)), or_none(x.or(y)), or_none(x.or_else(|| y)), or_none(x.xor(y))];
    out.push(x.unwrap_or_else(|| 50));
    out.push(x.map_or_else(|| 51, |v| v + 1));
    out.push(at(x.as_ref()));
    out.push(or_none(x.as_ref().copied()));
    out.push(or_none(y.as_ref().cloned()));
    out.push(or_none(x.and(y)));
    pair(&mut out, x.zip(y));
    let nested = if a[2] & 1 == 1 { Some(x) } else { None };
    out.push(or_none(nested.flatten()));
    match x.ok_or(7u64) {
        Ok(v) => out.push(v),
        Err(e) => out.push(e + 60),
    }
    out
}
fn c_option_mut(a: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    let mut x = maybe(a[1]);
    *x.get_or_insert(20) += 1;
    out.push(or_none(x));
    let mut x = maybe(a[2]);
    *x.get_or_insert_with(|| 30) += 1;
    out.push(or_none(x));
    let mut x = maybe(a[3]);
    *x.insert(40) += 1;
    out.push(or_none(x));
    let mut x = maybe(a[0]);
    out.push(or_none(x.replace(41)));
    out.push(or_none(x.take()));
    out.push(or_none(x));
    out
}
fn c_option_order(a: &[u64]) -> Vec<u64> {
    let (x, y) = (maybe(a[0]), maybe(a[1]));
    let mut out = vec![flag(x < y), flag(x <= y), flag(x > y), flag(x >= y), flag(x != y)];
    out.push(or_none(x.max(y)));
    out.push(or_none(x.min(y)));
    match x.partial_cmp(&y) {
        Some(o) => out.push(order(o)),
        None => out.push(NONE),
    }
    out
}
fn c_option_deref(a: &[u64]) -> Vec<u64> {
    let x = if a[0] & 1 == 1 { Some(Box::new(a[1])) } else { None };
    vec![at(x.as_deref())]
}
fn c_result_more(a: &[u64]) -> Vec<u64> {
    let r: Result<u64, u64> = if a[0] & 1 == 1 { Ok(a[1] & 7) } else { Err(a[2] & 7) };
    let mut out =
        vec![flag(r.is_ok()), r.unwrap_or_default(), r.unwrap_or_else(|e| e + 10), r.map_or(30, |v| v + 1)];
    match r.and_then(|v| if v < 4 { Ok(v) } else { Err(v + 20) }) {
        Ok(v) => out.push(v),
        Err(e) => out.push(e + 40),
    }
    out
}
fn c_non_zero(a: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    match NonZeroU64::new(a[0]) {
        Some(x) => {
            out.push(x.get());
            out.push(a[3] / x);
        }
        None => out.push(NONE),
    }
    match NonZeroU32::new(a[1] as u32) {
        Some(x) => out.push(x.clone().get() as u64),
        None => out.push(NONE),
    }
    match NonZeroUsize::new(a[2] as usize) {
        Some(x) => out.push(x.get() as u64),
        None => out.push(NONE),
    }
    out
}
fn c_numbers(a: &[u64]) -> Vec<u64> {
    let (x, y) = (a[0], a[1]);
    let mut out = vec![x.abs_diff(y), x.saturating_mul(y), flag(x.is_multiple_of(y))];
    out.push((x as usize).abs_diff(y as usize) as u64);
    out.push((x as usize).saturating_mul(y as usize) as u64);
    out.push((x as u32).saturating_mul(y as u32) as u64);
    out.push(flag((x as usize).is_multiple_of(y as usize)));
    out.push((x as u16).count_ones() as u64);
    out.push((x as u8).count_ones() as u64);
    out.push(u64::from(x & 1 == 1));
    out.push(u32::from(y & 1 == 1) as u64);
    out.push(u16::from(y & 2 == 2) as u64);
    out.push(u128::from(x & 2 == 2) as u64);
    out
}
fn c_div_ceil_u64(a: &[u64]) -> Vec<u64> {
    vec![a[0].div_ceil(a[1])]
}
fn c_narrowing(a: &[u64]) -> Vec<u64> {
    let x = a[0];
    let mut out = Vec::new();
    out.push(or_none(usize::try_from(x).ok().map(|v| v as u64)));
    out.push(or_none(u32::try_from(x).ok().map(|v| v as u64)));
    out.push(or_none(u16::try_from(x).ok().map(|v| v as u64)));
    out.push(or_none(u8::try_from(x).ok().map(|v| v as u64)));
    out.push(or_none(u32::try_from(x as usize).ok().map(|v| v as u64)));
    out.push(or_none(u16::try_from(x as usize).ok().map(|v| v as u64)));
    out.push(or_none(u64::try_from(x as usize).ok()));
    out.push(or_none(u64::try_from((x as u128) << (a[1] & 7)).ok()));
    out.push(or_none(u16::try_from(x as u32).ok().map(|v| v as u64)));
    out.push(or_none(u8::try_from(x as u32).ok().map(|v| v as u64)));
    out.push(or_none(u8::try_from(x as u16).ok().map(|v| v as u64)));
    out
}
fn c_slice_ends(a: &[u64]) -> Vec<u64> {
    let v = narrow(a, 4);
    let mut out = Vec::new();
    if let Some(x) = v.first_chunk::<2>() {
        widen(&mut out, x);
    }
    if let Some(x) = v.last_chunk::<3>() {
        widen(&mut out, x);
    }
    if let Some((x, y)) = v.split_last_chunk::<2>() {
        widen(&mut out, x);
        widen(&mut out, y);
    }
    if let Some((x, y)) = v.split_last() {
        out.push(*x as u64);
        widen(&mut out, y);
    }
    let h = v.len() / 2;
    out.push(flag(v.starts_with(&v[h..])));
    out.push(flag(v.ends_with(&v[..h])));
    out.push(flag(v.starts_with(&v[..h])));
    if let Some(x) = v.strip_prefix(&v[h..h + h / 2]) {
        widen(&mut out, x);
    }
    out
}
fn c_slice_order(a: &[u64]) -> Vec<u64> {
    let v = narrow(a, 4);
    let h = v.len() / 2;
    let (x, y) = (&v[..h], &v[h..]);
    vec![
        order(x.cmp(y)),
        flag(x < y),
        flag(x <= y),
        flag(x > y),
        flag(x >= y),
        flag(<&[u8]>::partial_cmp(&x, &y) == Some(Ordering::Less)),
        flag(x.partial_cmp(y) == Some(Ordering::Greater)),
    ]
}
fn c_concat(a: &[u64]) -> Vec<u64> {
    let v = narrow(a, 4);
    let h = v.len() / 2;
    let mut out = Vec::new();
    widen(&mut out, &[&v[h..], &v[..h], &[9][..]].concat());
    widen(&mut out, &[v.clone(), v[h..].to_vec()].concat());
    widen(&mut out, &[[a[0] as u8, 1], [a[1] as u8, 2]].concat());
    out
}
fn c_search(a: &[u64]) -> Vec<u64> {
    let mut v = Vec::new();
    for x in set_of(&a[1..]).iter() {
        v.push(*x);
    }
    match v.binary_search(&(a[0] & 15)) {
        Ok(i) => vec![1, i as u64],
        Err(i) => vec![0, i as u64],
    }
}
fn c_vec_more(a: &[u64]) -> Vec<u64> {
    let mut v = a.to_vec();
    let k = a[0] & 3;
    v.retain(|x| *x & 3 != k);
    let mut out = v.clone();
    if let Some(x) = v.last_mut() {
        *x = 5;
    }
    if let Some(x) = v.first_mut() {
        *x = 6;
    }
    let mut w = v.split_off((a[1] & 3) as usize);
    w.resize_with((a[2] & 7) as usize, || 8);
    out.extend_from_slice(&v);
    out.push(NONE);
    out.extend_from_slice(&w);
    out
}
fn c_sort(a: &[u64]) -> Vec<u64> {
    let mut v = Vec::new();
    for i in 0..a.len() {
        v.push((a[i] & 7, a[i] >> 3 & 7));
    }
    let mut w = v.clone();
    v.sort();
    w.sort_by_key(|x| x.0);
    let mut out = Vec::new();
    for i in 0..v.len() {
        out.push(v[i].0 * 8 + v[i].1);
        out.push(w[i].0 * 8 + w[i].1);
    }
    out
}
fn c_tuple_order(a: &[u64]) -> Vec<u64> {
    let (x, y) = ((a[0] & 1, a[1] & 1, a[2] & 1), (a[0] >> 1 & 1, a[1] >> 1 & 1, a[3] & 1));
    let (p, q) = ((x.0, x.1), (y.0, y.1));
    let mut out = vec![order(x.cmp(&y)), flag(x < y), flag(x <= y), flag(x > y), flag(x >= y)];
    out.push(flag(x.partial_cmp(&y) == Some(Ordering::Less)));
    out.push(flag(p <= q));
    out.push(flag(p > q));
    out.push(order((x.0 == 1).cmp(&(y.0 == 1))));
    out
}
fn c_arc_more(a: &[u64]) -> Vec<u64> {
    let v = narrow(a, 4);
    let x: Arc<Vec<u8>> = Arc::from(v.clone());
    let y = Arc::new(v[v.len() / 2..].to_vec());
    let mut out = vec![order(x.cmp(&y))];
    match x.partial_cmp(&y) {
        Some(o) => out.push(order(o)),
        None => out.push(NONE),
    }
    widen(&mut out, x.as_ref());
    let z: Arc<[u8]> = v.into();
    widen(&mut out, &z);
    out
}
fn c_iter_more(a: &[u64]) -> Vec<u64> {
    let k = a[0] & 3;
    let mut out = vec![a.iter().filter(|x| **x & 3 == k).count() as u64];
    out.push(at(a[4..].iter().max()));
    out.push(at(a[4..].iter().min()));
    out.push(a.iter().count() as u64);
    out.push(a.iter().fold(0, |s, x| s ^ *x));
    out
}
fn ordered(v: &[u64]) -> Set<u64> {
    let (mut seen, mut distinct) = (BTreeSet::new(), Vec::new());
    for i in 0..v.len() {
        if seen.insert(v[i]) {
            distinct.push(v[i]);
        }
    }
    match Set::try_from(distinct) {
        Ok(s) => s,
        Err(_) => panic!("distinct items"),
    }
}
fn c_ordered_set(a: &[u64]) -> Vec<u64> {
    let mut v = Vec::new();
    for i in 2..a.len() {
        v.push(a[i] & 31);
    }
    let (x, i) = (a[0] & 31, (a[1] & 7) as usize);
    let s = ordered(&v);
    let mut out = vec![s.len() as u64, flag(s.is_empty()), at(s.get(i)), place(s.position(&x))];
    for y in s.iter() {
        out.push(*y);
    }
    let whole: &[u64] = s.as_ref();
    out.push(whole.len() as u64);
    match Set::try_from(v) {
        Ok(t) => out.push(flag(t == s.clone())),
        Err(_) => out.push(NONE),
    }
    let empty: Set<u64> = Default::default();
    out.push(empty.len() as u64);
    out.push(flag(ordered(&a[..(a[0] & 1) as usize]) == empty));
    if i < s.len() || x == 0 {
        out.push(s[i]);
    }
    out.extend_from_slice(&Vec::from(s));
    out
}
fn paired(v: &[(u64, u64)]) -> Map<u64, u64> {
    let (mut seen, mut distinct) = (BTreeSet::new(), Vec::new());
    for i in 0..v.len() {
        if seen.insert(v[i].0) {
            distinct.push(v[i]);
        }
    }
    match Map::try_from(distinct) {
        Ok(m) => m,
        Err(_) => panic!("distinct keys"),
    }
}
fn c_ordered_map(a: &[u64]) -> Vec<u64> {
    let mut v = Vec::new();
    let mut values = Vec::new();
    for i in 3..a.len() {
        v.push((a[i] & 31, a[i] >> 5 & 7));
        values.push(a[i] >> 8 & 7);
    }
    let (x, i) = (a[0] & 31, (a[1] & 7) as usize);
    let mut m = paired(&v);
    let mut out = vec![m.len() as u64, flag(m.is_empty()), at(m.get(i)), place(m.position(&x))];
    out.push(at(m.value(i)));
    out.push(at(m.get_value(&x)));
    for y in m.iter() {
        out.push(*y);
    }
    out.extend_from_slice(m.values());
    out.push(m.keys().len() as u64);
    let (names, set): (&[u64], &Set<u64>) = (m.as_ref(), &m);
    out.extend_from_slice(names);
    out.push(set.len() as u64);
    match Map::try_from(v) {
        Ok(t) => out.push(flag(t == m.clone())),
        Err(_) => out.push(NONE),
    }
    let sums = m.map_values(|k, y| *k + *y);
    out.extend_from_slice(sums.values());
    if let Some(y) = m.get_value_mut(&x) {
        *y += 100;
    }
    if i < m.len() {
        m.values_mut()[i] += 200;
    }
    out.extend_from_slice(m.values());
    let empty: Map<u64, u64> = Default::default();
    out.push(empty.len() as u64);
    out.push(empty.values().len() as u64);
    out.push(flag(paired(&[(1, 2)][..(a[0] & 1) as usize]) == empty));
    values.truncate(values.len() - (a[2] & 1) as usize * values.len().min(1));
    match Map::from_parts(m.into_keys(), values) {
        Some(t) => out.extend_from_slice(t.values()),
        None => out.push(NONE),
    }
    out
}
fn arranged(v: &[u8], copy: bool) -> Cow<'_, [u8]> {
    if copy { Cow::Owned(v[v.len() / 2..].to_vec()) } else { Cow::Borrowed(v) }
}
fn c_cow(a: &[u64]) -> Vec<u64> {
    let v = narrow(a, 4);
    let x = arranged(&v, a[0] & 1 == 1);
    let mut out = Vec::new();
    widen(&mut out, &x);
    match arranged(&v, a[1] & 1 == 1) {
        Cow::Borrowed(b) => widen(&mut out, b),
        Cow::Owned(b) => out.push(b.len() as u64),
    }
    widen(&mut out, &x.into_owned());
    widen(&mut out, &v[..].to_owned());
    out
}
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Holder {
    data: Bytes,
    set: BTreeSet<u64>,
    queue: VecDeque<u64>,
    map: BTreeMap<u64, u64>,
    time: Duration,
    names: Set<u64>,
    pairs: Map<u64, u64>,
    limit: Option<NonZeroU32>,
}
fn holder(a: &[u64]) -> Holder {
    Holder {
        data: Bytes::from(narrow(a, 1)),
        set: set_of(&a[1..]),
        queue: deque_of(&a[1..]),
        map: map_of(&a[1..]),
        time: Duration::from_nanos(a[0] & 1),
        names: ordered(&a[1..]),
        pairs: paired(&[(1, 2)][..a.len().min(2) - 1]),
        limit: NonZeroU32::new(a[0] as u32 >> 1 & 1),
    }
}
fn c_derived(a: &[u64]) -> Vec<u64> {
    let x = holder(&a[..a.len() / 2]);
    let y = holder(&a[a.len() / 2..]);
    let empty: Holder = Default::default();
    vec![flag(x == y), flag(x == x.clone()), flag(holder(&a[..1]) != empty), y.queue.len() as u64]
}
fn c_chains(a: &[u64]) -> Vec<u64> {
    let (m, s, d) = (map_of(&a[1..]), set_of(&a[1..]), deque_of(&a[1..]));
    let k = a[0] & 15;
    let mut out = vec![flag(m.values().any(|v| *v == k)), flag(m.keys().all(|x| *x != k))];
    out.push(flag(m.iter().any(|(x, v)| *x + *v == k)));
    out.push(flag(s.iter().any(|x| *x == k)));
    out.push(flag(s.iter().all(|x| *x <= k)));
    out.push(flag(d.iter().any(|x| *x == k)));
    out.push(flag(d.iter().all(|x| *x != k)));
    out.push(place(d.iter().position(|x| *x == k)));
    out.push(m.values().filter(|v| **v < k).count() as u64);
    out.push(d.iter().filter(|v| **v < k).count() as u64);
    out.push(m.values().sum::<u64>());
    out.push(at(m.values().max()));
    out.push(at(d.iter().min()));
    out
}
fn c_extend(a: &[u64]) -> Vec<u64> {
    let mut s = set_of(&a[..2]);
    s.extend(a[2..].to_vec());
    let mut v = a[..2].to_vec();
    v.extend(set_of(&a[2..]));
    let mut d = deque_of(&a[..2]);
    d.extend(a[2..].to_vec());
    let w: Vec<u64> = deque_of(a).into_iter().collect();
    let t: BTreeSet<u64> = a.to_vec().into_iter().collect();
    let mut out = v;
    members(&mut out, &s);
    items(&mut out, &d);
    out.extend_from_slice(&w);
    members(&mut out, &t);
    out
}
fn c_drain(a: &[u64]) -> Vec<u64> {
    let mut v = a.to_vec();
    let mut out = Vec::new();
    for x in v.drain(..(a[0] & 7) as usize) {
        out.push(x);
    }
    out.push(NONE);
    out.extend_from_slice(&v);
    let mut d = deque_of(a);
    for x in d.drain((a[1] & 3) as usize..) {
        out.push(x);
    }
    items(&mut out, &d);
    out
}
fn c_overrides(a: &[u64]) -> Vec<u64> {
    let (m, s, d) = (map_of(&a[4..]), set_of(&a[4..]), deque_of(&a[4..]));
    let mut out = vec![at(m.keys().max()), at(m.keys().min()), at(s.iter().max()), at(s.iter().min())];
    pair_at(&mut out, m.iter().max());
    pair_at(&mut out, m.iter().min());
    out.push(d.iter().fold(1, |t, x| (t * 3 + *x) & 1023));
    out.push(d.clone().into_iter().fold(1, |t, x| (t * 5 + x) & 1023));
    out.push(d.into_iter().count() as u64);
    out
}
/// A key whose order reads the first part alone.
#[derive(Clone, Copy)]
struct Tag(u64, u64);
impl PartialEq for Tag {
    fn eq(&self, other: &Tag) -> bool {
        self.0 == other.0
    }
}
impl Eq for Tag {}
impl PartialOrd for Tag {
    fn partial_cmp(&self, other: &Tag) -> Option<Ordering> {
        Some(self.0.cmp(&other.0))
    }
}
impl Ord for Tag {
    fn cmp(&self, other: &Tag) -> Ordering {
        self.0.cmp(&other.0)
    }
}
fn tags(a: &[u64]) -> Vec<Tag> {
    let mut out = Vec::new();
    for i in 0..a.len() {
        out.push(Tag(a[i] & 7, i as u64));
    }
    out
}
fn tag_at(o: Option<&Tag>) -> u64 {
    match o {
        Some(x) => x.1,
        None => NONE,
    }
}
fn tagged_entries(out: &mut Vec<u64>, m: &BTreeMap<Tag, u64>) {
    for (k, v) in m.iter() {
        out.push(k.1);
        out.push(*v);
    }
}
fn tagged_members(out: &mut Vec<u64>, s: &BTreeSet<Tag>) {
    for x in s.iter() {
        out.push(x.1);
    }
    out.push(NONE);
}
fn c_tagged(a: &[u64]) -> Vec<u64> {
    let (mut m, mut n) = (BTreeMap::new(), BTreeMap::new());
    let (mut s, mut t) = (BTreeSet::new(), BTreeSet::new());
    let v = tags(a);
    for i in 0..v.len() {
        if i & 1 == 0 {
            m.insert(v[i], i as u64);
            s.insert(v[i]);
        } else {
            n.insert(v[i], i as u64);
            t.insert(v[i]);
        }
    }
    m.append(&mut n);
    s.append(&mut t);
    let mut out = Vec::new();
    tagged_entries(&mut out, &m);
    tagged_members(&mut out, &s);
    let probe = Tag(a[0] >> 3 & 7, NONE);
    out.push(tag_at(s.get(&probe)));
    if let Some((k, _)) = m.get_key_value(&probe) {
        out.push(k.1);
    }
    if let Some((k, _)) = m.remove_entry(&probe) {
        out.push(k.1);
    }
    let all: BTreeSet<Tag> = v.clone().into_iter().collect();
    tagged_members(&mut out, &all);
    let mut more = BTreeSet::new();
    more.extend(v);
    tagged_members(&mut out, &more);
    out
}
fn c_ties(a: &[u64]) -> Vec<u64> {
    let mut v = tags(a);
    let mut out = vec![tag_at(v.iter().max()), tag_at(v.iter().min())];
    out.push(a.iter().fold(1, |t, x| (t * 3 + (*x & 7)) & 1023));
    out.push(a.to_vec().into_iter().fold(1, |t, x| (t * 5 + (x & 7)) & 1023));
    out.push(a.to_vec().into_iter().count() as u64);
    v.sort();
    for i in 0..v.len() {
        out.push(v[i].1);
    }
    out
}
fn map_after(out: &mut Vec<u64>, m: &BTreeMap<u64, u64>, x: u64) {
    for (k, v) in m.range((Bound::Excluded(x), Bound::Unbounded)) {
        out.push(*k + 16 * *v);
    }
    out.push(NONE);
}
fn map_inside(out: &mut Vec<u64>, m: &BTreeMap<u64, u64>, x: u64, y: u64) {
    for (k, v) in m.range((Bound::Excluded(x), Bound::Excluded(y))) {
        out.push(*k + 16 * *v);
    }
}
fn c_bounds(a: &[u64]) -> Vec<u64> {
    let m = map_of(&a[2..]);
    let (x, y) = (a[0] & 15, a[1] & 15);
    let mut out = Vec::new();
    map_after(&mut out, &m, x);
    if a[0] & 16 == 0 {
        map_inside(&mut out, &m, x, y);
    } else {
        let b = Bytes::from(narrow(a, 2));
        widen(&mut out, &b.slice((Bound::Excluded(x as usize & 3), Bound::Included(y as usize & 7))));
    }
    out
}
fn raise(m: &mut BTreeMap<u64, u64>, k: u64) {
    for v in m.values_mut() {
        *v += 100;
        if *v == k + 100 {
            break;
        }
    }
}
fn hoist(d: &mut VecDeque<u64>, k: u64) {
    for v in d.iter_mut() {
        if *v == k {
            break;
        }
        *v += 100;
    }
}
fn c_breaks(a: &[u64]) -> Vec<u64> {
    let k = a[0] & 15;
    let mut out = Vec::new();
    let (mut m, mut d) = (map_of(&a[1..]), deque_of(&a[1..]));
    raise(&mut m, k);
    hoist(&mut d, k);
    entries(&mut out, &m);
    items(&mut out, &d);
    let mut v = a.to_vec();
    out.push(or_none(v.drain(1..3).next()));
    out.extend_from_slice(&v);
    out
}
/// A value whose copy is the next value.
struct Next(u64);
impl Clone for Next {
    fn clone(&self) -> Next {
        Next(self.0 + 1)
    }
}
fn c_copies(a: &[u64]) -> Vec<u64> {
    let x = if a[0] & 1 == 1 { Some(Next(a[1] & 7)) } else { None };
    let v = vec![Next(a[2] & 7), Next(a[3] & 7)];
    let mut out = Vec::new();
    match x.as_ref().cloned() {
        Some(y) => out.push(y.0),
        None => out.push(NONE),
    }
    let w = v[..].to_owned();
    out.push(w[0].0);
    out.push(w[1].0);
    let mut d = VecDeque::new();
    d.push_back(Next(a[2] & 7));
    out.push(d.clone()[0].0);
    out.push([&v[..1], &v[1..]].concat()[1].0);
    let (p, q) = (NonZeroU32::new(a[0] as u32 & 3), NonZeroU32::new(a[1] as u32 & 3));
    if let (Some(p), Some(q)) = (p, q) {
        out.push(flag(p == q));
        out.push(flag(p != q));
    }
    out
}
fn c_capacity(a: &[u64]) -> Vec<u64> {
    let n = if a[0] >> 63 == 1 { a[0] } else { a[0] & 255 };
    vec![BytesMut::with_capacity(n as usize).len() as u64]
}
fn c_spent(a: &[u64]) -> Vec<u64> {
    let (m, s) = (map_of(&a[2..]), set_of(&a[2..]));
    let (x, y) = (a[0] & 15, a[1] & 15);
    let mut r = x..=x;
    if a[2] & 3 == 0 {
        r.next();
    }
    let mut out = Vec::new();
    pair_at(&mut out, m.range(r).next());
    if a[2] & 1 == 1 {
        out.push(at(s.range(x..y).next()));
    }
    out
}
fn swap_two(d: &mut VecDeque<u64>) {
    let mut it = d.iter_mut();
    let x = it.next();
    let y = it.next();
    if let (Some(x), Some(y)) = (x, y) {
        let z = *x;
        *x = *y + 100;
        *y = z + 200;
    }
}
fn c_loans(a: &[u64]) -> Vec<u64> {
    let mut d = deque_of(a);
    swap_two(&mut d);
    let mut out = Vec::new();
    items(&mut out, &d);
    out
}
fn c_sharper(a: &[u64]) -> Vec<u64> {
    let v = narrow(a, 2);
    let h = v.len() / 2;
    let (x, w) = (Bytes::copy_from_slice(&v[..h]), v[h..2 * h].to_vec());
    let mut out = vec![flag(x == w), flag(w == x), flag(v[..h].starts_with(&v)), flag(v[h..].ends_with(&v))];
    out.push(flag(v[..h].strip_prefix(&v[..]).is_some()));
    let (p, q) = (a[0] & 1, a[1] & 1);
    let (m, n) = (paired(&[(1, 2), (2 + p, 4)]), paired(&[(1, 2 + q), (2, 4)]));
    out.push(flag(m == n));
    out.push(flag(m.keys() == n.keys()));
    out.push(flag(paired(&[(1, 2)][..p as usize]).is_empty()));
    out.push(flag(ordered(&[1][..q as usize]).is_empty()));
    match Set::try_from(vec![1, 1 + p]) {
        Ok(_) => out.push(0),
        Err(Error::DuplicateKey) => out.push(1),
        Err(Error::DuplicateValue) => out.push(2),
    }
    match Map::try_from(vec![(1, 0), (1 + q, 0)]) {
        Ok(_) => out.push(0),
        Err(Error::DuplicateKey) => out.push(1),
        Err(Error::DuplicateValue) => out.push(2),
    }
    let t = span(a[2], a[3]);
    shown(&mut out, t.checked_add(Duration::MAX - t));
    shown(&mut out, Some(t + (Duration::MAX - t)));
    let mut d = deque_of(a);
    out.push(or_none(d.drain(1..3).next()));
    items(&mut out, &d);
    out.push(NONE);
    d.truncate(p as usize);
    items(&mut out, &d);
    out
}
fn c_backs(a: &[u64]) -> Vec<u64> {
    let (m, s) = (map_of(a), set_of(a));
    let x = a[0] & 7;
    let (mut keys, mut values, mut entries) = (m.keys(), m.values(), m.range(x..));
    let (mut all, mut some) = (s.iter(), s.range(x..));
    let mut out =
        vec![at(keys.next_back()), at(keys.next_back()), at(values.next_back()), at(values.next_back())];
    pair_at(&mut out, entries.next_back());
    pair_at(&mut out, entries.next_back());
    out.push(at(all.next_back()));
    out.push(at(all.next_back()));
    out.push(at(some.next_back()));
    out.push(at(some.next_back()));
    out
}
fn c_state(a: &[u64]) -> Vec<u64> {
    let (mut i, mut j, mut k, mut l) = (0u64, 0u64, 0u64, 0u64);
    let mut v = a.to_vec();
    v.retain(move |_| {
        i += 1;
        i % 3 != 0
    });
    v.resize_with(a.len() + 2, move || {
        j += 1;
        j
    });
    let counted = paired(&[(1, a[0] & 7), (2, a[1] & 7)]).map_values(move |_, y| {
        k += 10;
        k + *y
    });
    v.extend_from_slice(counted.values());
    v.push(a.iter().fold(0, move |t, x| {
        l += 1;
        t + l * (*x & 3)
    }));
    v
}
fn c_lazy(a: &[u64]) -> Vec<u64> {
    let zero = a[0] & 1;
    let mut m = map_of(&a[1..]);
    let mut x = maybe(a[1]);
    let r: Result<u64, u64> = if a[2] & 1 == 1 { Ok(3) } else { Err(4) };
    match a[3] & 7 {
        0 => vec![*m.entry(a[1] >> 1 & 15).or_insert_with(|| 10 / zero)],
        1 => vec![*x.get_or_insert_with(|| 10 / zero)],
        2 => vec![x.unwrap_or_else(|| 10 / zero)],
        3 => vec![or_none(x.or_else(|| Some(10 / zero)))],
        4 => vec![x.map_or_else(|| 10 / zero, |y| y + 1)],
        5 => vec![r.unwrap_or_else(|e| e / zero)],
        6 => vec![r.map_or(1, |y| y / zero)],
        _ => vec![flag(x.is_none_or(|y| y / zero > 1))],
    }
}
fn c_edges(a: &[u64]) -> Vec<u64> {
    let (x, y) = (a[0] & 7, a[1] & 7);
    let mut out = Vec::new();
    match a[2] & 3 {
        0 => {
            let mut v = a.to_vec();
            out.push(or_none(v.drain(x as usize..y as usize).next()));
            out.extend_from_slice(&v);
        }
        1 => {
            let mut d = deque_of(a);
            out.push(or_none(d.drain(x as usize..y as usize).next()));
            items(&mut out, &d);
        }
        2 => pair_at(&mut out, map_of(a).range((Bound::Excluded(x), Bound::Included(y))).next()),
        _ => {
            let mut m = BTreeMap::new();
            m.insert(Tag(x & 1, 10), 1);
            *m.entry(Tag(y & 1, 20)).or_insert(5) += 1;
            tagged_entries(&mut out, &m);
        }
    }
    out
}

/// The case with this number.
pub fn run(case: u32, a: &[u64]) -> Vec<u64> {
    match case {
        0 => c_map_ends(a),
        1 => c_map_keys(a),
        2 => c_map_into(a),
        3 => c_map_values_mut(a),
        4 => c_map_iter_mut(a),
        5 => c_map_range(a),
        6 => c_map_split(a),
        7 => c_map_back(a),
        8 => c_set_calls(a),
        9 => c_set_whole(a),
        10 => c_set_range(a),
        11 => c_deque_calls(a),
        12 => c_deque_whole(a),
        13 => c_deque_iter_mut(a),
        14 => c_bytes_make(a),
        15 => c_bytes_slice(a),
        16 => c_bytes_split(a),
        17 => c_bytes_order(a),
        18 => c_bytes_keys(a),
        19 => c_bytes_mut(a),
        20 => c_time_make(a),
        21 => c_time_add(a),
        22 => c_time_new(a),
        23 => c_time_compare(a),
        24 => c_option_more(a),
        25 => c_option_mut(a),
        26 => c_option_order(a),
        27 => c_option_deref(a),
        28 => c_result_more(a),
        29 => c_non_zero(a),
        30 => c_numbers(a),
        31 => c_div_ceil_u64(a),
        32 => c_narrowing(a),
        33 => c_slice_ends(a),
        34 => c_slice_order(a),
        35 => c_concat(a),
        36 => c_search(a),
        37 => c_vec_more(a),
        38 => c_sort(a),
        39 => c_tuple_order(a),
        40 => c_arc_more(a),
        41 => c_iter_more(a),
        42 => c_ordered_set(a),
        43 => c_ordered_map(a),
        44 => c_cow(a),
        45 => c_derived(a),
        46 => c_chains(a),
        47 => c_extend(a),
        48 => c_drain(a),
        49 => c_overrides(a),
        50 => c_tagged(a),
        51 => c_ties(a),
        52 => c_bounds(a),
        53 => c_breaks(a),
        54 => c_copies(a),
        55 => c_capacity(a),
        56 => c_spent(a),
        57 => c_loans(a),
        58 => c_sharper(a),
        59 => c_backs(a),
        60 => c_state(a),
        61 => c_lazy(a),
        62 => c_edges(a),
        _ => Vec::new(),
    }
}

/// The names of the cases.
pub const NAMES: &[&str] = &[
    "map_ends",
    "map_keys",
    "map_into",
    "map_values_mut",
    "map_iter_mut",
    "map_range",
    "map_split",
    "map_back",
    "set_calls",
    "set_whole",
    "set_range",
    "deque_calls",
    "deque_whole",
    "deque_iter_mut",
    "bytes_make",
    "bytes_slice",
    "bytes_split",
    "bytes_order",
    "bytes_keys",
    "bytes_mut",
    "time_make",
    "time_add",
    "time_new",
    "time_compare",
    "option_more",
    "option_mut",
    "option_order",
    "option_deref",
    "result_more",
    "non_zero",
    "numbers",
    "div_ceil_u64",
    "narrowing",
    "slice_ends",
    "slice_order",
    "concat",
    "search",
    "vec_more",
    "sort",
    "tuple_order",
    "arc_more",
    "iter_more",
    "ordered_set",
    "ordered_map",
    "cow",
    "derived",
    "chains",
    "extend",
    "drain",
    "overrides",
    "tagged",
    "ties",
    "bounds",
    "breaks",
    "copies",
    "capacity",
    "spent",
    "loans",
    "sharper",
    "backs",
    "state",
    "lazy",
    "edges",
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

#[test]
fn each_default_is_seen_equal_and_unequal() {
    for (name, at, equal) in
        [("set_whole", 4, 1), ("ordered_set", 8, 1), ("ordered_map", 16, 1), ("derived", 2, 0)]
    {
        let case = NAMES.iter().position(|known| *known == name).unwrap() as u32;
        assert_eq!([0, 1].map(|x| run(case, &[x, 0, 0, 0])[at]), [equal, 1 - equal], "{name}");
    }
}

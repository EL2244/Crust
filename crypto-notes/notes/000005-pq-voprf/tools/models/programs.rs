// Whole programs over slices, vectors and iterators, and patterns of borrows.

fn opt(x: Option<u64>, out: &mut Vec<u64>) {
    match x {
        Some(v) => {
            out.push(1);
            out.push(v)
        }
        None => out.push(0),
    }
}

fn ix(x: u64) -> usize {
    (x % 19) as usize
}

fn bump(a: &mut [u64], k: u64) {
    let mut i = 0;
    while i < a.len() {
        a[i] = a[i].wrapping_add(k + i as u64);
        i += 1;
    }
}

pub fn index(x: &[u64; 16]) -> Vec<u64> {
    let v = x.to_vec();
    let s = &x[..];
    [x[ix(x[0])], v[ix(x[1])], s[ix(x[2])], s.len() as u64, s.is_empty() as u64].to_vec()
}

pub fn ranges(x: &[u64; 16]) -> Vec<u64> {
    let mut r = x[ix(x[0])..ix(x[1])].to_vec();
    r.extend_from_slice(&x[..ix(x[2])]);
    r.extend_from_slice(&x[ix(x[3])..]);
    r
}

pub fn ranges_vec(x: &[u64; 16]) -> Vec<u64> {
    let v = x.to_vec();
    let mut r = v[ix(x[0])..ix(x[1])].to_vec();
    r.extend_from_slice(&v[..ix(x[2])]);
    r.extend_from_slice(&v[ix(x[3])..]);
    r.extend_from_slice(&v[..]);
    r
}

pub fn ranges_mut(x: &[u64; 16]) -> Vec<u64> {
    let mut a = *x;
    bump(&mut a[ix(x[0])..ix(x[1])], 1);
    bump(&mut a[..ix(x[2])], 20);
    bump(&mut a[ix(x[3])..], 300);
    bump(&mut a[..], 4000);
    a.to_vec()
}

pub fn ranges_mut_vec(x: &[u64; 16]) -> Vec<u64> {
    let mut a = x.to_vec();
    bump(&mut a[ix(x[0])..ix(x[1])], 1);
    bump(&mut a[..ix(x[2])], 20);
    bump(&mut a[ix(x[3])..], 300);
    bump(&mut a, 4000);
    a[ix(x[4])] = 5;
    a
}

fn put(o: Option<&[u64]>, r: &mut Vec<u64>) {
    match o {
        Some(v) => r.extend_from_slice(v),
        None => r.push(78),
    }
}

fn put1(o: Option<&u64>) -> u64 {
    match o {
        Some(v) => *v,
        None => 77,
    }
}

pub fn get(x: &[u64; 16]) -> Vec<u64> {
    let mut r = Vec::new();
    r.push(put1(x.get(ix(x[0]))));
    put(x.get(ix(x[1])..ix(x[2])), &mut r);
    put(x.get(..ix(x[3])), &mut r);
    put(x.get(ix(x[4])..), &mut r);
    r
}

fn checked(a: &[u64], n: usize, r: &mut Vec<u64>) {
    match a.split_at_checked(n) {
        Some((c, d)) => {
            r.extend_from_slice(d);
            r.extend_from_slice(c)
        }
        None => r.push(9),
    }
}

fn first(a: &[u64], r: &mut Vec<u64>) {
    match a.split_first() {
        Some((h, t)) => {
            r.push(*h);
            r.extend_from_slice(t)
        }
        None => r.push(10),
    }
}

pub fn split(x: &[u64; 16]) -> Vec<u64> {
    let (a, b) = x.split_at(ix(x[0]));
    let mut r = b.to_vec();
    r.extend_from_slice(a);
    checked(a, ix(x[1]), &mut r);
    first(a, &mut r);
    r
}

fn cross(a: &mut [u64], b: &mut [u64]) {
    let n = if a.len() < b.len() { a.len() } else { b.len() };
    for i in 0..n {
        let t = a[i];
        a[i] = t.wrapping_sub(b[i]);
        b[i] = t.wrapping_add(b[i]);
    }
}

pub fn split_mut(x: &[u64; 16]) -> Vec<u64> {
    let mut v = *x;
    let (a, b) = v.split_at_mut(ix(x[0]));
    cross(a, b);
    let (c, d) = b.split_at_mut(ix(x[1]) / 2);
    cross(d, a);
    bump(c, 3);
    bump(a, 9);
    v.to_vec()
}

pub fn split_mut_in_loop(x: &[u64; 16]) -> Vec<u64> {
    let mut v = x.to_vec();
    let len = 1 + ix(x[0]) % 4;
    let mut s = 0;
    while s + 2 * len <= 16 {
        let (a, b) = v[s..s + 2 * len].split_at_mut(len);
        cross(a, b);
        s += 2 * len;
    }
    v
}

fn pick<'a>(a: &'a mut u64, b: &'a mut u64, first: bool) -> &'a mut u64 {
    if first { a } else { b }
}

fn elem(a: &mut [u64], i: usize) -> &mut u64 {
    &mut a[i]
}

fn two<'a, 'b>(a: &'a mut [u64], b: &'b mut [u64]) -> (&'b mut u64, &'a mut u64) {
    (&mut b[1], &mut a[0])
}

pub fn returned_borrows(x: &[u64; 16]) -> Vec<u64> {
    let (mut a, mut b) = (x[0], x[1]);
    *pick(&mut a, &mut b, x[2] & 1 == 1) ^= 0xff;
    let mut v = *x;
    *elem(&mut v, ix(x[3])) = a;
    let mut w = [b, a, 3];
    let (p, q) = two(&mut v, &mut w);
    *p = 11;
    *q = 12;
    let mut r = v.to_vec();
    r.extend_from_slice(&w);
    r
}

pub fn nested_arrays(x: &[u64; 16]) -> Vec<u64> {
    let mut m = [[0u64; 4]; 4];
    for i in 0..16 {
        m[i % 4][i / 4] = x[i];
    }
    let row = &mut m[ix(x[0]) % 5];
    row[2] = 1;
    let mut vv = alloc::vec![[7u64; 2]; 3];
    vv[1][0] = m[1][2];
    vv[ix(x[1]) % 4][1] ^= 8;
    [m[0][2], m[1][2], m[2][2], m[3][2], m[3][0], vv[0][1], vv[1][0], vv[1][1], vv[2][1]].to_vec()
}

pub fn slice_methods(x: &[u64; 16]) -> Vec<u64> {
    let mut v = *x;
    v.swap(ix(x[0]), ix(x[1]));
    v[..ix(x[2]) % 8].reverse();
    v[12..].fill(x[3]);
    v[8..10].copy_from_slice(&x[..2 + (x[4] % 9 == 0) as usize]);
    let mut r = v.to_vec();
    r.push(x.contains(&x[5].wrapping_add(1)) as u64);
    r.push((v == *x) as u64);
    r.push((v[..3] == x[..3]) as u64);
    r.push((v[..3] != x[..ix(x[6]) % 5]) as u64);
    r.push((r == x.to_vec()) as u64);
    r
}

pub fn vec_methods(x: &[u64; 16]) -> Vec<u64> {
    let mut v: Vec<u64> = Vec::with_capacity(4);
    v.push(x[0]);
    v.resize(ix(x[1]), x[2]);
    v.push(x[3]);
    let mut w = v.clone();
    w.resize(ix(x[4]), 1);
    w.extend_from_slice(&alloc::vec![x[5]; ix(x[6])]);
    w.extend_from_slice(&Vec::from([x[7], x[8]]));
    w.push(v.len() as u64);
    w
}

fn try3(s: &[u64]) -> [u64; 3] {
    let a: Result<[u64; 3], _> = s.try_into();
    match a {
        Ok(v) => v,
        Err(_) => [1, 2, 3],
    }
}

fn try2(s: &[u64]) -> u64 {
    let b: Result<&[u64; 2], _> = s.try_into();
    match b {
        Ok(v) => v[1],
        Err(_) => 4,
    }
}

pub fn conversions(x: &[u64; 16]) -> Vec<u64> {
    let s = &x[..ix(x[0]) % 6];
    let mut r = try3(s).to_vec();
    r.push(try2(s));
    let c: [u64; 4] = x[..4 + (x[1] % 7 == 0) as usize].try_into().unwrap();
    r.extend_from_slice(&c.clone());
    r
}

fn sum_range(a: usize, b: usize, r: &mut Vec<u64>) {
    for i in a..b {
        r.push(i as u64);
    }
}
fn sum_incl(a: u8, b: u8, r: &mut Vec<u64>) {
    for i in a..=b {
        r.push(i as u64);
    }
}
fn sum_rev(a: u32, b: u32, r: &mut Vec<u64>) {
    for i in (a..b).rev() {
        r.push(i as u64);
    }
}
fn sum_step(a: u64, b: u64, s: usize, r: &mut Vec<u64>) {
    for i in (a..b).step_by(s) {
        r.push(i);
    }
}
fn sum_signed(a: i32, b: i32, r: &mut Vec<u64>) {
    for i in a..b {
        r.push(i as u64);
    }
}

pub fn range_loops(x: &[u64; 16]) -> Vec<u64> {
    let mut r = Vec::new();
    sum_range(ix(x[0]), ix(x[1]), &mut r);
    sum_incl(237 + ix(x[2]) as u8, 237 + ix(x[3]) as u8, &mut r);
    sum_rev(ix(x[4]) as u32, ix(x[5]) as u32, &mut r);
    sum_signed(ix(x[6]) as i32 - 9, ix(x[7]) as i32 - 9, &mut r);
    sum_step(u64::MAX - 19 + ix(x[8]) as u64 / 2, u64::MAX, ix(x[9]) % 7, &mut r);
    r
}

fn it_plain(a: &[u64], r: &mut Vec<u64>) {
    for v in a.iter() {
        r.push(*v);
    }
}
fn it_ref(a: &[u64], r: &mut Vec<u64>) {
    for v in a {
        r.push(*v);
    }
}
fn it_zip(a: &[u64], b: &[u64], r: &mut Vec<u64>) {
    for (u, v) in a.iter().zip(b.iter()) {
        r.push(*u ^ *v);
    }
}
fn it_enum(a: &[u64], r: &mut Vec<u64>) {
    for (i, v) in a.iter().enumerate() {
        r.push(*v ^ i as u64);
    }
}
fn it_chunks(a: &[u64], n: usize, r: &mut Vec<u64>) {
    for c in a.chunks_exact(n) {
        r.push(c[0] ^ c[n - 1]);
    }
}
fn it_take(a: &[u64], n: usize, r: &mut Vec<u64>) {
    for v in a.iter().take(n) {
        r.push(*v);
    }
}
fn it_into(a: Vec<u64>, r: &mut Vec<u64>) {
    for v in a {
        r.push(v);
    }
}
fn it_mut(a: &mut [u64]) {
    for v in a.iter_mut() {
        *v = v.wrapping_mul(3);
    }
}
fn it_mut_break(a: &mut [u64], stop: u64) {
    for v in a.iter_mut() {
        if *v % 4 == stop {
            break;
        }
        *v = 0;
    }
}

pub fn iterators(x: &[u64; 16]) -> Vec<u64> {
    let mut r = Vec::new();
    let (a, b) = (&x[..ix(x[0]) % 17], &x[ix(x[1]) % 17..]);
    it_plain(a, &mut r);
    it_ref(b, &mut r);
    it_zip(a, b, &mut r);
    it_enum(b, &mut r);
    it_take(a, ix(x[2]), &mut r);
    it_into(b.to_vec(), &mut r);
    it_chunks(a, ix(x[3]) % 6, &mut r);
    r
}

pub fn iterators_mut(x: &[u64; 16]) -> Vec<u64> {
    let mut v = *x;
    it_mut(&mut v[ix(x[0]) % 17..]);
    it_mut_break(&mut v, x[1] % 5);
    v.to_vec()
}

fn find(a: &mut [u64], m: u64) -> Option<u64> {
    let mut i = 0;
    while i < a.len() {
        if a[i] % 5 == m {
            return Some(a[i]);
        }
        a[i] ^= 1;
        i += 1;
    }
    None
}

fn skip(a: &mut [u64], m: u64) -> u64 {
    let mut n = 0;
    for i in 0..a.len() {
        if a[i] % 3 == m {
            continue;
        }
        if a[i] % 7 == m {
            break;
        }
        a[i] = n;
        n += 1;
    }
    n
}

fn forever(a: &[u64]) -> usize {
    let mut i = 0;
    loop {
        if i == a.len() || a[i] % 6 == 1 {
            break i;
        }
        i += 1;
    }
}

fn inner(a: &mut [u64]) -> u64 {
    let mut t = 0u64;
    for i in 0..4 {
        for j in 0..4 {
            t = t.wrapping_add(a[4 * i + j]);
            a[4 * j + i] = t;
        }
    }
    t
}

pub fn jumps(x: &[u64; 16]) -> Vec<u64> {
    let mut v = *x;
    let mut r = Vec::new();
    opt(find(&mut v, x[0] % 7), &mut r);
    r.push(skip(&mut v, x[1] % 4));
    r.push(forever(&v) as u64);
    r.push(inner(&mut v));
    r.extend_from_slice(&v);
    r
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum E {
    A = 3,
    B = 9,
    C,
}

#[derive(Clone, PartialEq)]
pub enum T {
    N,
    P(u64, u8),
    S { a: [u64; 2] },
}

fn check(x: u64) -> Result<u64, E> {
    match x % 5 {
        0 => Err(E::A),
        1 | 2 => Ok(x),
        3 => Err(E::B),
        _ => Err(E::C),
    }
}

fn chain(a: u64, b: u64, log: &mut Vec<u64>) -> Result<u64, E> {
    log.push(1);
    let u = check(a)?;
    log.push(2);
    let v = check(b)?;
    log.push(3);
    Ok(u ^ v)
}

fn tag(x: u64) -> T {
    if x % 3 == 0 { T::N } else if x % 3 == 1 { T::P(x % 4, x as u8 % 2) } else { T::S { a: [x % 2, 1] } }
}

fn unit_option(x: u64) -> Option<()> {
    if x % 2 == 0 { None } else { Some(()) }
}

pub fn enums(x: &[u64; 16]) -> Vec<u64> {
    let mut r = Vec::new();
    match chain(x[0], x[1], &mut r) {
        Ok(v) => r.push(v),
        Err(e) => {
            r.push(e as u64);
            r.push((e == E::B) as u64);
            r.push((e != E::C) as u64)
        }
    }
    let (s, t) = (tag(x[2]), tag(x[3]));
    r.push((s == t) as u64);
    match s.clone() {
        T::N => r.push(0),
        T::P(a, b) => r.push(a + b as u64),
        T::S { a } => r.push(a[0]),
    }
    r.push(unit_option(x[4]).is_some() as u64);
    r.push(unit_option(x[5]).is_none() as u64);
    r.push(check(x[6]).is_ok() as u64);
    let mut o = if x[7] % 2 == 0 { Some(x[8]) } else { None };
    r.push(o.take().unwrap_or(5));
    opt(o, &mut r);
    r.push(Some(x[9]).ok_or(E::A).unwrap());
    r
}

pub fn panics(x: &[u64; 16]) -> Vec<u64> {
    assert!(x[0] % 8 != 0);
    let a = check(x[1] % 3).unwrap();
    let b = if x[2] % 8 == 0 { None } else { Some(x[2]) }.unwrap();
    let c = if x[3] % 8 == 0 { None } else { Some(x[3]) }.expect("c");
    if x[4] % 8 == 0 {
        panic!();
    }
    if x[5] % 8 == 0 {
        unreachable!();
    }
    [a, b, c].to_vec()
}

pub struct Ctr<const N: usize> {
    s: [u64; N],
    i: usize,
}

pub trait Src {
    const STEP: u64;
    fn next(&mut self) -> u64;
    fn two(&mut self) -> u64 {
        let a = self.next();
        a.wrapping_sub(self.next())
    }
}

impl<const N: usize> Src for Ctr<N> {
    const STEP: u64 = 5;
    fn next(&mut self) -> u64 {
        let v = self.s[self.i];
        self.s[self.i] = v.wrapping_add(Self::STEP);
        self.i = (self.i + 1) % N;
        v
    }
}

fn draw<S: Src>(s: &mut S, out: &mut [u64]) {
    for i in 0..out.len() {
        out[i] = s.two() ^ S::STEP;
    }
}

const fn table() -> [u64; 8] {
    let mut t = [1u64; 8];
    let mut i = 1;
    while i < 8 {
        t[i] = t[i - 1] * 3;
        i += 1;
    }
    t
}
const TABLE: [u64; 8] = table();

pub fn traits_and_order(x: &[u64; 16]) -> Vec<u64> {
    let mut c = Ctr::<3> { s: [x[0], x[1], x[2]], i: 0 };
    let mut o = [0u64; 5];
    draw(&mut c, &mut o);
    let t = [c.next(), c.next(), c.next() ^ c.next().rotate_left(1)];
    let (mut a, mut b) = (x[3], x[4]);
    core::mem::swap(&mut a, &mut b);
    let old = core::mem::replace(&mut a, 7);
    let mut v = *x;
    let mut i = 0;
    v[i] = {
        i += 1;
        i as u64
    };
    let copy = v;
    v[5] = 0;
    let mut r = o.to_vec();
    r.extend_from_slice(&t);
    r.extend_from_slice(&[a, b, old, v[0], v[1], copy[5], TABLE[ix(x[5]) % 8]]);
    r
}

pub fn control_insert(x: &[u64; 16]) -> Vec<u64> {
    let mut v = x.to_vec();
    v.insert(2, 5);
    v
}

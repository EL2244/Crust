// One probe for each model of slices, arrays, vectors, options and results.
pub fn slice_len(s: &[u64]) -> usize { s.len() }
pub fn slice_is_empty(s: &[u64]) -> bool { s.is_empty() }
pub fn slice_index(s: &[u64], i: Ix) -> u64 { s[i] }
pub fn slice_update(s: &mut [u64], i: Ix, x: u64) { s[i] = x }
pub fn slice_index_mut(s: &mut [u64], i: Ix, x: u64) -> u64 { let r = &mut s[i]; set(r, x) }
pub fn slice_range(s: &[u64], i: Ix, j: Ix) -> &[u64] { &s[i..j] }
pub fn slice_range_to(s: &[u64], j: Ix) -> &[u64] { &s[..j] }
pub fn slice_range_from(s: &[u64], i: Ix) -> &[u64] { &s[i..] }
pub fn slice_range_full(s: &[u64]) -> &[u64] { &s[..] }
pub fn slice_range_inclusive(s: &[u64], i: Ix, j: Ix) -> &[u64] { &s[i..=j] }
pub fn slice_range_mut(s: &mut [u64], i: Ix, j: Ix) { mark(&mut s[i..j]) }
pub fn slice_range_to_mut(s: &mut [u64], j: Ix) { mark(&mut s[..j]) }
pub fn slice_range_from_mut(s: &mut [u64], i: Ix) { mark(&mut s[i..]) }
pub fn slice_range_full_mut(s: &mut [u64]) { mark(&mut s[..]) }
pub fn slice_get(s: &[u64], i: Ix) -> Option<&u64> { s.get(i) }
pub fn slice_get_range(s: &[u64], i: Ix, j: Ix) -> Option<&[u64]> { s.get(i..j) }
pub fn slice_get_to(s: &[u64], j: Ix) -> Option<&[u64]> { s.get(..j) }
pub fn slice_get_from(s: &[u64], i: Ix) -> Option<&[u64]> { s.get(i..) }
pub fn slice_first(s: &[u64]) -> Option<&u64> { s.first() }
pub fn slice_last(s: &[u64]) -> Option<&u64> { s.last() }
pub fn slice_split_at(s: &[u64], i: Ix) -> (&[u64], &[u64]) { s.split_at(i) }
pub fn slice_split_at_checked(s: &[u64], i: Ix) -> Option<(&[u64], &[u64])> { s.split_at_checked(i) }
pub fn slice_split_first(s: &[u64]) -> Option<(&u64, &[u64])> { s.split_first() }
pub fn slice_split_at_mut(s: &mut [u64], i: Ix) { let (a, b) = s.split_at_mut(i); mark(b); mark(b); mark(a) }
pub fn slice_swap(s: &mut [u64], i: Ix, j: Ix) { s.swap(i, j) }
pub fn slice_fill(s: &mut [u64], x: u64) { s.fill(x) }
pub fn slice_reverse(s: &mut [u64]) { s.reverse() }
pub fn slice_copy_from_slice(s: &mut [u64], t: &[u64]) { s.copy_from_slice(t) }
pub fn slice_clone_from_slice(s: &mut [u64], t: &[u64]) { s.clone_from_slice(t) }
pub fn slice_contains(s: &[u64], x: u64) -> bool { s.contains(&x) }
pub fn slice_starts_with(s: &[u64], t: &[u64]) -> bool { s.starts_with(t) }
pub fn slice_eq(s: &[u64], t: &[u64]) -> bool { s == t }
pub fn slice_ne(s: &[u64], t: &[u64]) -> bool { s != t }
pub fn slice_eq_deref(s: &[u64], t: &[u64]) -> bool { *s == *t }
pub fn slice_to_vec(s: &[u64]) -> Vec<u64> { s.to_vec() }
pub fn slice_vec_from(s: &[u64]) -> Vec<u64> { Vec::from(s) }
pub fn slice_try_array(s: &[u64]) -> Option<[u64; 3]> { match s.try_into() { Ok(a) => Some(a), Err(_) => None } }
pub fn slice_try_ref(s: &[u64]) -> Option<&[u64; 2]> { match s.try_into() { Ok(a) => Some(a), Err(_) => None } }
pub fn slice_try_unwrap(s: &[u64]) -> [u64; 2] { s.try_into().unwrap() }
pub fn slice_pattern(s: &[u64]) -> u64 { match s { [] => 0, [a] => *a, [a, b] => *a ^ *b, _ => 3 } }
pub fn bytes_to_vec(s: &[u8]) -> Vec<u8> { s.to_vec() }
pub fn bytes_literal(i: Ix) -> u8 { b"probe \xff\0"[i] }
pub fn bytes_eq(s: &[u8], t: &[u8]) -> bool { s == t }
pub fn str_bytes() -> Vec<u8> { "prob\u{e9}".as_bytes().to_vec() }

pub fn array_index(a: [u64; 5], i: Ix) -> u64 { a[i] }
pub fn array_update(mut a: [u64; 5], i: Ix, x: u64) -> [u64; 5] { a[i] = x; a }
pub fn array_index_mut(a: &mut [u64; 5], i: Ix, x: u64) -> u64 { set(&mut a[i], x) }
pub fn array_range(a: &[u64; 5], i: Ix, j: Ix) -> &[u64] { &a[i..j] }
pub fn array_range_to(a: &[u64; 5], j: Ix) -> &[u64] { &a[..j] }
pub fn array_range_from(a: &[u64; 5], i: Ix) -> &[u64] { &a[i..] }
pub fn array_range_full(a: &[u64; 5]) -> &[u64] { &a[..] }
pub fn array_range_mut(a: &mut [u64; 5], i: Ix, j: Ix) { mark(&mut a[i..j]) }
pub fn array_range_to_mut(a: &mut [u64; 5], j: Ix) { mark(&mut a[..j]) }
pub fn array_range_from_mut(a: &mut [u64; 5], i: Ix) { mark(&mut a[i..]) }
pub fn array_range_full_mut(a: &mut [u64; 5]) { mark(&mut a[..]) }
pub fn array_unsize(a: &[u64; 5]) -> &[u64] { a }
pub fn array_unsize_mut(a: &mut [u64; 5]) { mark(a) }
pub fn array_as_slice(a: &[u64; 5]) -> &[u64] { a.as_slice() }
pub fn array_as_mut_slice(a: &mut [u64; 5]) { mark(a.as_mut_slice()) }
pub fn array_len(a: &[u64; 5]) -> usize { a.len() }
pub fn array_make(x: u64, y: u64) -> [u64; 3] { [x, y, x] }
pub fn array_repeat(x: u64) -> [u64; 4] { [x; 4] }
pub fn array_empty() -> [u64; 0] { [] }
pub fn array_clone(a: &[u64; 5]) -> [u64; 5] { a.clone() }
pub fn array_eq(a: [u64; 2], b: [u64; 2]) -> bool { a == b }
pub fn array_ne(a: [u64; 2], b: [u64; 2]) -> bool { a != b }
pub fn array_eq_slice(a: [u64; 2], s: &[u64]) -> bool { a == *s }
pub fn slice_eq_array(a: [u64; 2], s: &[u64]) -> bool { *s == a }
pub fn array_default() -> [u64; 3] { Default::default() }
pub fn array_pattern(a: [u64; 2]) -> (u64, u64) { let [x, y] = a; (y, x) }
pub fn array_iter(a: &[u64; 5]) -> Vec<u64> { let mut r = Vec::new(); for x in a { r.push(*x) } r }
pub fn array_into_iter(a: [u64; 5]) -> Vec<u64> { let mut r = Vec::new(); for x in a { r.push(x) } r }

pub fn vec_new() -> Vec<u64> { Vec::new() }
pub fn vec_with_capacity(n: Sz<usize>) -> Vec<u64> { Vec::with_capacity(n) }
pub fn vec_default() -> Vec<u64> { Vec::default() }
pub fn vec_len(v: &Vec<u64>) -> usize { v.len() }
pub fn vec_is_empty(v: &Vec<u64>) -> bool { v.is_empty() }
pub fn vec_push(v: &mut Vec<u64>, x: u64) { v.push(x) }
pub fn vec_pop(v: &mut Vec<u64>) -> Option<u64> { v.pop() }
pub fn vec_clear(v: &mut Vec<u64>) { v.clear() }
pub fn vec_truncate(v: &mut Vec<u64>, n: Ix) { v.truncate(n) }
pub fn vec_remove(v: &mut Vec<u64>, i: Ix) -> u64 { v.remove(i) }
pub fn vec_append(v: &mut Vec<u64>, w: &mut Vec<u64>) { v.append(w) }
pub fn vec_reserve(v: &mut Vec<u64>, n: Sz<usize>) { v.reserve(n) }
pub fn control_vec_insert(v: &mut Vec<u64>, i: Ix, x: u64) { v.insert(i, x) }
pub fn vec_resize(v: &mut Vec<u64>, n: Sz<usize>, x: u64) { v.resize(n, x) }
pub fn vec_extend_from_slice(v: &mut Vec<u64>, s: &[u64]) { v.extend_from_slice(s) }
pub fn vec_from_elem(x: u64, n: Sz<usize>) -> Vec<u64> { alloc::vec![x; n] }
pub fn vec_macro(x: u64, y: u64) -> Vec<u64> { alloc::vec![x, y] }
pub fn vec_from_array(a: [u64; 2]) -> Vec<u64> { Vec::from(a) }
pub fn vec_clone(v: &Vec<u64>) -> Vec<u64> { v.clone() }
pub fn vec_eq(v: &Vec<u64>, w: &Vec<u64>) -> bool { *v == *w }
pub fn vec_ne(v: &Vec<u64>, w: &Vec<u64>) -> bool { *v != *w }
pub fn vec_index(v: &Vec<u64>, i: Ix) -> u64 { v[i] }
pub fn vec_update(v: &mut Vec<u64>, i: Ix, x: u64) { v[i] = x }
pub fn vec_index_mut(v: &mut Vec<u64>, i: Ix, x: u64) -> u64 { set(&mut v[i], x) }
pub fn vec_range(v: &Vec<u64>, i: Ix, j: Ix) -> &[u64] { &v[i..j] }
pub fn vec_range_to(v: &Vec<u64>, j: Ix) -> &[u64] { &v[..j] }
pub fn vec_range_from(v: &Vec<u64>, i: Ix) -> &[u64] { &v[i..] }
pub fn vec_range_full(v: &Vec<u64>) -> &[u64] { &v[..] }
pub fn vec_range_mut(v: &mut Vec<u64>, i: Ix, j: Ix) { mark(&mut v[i..j]) }
pub fn vec_range_to_mut(v: &mut Vec<u64>, j: Ix) { mark(&mut v[..j]) }
pub fn vec_range_from_mut(v: &mut Vec<u64>, i: Ix) { mark(&mut v[i..]) }
pub fn vec_range_full_mut(v: &mut Vec<u64>) { mark(&mut v[..]) }
pub fn vec_deref(v: &Vec<u64>) -> &[u64] { v }
pub fn vec_deref_mut(v: &mut Vec<u64>) { mark(v) }
pub fn vec_as_slice(v: &Vec<u64>) -> &[u64] { v.as_slice() }
pub fn vec_as_mut_slice(v: &mut Vec<u64>) { mark(v.as_mut_slice()) }
pub fn vec_iter(v: &Vec<u64>) -> Vec<u64> { let mut r = Vec::new(); for x in v { r.push(*x) } r }
pub fn vec_of_vec(v: &Vec<u64>, n: Sz<usize>, i: Ix) -> Vec<Vec<u64>> { let mut r = alloc::vec![v.clone(); n]; r[i].push(1); r.clone() }
pub fn vec_of_array(a: [u64; 2], n: Sz<usize>, i: Ix) -> Vec<[u64; 2]> { let mut r = alloc::vec![a; n]; r[i][1] = 1; r.resize(4, a); r }
pub fn vec_of_struct(x: u64, n: Sz<usize>) -> Vec<u64> {
    let v = alloc::vec![P { x, y: alloc::vec![x; 2] }; n].clone();
    let mut r = Vec::new();
    let mut i = 0;
    while i < v.len() {
        r.push(v[i].x);
        r.extend_from_slice(&v[i].y);
        i += 1;
    }
    r
}
pub fn struct_eq(x: u64, y: &Vec<u64>, z: u64, w: &Vec<u64>) -> (bool, bool) {
    let (a, b) = (P { x, y: y.clone() }, P { x: z, y: w.clone() });
    (a == b, a != b)
}
pub fn copy_struct(x: u64) -> (u64, u64) { let a = [Q { x }; 2]; let mut b = [Q { x: 1 }; 2]; b.copy_from_slice(&a); (b[1].x, eq(&a[0], &b[0]) as u64) }

pub fn option_is_some(o: Option<u64>) -> bool { o.is_some() }
pub fn option_is_none(o: Option<u64>) -> bool { o.is_none() }
pub fn option_unwrap(o: Option<u64>) -> u64 { o.unwrap() }
pub fn option_expect(o: Option<u64>) -> u64 { o.expect("x") }
pub fn option_unwrap_or(o: Option<u64>, x: u64) -> u64 { o.unwrap_or(x) }
pub fn option_take(o: &mut Option<u64>) -> Option<u64> { o.take() }
pub fn option_ok_or(o: Option<u64>, e: u8) -> Result<u64, u8> { o.ok_or(e) }
pub fn option_question(o: Option<u64>) -> Option<u64> { Some(o? ^ 1) }
pub fn option_eq(o: Option<u64>, p: Option<u64>) -> (bool, bool) { (o == p, o != p) }
pub fn option_clone(o: &Option<u64>) -> Option<u64> { o.clone() }
pub fn option_copied(s: &[u64], i: Ix) -> Option<u64> { s.get(i).copied() }
pub fn option_map(o: Option<u64>) -> Option<u64> { o.map(|x| x ^ 1) }
pub fn option_as_ref(o: &Option<u64>) -> Option<&u64> { o.as_ref() }
pub fn option_unit(b: bool) -> Option<()> { if b { None } else { Some(()) } }
pub fn result_is_ok(r: Result<u64, u8>) -> bool { r.is_ok() }
pub fn result_is_err(r: Result<u64, u8>) -> bool { r.is_err() }
pub fn result_unwrap(r: Result<u64, u8>) -> u64 { r.unwrap() }
pub fn result_expect(r: Result<u64, u8>) -> u64 { r.expect("x") }
pub fn result_unwrap_or(r: Result<u64, u8>, x: u64) -> u64 { r.unwrap_or(x) }
pub fn result_ok(r: Result<u64, u8>) -> Option<u64> { r.ok() }
pub fn result_question(r: Result<u64, u8>) -> Result<u64, u8> { Ok(r? ^ 1) }
pub fn result_question_from(r: Result<u64, u8>) -> Result<u64, u32> { Ok(r? ^ 1) }
pub fn result_map_err(r: Result<u64, u8>) -> Result<u64, u8> { r.map_err(|e| e ^ 1) }
pub fn result_eq(r: Result<u64, u8>, s: Result<u64, u8>) -> bool { r == s }
pub fn mem_swap(a: &mut u64, b: &mut u64) { core::mem::swap(a, b) }
pub fn mem_replace(a: &mut u64, b: u64) -> u64 { core::mem::replace(a, b) }
pub fn mem_take(a: &mut Vec<u64>) -> Vec<u64> { core::mem::take(a) }
pub fn tuple_eq(a: u64, b: u8, c: u64, d: u8) -> bool { (a, b) == (c, d) }
pub fn asserts(a: u8, b: u8) { assert!(a < b) }
pub fn asserts_eq(a: u8, b: u8) { assert_eq!(a, b) }
pub fn panics(a: u8) -> u8 { match a { 0 => panic!(), 1 => panic!("x"), 2 => unreachable!(), 3 => todo!(), _ => a } }
pub fn vec_of_tuple(a: u64, b: u8, n: Sz<usize>) -> Vec<(u64, u8)> { alloc::vec![(a, b); n] }
pub fn trait_ne(a: u64, b: u64) -> bool { ne(&Q { x: a }, &Q { x: b }) }
pub fn table(i: u8) -> u8 { TABLE[i as usize] }
pub fn recursion(n: Sz<u64>) -> u64 { if n == 0 { 1 } else { 3 * recursion(n - 1) + 1 } }

// The order of evaluation, and places that are named but not read.
pub fn order_unused_index(x: &[u32], i: Ix) -> u32 { let _ = x[i]; 1 }
pub fn order_unused_array_index(x: &[u32; 4], i: Ix) -> u32 { let _ = x[i]; 1 }
pub fn order_unused_match(x: &[u32], i: Ix) -> u32 { match x[i] { _ => 1 } }
pub fn order_unused_borrow(x: &[u32], i: Ix) -> u32 { let _r = &x[i]; 1 }
pub fn order_unused_arithmetic(x: u32, y: Sh<u32>) -> u32 { let _ = x / y; let _ = x + y; let _ = x << y; 1 }
pub fn order_assign_order(x: &mut [u32], mut i: Ix) -> usize { x[i] = { i += 1; 7 }; i }
pub fn order_compound_order(x: &mut [u32; 4], mut i: Ix) -> usize { x[{ i += 1; i }] += { i += 1; i as u32 }; i }
pub fn order_row_len(x: &[[u32; 2]; 3], i: Ix) -> usize { x[i].len() }
pub fn order_unused_nested(x: &[[u32; 2]], i: Ix, j: Ix) -> u32 { let _ = x[i][j]; 2 }
pub fn order_push_len(x: &mut Vec<usize>) { x.push(x.len()); }
pub fn order_unused_borrow_mut(x: &mut [u32], i: Ix) -> u32 { let _r = &mut x[i]; 1 }
pub fn order_unused_tuple(x: &[(u32, u32)], i: Ix) -> u32 { let (_, _) = x[i]; 1 }
pub fn order_empty_rows(x: &[[u32; 0]], i: Ix) -> [u32; 0] { x[i] }
pub fn order_units(x: &[()], i: Ix) { x[i] }
pub fn order_index_order(x: &mut [[u32; 2]; 2], mut i: Ix) -> u32 { x[i][{ i = 5; 0 }] }
pub fn order_unused_neg(x: i32) -> i32 { let _ = -x; 0 }
pub fn order_self_assign(x: &mut [u32], i: Ix) { x[i] = x[i]; }
pub fn order_loop_returns(x: &[u32], i: Ix) -> u32 { let y = x[i]; let _ = y; loop { if i > 3 { return 1; } if i > 1 { break; } return 3; } 2 }

#[derive(Clone, PartialEq)]
pub struct P { x: u64, y: Vec<u64> }
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Q { x: u64 }
fn eq<T: Eq>(a: &T, b: &T) -> bool { *a == *b }
fn ne<T: PartialEq>(a: &T, b: &T) -> bool { a.ne(b) }
const TABLE: [u8; 70] = [0, 37, 74, 111, 148, 185, 222, 8, 45, 82, 119, 156, 193, 230, 16, 53, 90, 127, 164, 201, 238, 24, 61, 98, 135, 172, 209, 246, 32, 69, 106, 143, 180, 217, 3, 40, 77, 114, 151, 188, 225, 11, 48, 85, 122, 159, 196, 233, 19, 56, 93, 130, 167, 204, 241, 27, 64, 101, 138, 175, 212, 249, 35, 72, 109, 146, 183, 220, 6, 43];
fn set(r: &mut u64, x: u64) -> u64 { let old = *r; *r = x; old }
fn mark(s: &mut [u64]) {
    let mut i = 0;
    while i < s.len() {
        s[i] = s[i].wrapping_mul(3) ^ (i as u64);
        i += 1;
    }
}
pub fn copy_arrays(x: u64, y: u64) -> (u64, u64) { let a = [[x, y]; 3]; let mut b = [[1u64; 2]; 3]; b[..(y % 4) as usize].copy_from_slice(&a[..(x % 4) as usize]); (b[1][0], b[2][1]) }

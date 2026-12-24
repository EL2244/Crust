//! Tests of second.py: it must refuse no_*, and its translation of yes_* must give rustc's value. Helpers come before their callers.
#![allow(warnings)]
fn bump(x: &mut u32) -> u32 { *x += 1; *x }
fn both(x: &mut u32, y: &mut u32) { *x += 10; *y += 20; }
fn put(s: &mut [u32], v: u32) { s[0] = v; }
fn first(s: &[u32], lim: u32) -> Option<usize> { let mut i = 0; while i < s.len() { if s[i] > lim { return Some(i); } i += 1; } None }
fn half(x: u32) -> Result<u32, u8> { if x % 2 == 0 { Ok(x / 2) } else { Err(7) } }
fn quarter(x: u32) -> Result<u32, u8> { let y = half(x)?; half(y) }

pub fn yes_order() -> u32 { let mut x = 1; let y = x + bump(&mut x) * 10; y * 100 + x }
pub fn yes_assign_order() -> u32 { let mut a = [0, 0, 0]; let mut i = 0; a[1] = bump(&mut i); a[1] += bump(&mut i); a[1] * 10 + i }
pub fn yes_fields() -> u32 { let mut t = (1, 2); both(&mut t.1, &mut t.0); t.0 * 100 + t.1 }
pub fn yes_two_loans() -> u32 { let mut t = (1, 2); let r = &mut t.0; let s = &mut t.1; *s += 5; *r += 3; t.0 * 100 + t.1 }
pub fn yes_reborrow() -> u32 { let mut x = 1; let r = &mut x; let s = &mut *r; *s += 1; *r *= 5; x }
pub fn yes_nested() -> u32 { let mut a = [[1, 2], [3, 4]]; a[1][0] += a[0][1]; put(&mut a[0], 9); a[0][0] * 100 + a[1][0] }
pub fn yes_range() -> u32 { let mut a = [1, 2, 3, 4]; let s = &mut a[1..3]; s[1] = 7; put(s, 8); a[1] * 10 + a[2] }
pub fn yes_split() -> u32 { let mut a = vec![1u32; 4]; let (x, y) = a.split_at_mut(1); both(&mut y[2], &mut x[0]); a[0] * 100 + a[3] }
pub fn yes_two_phase() -> u32 { let mut v = vec![5u32; 2]; v.push(v.len() as u32); v[2] }
pub fn yes_loop_loan() -> u32 { let mut x = 0; let r = &mut x; let mut i = 0; while i < 3 { *r += i; i += 1; } x }
pub fn yes_return() -> u32 { match first(&[1, 5, 9], 4) { Some(i) => i as u32, None => 99 } }
pub fn yes_break() -> u32 { let mut i = 0; let mut s = 0; loop { i += 1; if i == 2 { continue; } if i > 4 { break; } s += i; } s * 10 + i }
pub fn yes_short() -> u32 { let mut x = 0; let b = bump(&mut x) > 5 && bump(&mut x) > 0; let c = bump(&mut x) > 0 || bump(&mut x) > 0; x * 4 + b as u32 * 2 + c as u32 }
pub fn yes_shadow() -> u32 { let x = 2; let y = { let x = x * 2; x }; x + y * 10 }
pub fn yes_match() -> u32 { match (Some(3u32), 2u8) { (None, _) => 0, (Some(_), 1) => 1, (Some(x), 2 | 3) => x + 10, _ => 4 } }
pub fn yes_ref_mut() -> u32 { let mut o = Some((1u32, 2u32)); match &mut o { Some(p) => p.1 += 5, None => {} } match o { Some((a, b)) => a * 10 + b, None => 0 } }
pub fn yes_try() -> u32 { let Ok(a) = quarter(12) else { return 0 }; let Err(e) = quarter(6) else { return 1 }; a * 10 + e as u32 }
pub fn yes_cast() -> u32 { let x = -3i8; (x as u32 >> 28) + (x as u8 as u32) + ((200u8 as i8) as i32 + 100) as u32 + ((-16i32 >> 2) + 8) as u32 }
pub fn yes_late() -> u32 { let x; let y; if yes_cast() > 0 { x = 1; y = 2; } else { x = 3; y = 4; } x * 10 + y }
pub fn yes_panic() -> u32 { let a = [1u32, 2]; a[yes_late() as usize] }
pub fn yes_overflow() -> u32 { yes_late() - 13 }

pub fn no_element_loans() -> u32 { let mut a = [(0, 0)]; let r = &mut a[0].0; let s = &mut a[0].1; *r = 1; *s = 2; a[0].0 }
pub fn no_other_element() -> u32 { let mut a = [(0, 0), (0, 0)]; let r = &mut a[0].0; a[1].1 = 3; *r = 7; a[0].0 }
pub fn no_chain(c: bool) -> u32 { let mut x = 0; let r = &mut x; let s = &mut *r; if c { *s = 1; x += 1 } else { *s = 2; x += 1 } x }
pub fn no_return(c: bool) -> u32 { let mut x = 0; let r = &mut x; let y; if c { x = 9; return x } else { y = *r } *r = y + 5; x }
pub fn no_guard() -> u32 { let mut x = 1; match x { _ if { x = 5; false } => 0, y => y } }
pub fn no_index() -> u32 { let mut a = [[1]]; a[0][{ a[0][0] = 5; 0 }] }
pub fn no_reassign() -> u32 { let (mut a, mut b) = (1, 2); let mut r = &mut a; r = &mut b; *r = 5; a + b }
pub fn no_branch(c: bool) -> u32 { let (mut a, mut b) = (1, 2); let r = if c { &mut a } else { &mut b }; *r = 5; a }
pub fn no_closure() -> u32 { let f = |x: u32| x; f(1) }

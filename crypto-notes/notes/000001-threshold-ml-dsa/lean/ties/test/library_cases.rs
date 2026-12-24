//! Prints what Rust gives for calls whose models lie in Aeneas's library and that no case of model-test makes. See library-run.sh.
use std::cmp::Ordering;
use std::hint::black_box;

fn one<T: ToString>(x: T) -> Vec<String> {
    vec![x.to_string()]
}
fn opt<T: ToString>(x: Option<T>) -> Vec<String> {
    vec![x.map_or("none".into(), |x| x.to_string())]
}
fn two<T: ToString>(x: (T, bool)) -> Vec<String> {
    vec![x.0.to_string(), x.1.to_string()]
}
fn all(x: &[u8]) -> Vec<String> {
    x.iter().map(|b| b.to_string()).collect()
}
fn list(a: u128, b: u128) -> Vec<u8> {
    a.to_le_bytes()[..(b % 6) as usize].to_vec()
}
fn eq<T: PartialEq>(x: T, y: T) -> Vec<String> {
    vec![x.eq(&y).to_string(), x.ne(&y).to_string()]
}
fn ord<T: Ord + Copy + ToString>(x: T, y: T, z: T) -> Vec<String> {
    let order = |o: Ordering| (o as i8).to_string();
    let tests = [x < y, x <= y, x > y, x >= y].map(|b| b.to_string());
    let values = [x.max(y), x.min(y), x.clamp(y.min(z), y.max(z))].map(|v| v.to_string());
    [vec![order(x.cmp(&y)), order(x.partial_cmp(&y).unwrap())], tests.to_vec(), values.to_vec()].concat()
}

type Case = (&'static str, fn(u128, u128, u128) -> Vec<String>);
#[allow(unused_variables)]
const CASES: &[Case] = &[
    ("checked_add_i64", |a, b, c| opt((a as i64).checked_add(b as i64))),
    ("checked_mul_i64", |a, b, c| opt((a as i64).checked_mul(b as i64))),
    ("checked_add_u32", |a, b, c| opt((a as u32).checked_add(b as u32))),
    ("checked_add_usize", |a, b, c| opt((a as usize).checked_add(b as usize))),
    ("checked_mul_usize", |a, b, c| opt((a as usize).checked_mul(b as usize))),
    ("wrapping_add_isize", |a, b, c| one((a as isize).wrapping_add(b as isize))),
    ("wrapping_add_u8", |a, b, c| one((a as u8).wrapping_add(b as u8))),
    ("wrapping_add_usize", |a, b, c| one((a as usize).wrapping_add(b as usize))),
    ("wrapping_add_i8", |a, b, c| one((a as i8).wrapping_add(b as i8))),
    ("wrapping_sub_i8", |a, b, c| one((a as i8).wrapping_sub(b as i8))),
    ("wrapping_shl_i32", |a, b, c| one((a as i32).wrapping_shl(b as u32))),
    ("shared_add_usize", |a, b, c| one(&(a as usize) + b as usize)),
    ("overflowing_add_u128", |a, b, c| two(a.overflowing_add(b))),
    ("overflowing_sub_u128", |a, b, c| two(a.overflowing_sub(b))),
    ("overflowing_add_u64", |a, b, c| two((a as u64).overflowing_add(b as u64))),
    ("overflowing_sub_u64", |a, b, c| two((a as u64).overflowing_sub(b as u64))),
    ("saturating_sub_u32", |a, b, c| one((a as u32).saturating_sub(b as u32))),
    ("saturating_add_usize", |a, b, c| one((a as usize).saturating_add(b as usize))),
    ("leading_zeros_i128", |a, b, c| one((a as i128).leading_zeros())),
    ("leading_zeros_usize", |a, b, c| one((a as usize).leading_zeros())),
    ("is_power_of_two", |a, b, c| one((a as usize).is_power_of_two())),
    ("is_multiple_of_u16", |a, b, c| one((a as u16).is_multiple_of(b as u16 % 9))),
    ("is_multiple_of_u32", |a, b, c| one((a as u32).is_multiple_of(b as u32 % 9))),
    ("to_be_bytes_u16", |a, b, c| all(&(a as u16).to_be_bytes())),
    ("to_be_bytes_u32", |a, b, c| all(&(a as u32).to_be_bytes())),
    ("from_be_bytes_u32", |a, b, c| one(u32::from_be_bytes((a as u32).to_le_bytes()))),
    ("from_be_bytes_u64", |a, b, c| one(u64::from_be_bytes((a as u64).to_le_bytes()))),
    ("to_be_bytes_u128", |a, b, c| all(&a.to_be_bytes())),
    ("from_be_bytes_u128", |a, b, c| one(u128::from_be_bytes(a.to_le_bytes()))),
    ("from_be_bytes_u16", |a, b, c| one(u16::from_be_bytes((a as u16).to_le_bytes()))),
    ("clamp_usize", |a, b, c| one((a as usize).clamp(b as usize, c as usize))),
    ("cmp_isize", |a, b, c| one((a as isize).cmp(&(b as isize)) as i8)),
    ("cmp_u32", |a, b, c| one((a as u32).cmp(&(b as u32)) as i8)),
    ("cmp_u8", |a, b, c| one((a as u8).cmp(&(b as u8)) as i8)),
    ("ord_i128", |a, b, c| ord(a as i128, b as i128, c as i128)),
    ("ord_i64", |a, b, c| ord(a as i64, b as i64, c as i64)),
    ("ord_i16", |a, b, c| ord(a as i16, b as i16, c as i16)),
    ("ord_u16", |a, b, c| ord(a as u16, b as u16, c as u16)),
    ("eq_i32", |a, b, c| eq(a as i32, b as i32)),
    ("eq_i64", |a, b, c| eq(a as i64, b as i64)),
    ("eq_u128", |a, b, c| eq(a, b)),
    ("eq_u16", |a, b, c| eq(a as u16, b as u16)),
    ("eq_usize", |a, b, c| eq(a as usize, b as usize)),
    ("from_records", |a, b, c| vec![i64::from(a as i16).to_string(), u64::from(a as u16).to_string(), u64::from(a as u32).to_string(), u64::from(a as u8).to_string(), usize::from(a as u16).to_string(), usize::from(a as u8).to_string(), Into::<u64>::into(b as u32).to_string()]),
    ("from_calls", |a, b, c| vec![i128::from(a & 1 == 1).to_string(), i128::from(a as i32).to_string(), i128::from(a as i64).to_string(), i16::from(b & 1 == 1).to_string(), i32::from(a as i16).to_string(), i64::from(a as i32).to_string(), u128::from(a as u16).to_string()]),
    ("signed_shl_not", |a, b, c| vec![((a as i64) << (b as i32 % 70)).to_string(), (!(a as i32)).to_string()]),
    ("range_i64", |a, b, c| (a as i64..b as i64).take(4).map(|x| x.to_string()).collect()),
    ("range_i128", |a, b, c| (a as i128..b as i128).take(4).map(|x| x.to_string()).collect()),
    ("rev_usize", |a, b, c| (a as usize % 7..b as usize % 9).rev().map(|x| x.to_string()).collect()),
    ("rev_i32", |a, b, c| (0..(b % 9) as i32).rev().map(|x| x.to_string()).collect()),
    ("enumerate", |a, b, c| list(a, b).iter().enumerate().flat_map(|(k, x)| [k.to_string(), x.to_string()]).collect()),
    ("fill", |a, b, c| { let mut v = list(a, b); v.fill(c as u8); all(&v) }),
    ("index_mut", |a, b, c| { let mut v = list(a, b); let old = v[c as usize % 7]; v[c as usize % 7] = 77; v.push(old); all(&v) }),
    ("swap_unwrap", |a, b, c| { let (mut x, mut y) = (a as u8, b as u8); core::mem::swap(&mut x, &mut y); let z = if c & 1 == 1 { Some(x) } else { None }; vec![x.to_string(), y.to_string(), z.unwrap().to_string()] }),
    ("vec_from_array", |a, b, c| all(&Vec::from((a as u32).to_le_bytes()))),
    ("wrong_insert", |a, b, c| { let mut v = list(a, b); v.insert(0, 77); all(&v) }),
];

fn main() {
    let count: usize = std::env::args().nth(1).map_or(200, |n| n.parse().unwrap());
    std::panic::set_hook(Box::new(|_| {}));
    let mut edges = vec![0u128, 1, 2, 3, u128::MAX, u128::MAX - 1];
    for w in [7, 8, 15, 16, 31, 32, 63, 64, 127] {
        edges.extend([(1u128 << w) - 1, 1 << w, (1 << w) + 1]);
    }
    let mut state = 1u64;
    let mut word = move || {
        state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (state ^ (state >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    };
    let mut wide = move || ((word() as u128) << 64 | word() as u128) >> (word() % 128);
    for (name, f) in CASES {
        let mut inputs: Vec<_> = edges.iter().flat_map(|&a| edges.iter().map(move |&b| (a, b))).collect();
        inputs.extend((0..count).map(|_| (wide(), wide())));
        for (k, (a, b)) in inputs.into_iter().enumerate() {
            let c = if k % 2 == 0 { wide() } else { edges[k % edges.len()] };
            let got = std::panic::catch_unwind(|| f(black_box(a), black_box(b), black_box(c)));
            println!("{name} {a} {b} {c} : {}", got.map_or("panic".into(), |v| v.join(" ")));
        }
    }
}

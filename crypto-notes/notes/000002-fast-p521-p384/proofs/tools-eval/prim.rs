//! The constants that are not evaluated by their definitions.
use crate::{
    heap::*,
    num,
    term::{T::*, *},
};
use std::cmp::Ordering::*;
macro_rules! table { ($($k:ident $n:literal),*) => {
    #[allow(non_camel_case_types)] enum P { $($k),* }
    $(pub const $k: u8 = P::$k as u8;)*
    pub const NAMES: &[&str] = &[$($n),*];
} }
table!(ADD "Nat.add", SUB "Nat.sub", MUL "Nat.mul", DIV "Nat.div", MOD "Nat.mod", GCD "Nat.gcd", BEQ "Nat.beq", BLE "Nat.ble", LAND "Nat.land", LOR "Nat.lor",
    XOR "Nat.xor", SHL "Nat.shiftLeft", SHR "Nat.shiftRight", POW "Nat.pow",      // so far as in Lean's kernel
    IADD "Int.add", ISUB "Int.sub", IMUL "Int.mul", IDIV "Int.ediv", IMOD "Int.emod", IEQ "Int.decEq", ILE "Int.decLe", ILT "Int.decLt",
    BLT " a < b", LOW " a % 2^k", MIX "mixHash", LOG2 "Nat.log2", INEG "Int.neg", HASH "String.hash", BITS "System.Platform.numBits",
    OF_LIST " Array.mk", TO_LIST " Array.toList", SIZE "Array.size", GET "Array.getInternal", PUSH "Array.push", SET "Array.set", POP "Array.pop",
    REPLICATE "Array.replicate", APPEND "ByteArray.append", SEQ "String.decEq", SGET "String.Pos.Raw.get", SCUT "String.Pos.Raw.extract",
    WADD " (a + b) % 2^k", WMUL " (a * b) % 2^k", WSUB " (2^k - b + a) % 2^k",
    FADD "Float.add", FSUB "Float.sub", FMUL "Float.mul", FDIV "Float.div", FLT "Float.lt", FLE "Float.le", FABS "Float.abs", FNEG "Float.neg",
    FWORD "Float.toUInt64", OF_U64 "UInt64.toFloat", OF_I64 "Int64.toFloat", ROUND "Float.round", SCALE "Float.scaleB");
extern "C" {
    fn scalbn(x: f64, n: i32) -> f64;
}
pub fn find(n: &str) -> Option<u8> { NAMES.iter().position(|x| *x == n).map(|i| i as u8) }
pub fn compares(p: u8) -> bool { matches!(p, BEQ | BLE | BLT | IEQ | ILE | ILT) }
/// Does the primitive take over its argument i?  Others are lent.
pub fn takes(p: u8, i: usize) -> bool {
    match p {
        PUSH | POP => true,
        SET => i != 1,
        REPLICATE => i == 1,
        APPEND => i == 0,
        _ => false,
    }
}
fn index(v: V) -> usize {
    assert!(is_imm(v) && val(v) >= 0, "a number too large for an exponent or a size");
    val(v) as usize
}
#[inline]
fn truth(b: bool) -> V { imm(b as i64) }
/// String.hash and mixHash are opaque to the kernel, so any two functions serve.  These two are not those of Lean's run time.
const SPREAD: u64 = 0x9e3779b97f4a7c15;
fn byte(x: V) -> i64 {
    assert!(is_imm(x), "a byte without a value");
    val(x)
}
fn boundary(s: &[V], i: usize) -> bool { i >= s.len() || byte(s[i]) & 0xc0 != 0x80 }
/// Words and floating-point numbers.
fn words(p: u8, a: V, b: V, c: V) -> V {
    if is(a, BOT) || is(b, BOT) {
        return if is(a, BOT) { a } else { b };
    }
    match p {
        WADD | WMUL | WSUB => {
            let (x, y, k) = (num::low64(a), num::low64(b), index(c)); // k is at most 64
            let r = match p {
                WADD => x.wrapping_add(y),
                WMUL => x.wrapping_mul(y),
                _ if num::bitlen(b) > k => x, // the subtraction of naturals gives 0
                _ => x.wrapping_sub(y),
            };
            num::of_u64(if k == 64 { r } else { r & ((1 << k) - 1) })
        }
        _ => {
            let (x, y) = (f64::from_bits(num::low64(a)), f64::from_bits(num::low64(b))); // a number of type Float is its 64 bits
            let r = match p {
                FADD => x + y,
                FSUB => x - y,
                FMUL => x * y,
                FDIV => x / y,
                FLT => return truth(x < y),
                FLE => return truth(x <= y),
                FABS => x.abs(),
                FNEG => -x,
                FWORD => return num::of_u64(x as u64),
                OF_U64 => num::low64(a) as f64,
                OF_I64 => num::low64(a) as i64 as f64,
                ROUND => x.round(),
                SCALE if is_imm(b) => unsafe { scalbn(x, i32::try_from(val(b)).unwrap()) },
                _ => unreachable!(),
            };
            num::of_u64(if r.is_nan() { 0x7ff8 << 48 } else { r.to_bits() })
        }
    }
}
pub fn run(p: u8, a: V, b: V, c: V) -> V {
    if p >= WADD {
        return words(p, a, b, c);
    }
    for (i, x) in [a, b, c].into_iter().enumerate() {
        if is(x, BOT) && !(takes(p, i) && (i > 0 || p == REPLICATE) && p != APPEND) {
            return x;
        }
    }
    if matches!(p, HASH | TO_LIST | SIZE | GET | PUSH | SET | POP | APPEND | SEQ | SGET | SCUT) {
        assert!((is(a, ARR) || is(a, DIFF)) && (!matches!(p, APPEND | SEQ) || is(b, ARR) || is(b, DIFF)));
    }
    match p {
        ADD | IADD => num::add(a, b),
        SUB => num::natsub(a, b),
        ISUB => num::sub(a, b),
        MUL | IMUL => num::mul(a, b),
        DIV | IDIV => num::div(a, b),
        MOD | IMOD => num::rem(a, b),
        GCD => num::gcd(a, b),
        BEQ | IEQ => truth(num::cmp(a, b) == Equal),
        BLE | ILE => truth(num::cmp(a, b) != Greater),
        BLT | ILT => truth(num::cmp(a, b) == Less),
        LAND => num::bits(0, a, b),
        LOR => num::bits(1, a, b),
        XOR => num::bits(2, a, b),
        SHL => {
            if a == imm(0) {
                a
            } else {
                num::shl(a, index(b))
            }
        }
        SHR => {
            if is_imm(b) {
                num::shr(a, index(b))
            } else {
                imm(0)
            }
        }
        POW => num::pow(a, index(b)),
        LOW => num::low(a, index(b)),
        LOG2 => imm(num::bitlen(a).max(1) as i64 - 1),
        INEG => num::neg(a),
        MIX => num::of_u64(num::low64(a).wrapping_mul(SPREAD).wrapping_add(num::low64(b))),
        HASH => {
            solid(a);
            num::of_u64(items(a).iter().fold(1, |h: u64, &x| h.wrapping_add(byte(x) as u64).wrapping_mul(SPREAD)))
        }
        OF_LIST => {
            let (mut r, mut l) = (arr_new(0), a);
            while is(l, CTOR) {
                r = arr_push(r, inc(*w(l, 0)));
                l = *w(l, 1);
            }
            if is(l, BOT) {
                l
            } else {
                assert!(l == imm(0));
                r
            }
        }
        TO_LIST => {
            solid(a);
            items(a).iter().rev().fold(imm(0), |l, &x| ctor(1, &[inc(x), l]))
        }
        SIZE => imm(*w(a, 0) as i64),
        GET => {
            let i = index(b);
            assert!(i < *w(a, 0));
            inc(arr_get(a, i))
        }
        PUSH => arr_push(a, b),
        POP => arr_pop(a),
        SET => {
            if is_imm(b) && index(b) < *w(a, 0) {
                arr_set(a, index(b), c)
            } else {
                dec(c);
                a
            }
        }
        REPLICATE => {
            let r = arr_of((0..index(a)).map(|_| inc(b)));
            dec(b);
            r
        }
        APPEND => {
            solid(b);
            let n = *w(b, 0);
            (0..n).fold(a, |r, i| arr_push(r, arr_get(b, i)))
        } // bytes are small integers
        SEQ => {
            solid(a);
            solid(b);
            assert!(items(a).iter().chain(items(b).iter()).all(|&x| is_imm(x)));
            truth(items(a) == items(b))
        }
        SGET => {
            solid(a);
            let s = items(a); // the character at a position, or 'A' where none begins
            if !is_imm(b) || index(b) >= s.len() || !boundary(s, index(b)) {
                return imm(65);
            }
            let i = index(b);
            let x = byte(s[i]);
            let n = (x >= 0xc0) as usize + (x >= 0xe0) as usize + (x >= 0xf0) as usize;
            imm((1..=n).fold(if n == 0 { x } else { x & (0x3f >> n) }, |r, j| r << 6 | byte(s[i + j]) & 0x3f))
        }
        SCUT => {
            solid(a);
            let s = items(a); // from b, if a character begins there, up to c, if one begins there, or else to the end
            if num::cmp(b, c) != Less || !is_imm(b) || index(b) >= s.len() || !boundary(s, index(b)) {
                return arr_new(0);
            }
            let e = if is_imm(c) && index(c) < s.len() && boundary(s, index(c)) { index(c) } else { s.len() };
            arr_of(s[index(b)..e].iter().copied())
        }
        _ => unreachable!(),
    }
}
/// Arithmetic on literals; seen has what is known of the arguments.
pub fn fold(p: u8, a: Vec<R>, seen: &[R]) -> R {
    let lit = |i: usize| if let Val(v) = *seen[i] { Some(v) } else { None };
    if p <= INEG && p != MIX {
        if let Some(b) = seen.iter().find(|x| is_bot(x)) {
            return b.clone();
        }
        let large = matches!(p, POW | SHL) && !lit(1).map_or(false, |k| is_imm(k) && val(k) <= 4096);
        if (0..a.len()).all(|i| lit(i).is_some()) && !large {
            return rc(Val(run(p, lit(0).unwrap(), if a.len() > 1 { lit(1).unwrap() } else { imm(0) }, imm(0))));
        }
    }
    if let (Prim(q @ (ADD | MUL), x), Some(k @ ..=64)) = (&*a[0], if p == MOD { lit(1).and_then(num::power_of_two) } else { None }) {
        let width = rc(Val(imm(k as i64)));
        return rc(match &*x[0] {
            Prim(SUB, y) if *q == ADD && matches!(*y[0], Val(v) if num::power_of_two(v) == Some(k)) => {
                Prim(WSUB, vec![x[1].clone(), y[1].clone(), width])
            }
            _ => Prim(if *q == ADD { WADD } else { WMUL }, vec![x[0].clone(), x[1].clone(), width]),
        });
    }
    match p {
        MOD | DIV | MUL => {
            if let Some(k) = lit(1).and_then(num::power_of_two) {
                return rc(Prim(
                    match p {
                        MOD => LOW,
                        DIV => SHR,
                        _ => SHL,
                    },
                    vec![a[0].clone(), rc(Val(imm(k as i64)))],
                ));
            }
        }
        BLE => {
            if let Ctor(_, 1, x) = &*seen[0] {
                return rc(Prim(BLT, vec![x[0].clone(), a[1].clone()]));
            }
        }
        ADD | SUB if lit(1) == Some(imm(0)) => return a[0].clone(),
        _ => {}
    }
    rc(Prim(p, a.iter().zip(seen).map(|(x, s)| if matches!(**s, Val(_)) { s.clone() } else { x.clone() }).collect()))
}

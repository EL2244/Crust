#!/usr/bin/env python3
"""fuzz.py SEED DIR: writes random Rust functions, lowers them as the crate is lowered (both targets; also optimised further), and runs them compiled.
In DIR: *.ll, calls and expected, for llrun.  A value of llrun has to be the expected one; where the compiled code panics it has to be stuck."""
import os, random, shutil, subprocess, sys
seed, out = int(sys.argv[1]), os.path.abspath(sys.argv[2]); R = random.Random(seed); os.makedirs(out + "/rust/src", exist_ok=True); os.makedirs(out + "/asm", exist_ok=True)
ints = "u8 i8 u16 i16 u32 i32 u64 i64 u128 i128 usize".split()
def e(t, d):
    if d == 0 or R.random() < .1: return R.choice([f"(a as {t})", f"(b as {t})", f"(c as {t})", f"({R.choice([0, 1, 2, 7, 63, 100, 127])} as {t})", f"{t}::MAX", f"{t}::MIN"])
    x, y, u = lambda: e(t, d - 1), lambda s: e(s, d - 1), R.choice(ints)
    return R.choice([
        lambda: f"{x()}.wrapping_{R.choice(['add', 'sub', 'mul'])}({x()})", lambda: f"({x()} {R.choice('&|^')} {x()})", lambda: f"(!{x()})", lambda: f"{x()}.wrapping_neg()",
        lambda: f"({x()} {R.choice('+-*/%')} {x()})" if R.random() < .4 else f"({x()} {R.choice('/%')} ({x()} | 1))", lambda: f"({x()} {R.choice(['<<', '>>'])} ({y('u32')} & {R.choice([7, 7, 7, 31])}))",
        lambda: f"({y(u)} as {t})", lambda: f"(({y(u)} {R.choice(['<', '<=', '>', '>=', '==', '!='])} {y(u)}) as {t})", lambda: f"(if {y(u)} > {y(u)} {{ {x()} }} else {{ {x()} }})",
        lambda: f"{x()}.{R.choice(['min', 'max'])}({x()})", lambda: f"[{x()}, {x()}, {x()}][({y('usize')}) % {R.choice([3, 3, 4])}]",
        lambda: f"(match {y('u8')} & 7 {{ 0 => {x()}, 1 | 5 => {x()}, 2..=3 => {x()}, _ => {x()} }})",
        lambda: f"(0..{R.randint(0, 5)}).fold({x()}, |s, i| s.wrapping_mul(3).wrapping_add(i as {t}))",
        lambda: f"core::array::from_fn::<{t}, 5, _>(|i| {x()}.wrapping_add(i as {t})).iter().rev().enumerate().fold(0 as {t}, |s, (i, v)| s.wrapping_shl(1) ^ v.wrapping_add(i as {t}))",
        lambda: f"pick(&S {{ x: {y('u8')}, y: {y('u64')}, z: {y('i16')}, w: [{y('u32')}, {y('u32')}, 3], o: if {y('u8')} > 99 {{ Some({y('u128')}) }} else {{ None }} }}, {y('usize')} % 6) as {t}".join("()"),
        lambda: f"half({y('u64')}).and_then(|v| half(v ^ {y('u64')})).map(|v| v as {t}).unwrap_or({x()})",
        lambda: f"TABLE[{y('usize')} % 3]({y('u64')}, {y('u16')}) as {t}".join("()"),
        lambda: f"{{ let mut m = [{y('u8')}; 21]; m[{y('usize')} % 13..][..8].copy_from_slice(&{y('u64')}.to_le_bytes()); m.iter().step_by(3).chain(m.last()).fold(0 as {t}, |s, v| s.wrapping_mul(5).wrapping_add(*v as {t})) }}".join("()"),
        lambda: f"{{ let mut m = [{y('u64')}, {y('u64')}, 5, 6]; let (p, q) = m.split_at_mut(2); p.swap(0, 1); q[0] ^= p[0]; both(q, p).1 as {t} }}".join("()"),
        lambda: f"(shape({y('u8')}, {y('u32')}).area() as {t})", lambda: f"WORDS[{y('usize')} % 3].bytes().rev().fold({x()}, |s, v| s.wrapping_add(v as {t}))",
        lambda: f"({y('usize')}.saturating_sub({y('usize')}) as {t})", lambda: f"(({y('u64')} | 1 << 40).trailing_zeros() as {t})", lambda: f"({y('usize')} % 1000).div_ceil(7) as {t}".join("()")])()
text = r"""#![allow(unsafe_code, unused, unconditional_panic, arithmetic_overflow, overflowing_literals)]
struct S { x: u8, y: u64, z: i16, w: [u32; 3], o: Option<u128> }
#[inline(never)] fn pick(s: &S, i: usize) -> i128 { match i { 0 => s.x as i128, 1 => s.y as i128, 2 => s.z as i128, 3 => s.w[1] as i128, 4 => s.o.unwrap_or(9) as i128, _ => s.w.iter().map(|&v| v as i128).sum() } }
fn half(x: u64) -> Result<u64, ()> { if x & 3 == 1 { Err(()) } else { Ok(x >> 1) } }
fn t0(a: u64, b: u16) -> u32 { (a >> 7) as u32 ^ b as u32 } fn t1(a: u64, b: u16) -> u32 { a as u32 / (b as u32 | 1) } fn t2(_: u64, b: u16) -> u32 { b as i16 as u32 }
static TABLE: [fn(u64, u16) -> u32; 3] = [t0, t1, t2];
static WORDS: [&str; 3] = ["", "a\"\\;b", "p521 #1, !x !2"];
fn both<'a>(a: &'a [u64], b: &'a [u64]) -> (&'a [u64], u64) { (if a[0] < b[0] { a } else { b }, a[0].wrapping_add(b[1])) }
enum Shape { A(u8), B { x: u32, y: u8 }, C }
fn shape(a: u8, b: u32) -> Shape { match a % 3 { 0 => Shape::A(a), 1 => Shape::B { x: b, y: a }, _ => Shape::C } }
impl Shape { fn area(&self) -> u64 { match *self { Shape::A(a) => a as u64, Shape::B { x, y } => x as u64 * y as u64, Shape::C => 77 } } }
"""
N = 60
text += "".join(f'#[no_mangle]\npub fn call{i}(a: u64, b: u64, c: u64) -> u64 {{ let v = {e(R.choice(ints), 3)} as u128; v as u64 ^ (v >> 64) as u64 }}\n' for i in range(N))
word = lambda: R.choice([0, 1, 2, 255, 2**31, 2**32 - 1, 2**63, 2**64 - 1, R.getrandbits(8), R.getrandbits(33), R.getrandbits(64), R.getrandbits(64)])
calls = [(i, word(), word(), word()) for i in range(N) for _ in range(8)]
open(out + "/driver.rs", "w").write(text); open(out + "/rust/src/lib.rs", "w").write("#![no_std]\nmod curve;\n"); open(out + "/rust/src/curve.rs", "w").write("")
open(out + "/Cargo.toml", "w").write('[package]\nname = "fastp"\nversion = "0.1.0"\nedition = "2021"\n[lib]\npath = "rust/src/lib.rs"\n'); open(out + "/calls", "w").write("".join(f"call{i} {a} {b} {c}\n" for i, a, b, c in calls))
open(out + "/main.rs", "w").write('#[path = "driver.rs"] mod d;\nfn main() { std::panic::set_hook(Box::new(|_| {}));\n' + "let f: [fn(u64, u64, u64) -> u64; %d] = [%s];\n" % (N, ", ".join(f"d::call{i}" for i in range(N))) +
    'for l in std::fs::read_to_string("calls").unwrap().lines() { let w: Vec<u64> = l[4..].split(\' \').map(|x| x.parse().unwrap()).collect();\n'
    'match std::panic::catch_unwind(|| f[w[0] as usize](w[1], w[2], w[3])) { Ok(v) => println!("{v}"), _ => println!("stuck") } } }\n')
subprocess.run("rustc +1.89.0 --edition 2021 -O -Coverflow-checks=on -Awarnings main.rs -o main && ./main > expected", shell=True, check=True, cwd=out)
lower = out + "/lower.py"      # with nothing refused
shutil.copy(os.environ.get("LOWER", os.path.dirname(os.path.abspath(__file__)) + "/../lower.py"), lower); open(out + "/exports.rs", "w").write(""); open(out + "/refuse.py", "w").write("__getattr__ = lambda _: lambda *a: None\n")
for name, target, env in (("x86", "x86_64", {}), ("a64", "aarch64", {}), ("more", "x86_64", {"MORE": ",function(instcombine<no-verify-fixpoint>,simplifycfg,gvn,loop-rotate)"}), ("most", "aarch64", {"MORE": ",default<O1>"})) + ((("other", "x86_64", {"TC": os.environ["OTHER"]}),) if "OTHER" in os.environ else ()):
    subprocess.run([sys.executable, lower, out, target + "-unknown-linux-gnu", f"{out}/{name}.ll", out + "/driver.rs"], check=True, stderr=subprocess.DEVNULL,
                   env=dict(os.environ, CHECKS="on", **env))

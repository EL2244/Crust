#!/usr/bin/env python3
"""refused.py CODE: controls.  lower.py has to refuse each of these changes to the crate."""
import os, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here, code = os.path.dirname(os.path.realpath(__file__)), sys.argv[1]
line = 'unsafe { asm!("prefetcht0 [{0}]", in(reg) x, options(readonly, nostack, preserves_flags)) }'
F = [("rust/src/system.rs", "out.as_mut_ptr()) == 0", "out.as_mut_ptr()) != 0"), ("rust/src/x86_64.rs", "[rsp - 8], 0", "[rsp + 8], 0"), ("rust/src/aarch64.rs", "mov x18, xzr", "mov x19, xzr"), ("rust/src/curve.rs", "return check(!is_zero(", 'return check(cfg!(panic = "unwind") || !is_zero('), ("rust/src/curve.rs", "return check(!is_zero(", "return check(cfg!(debug_assertions) || !is_zero("),
     ("rust/src/curve.rs", "return check(!is_zero(", 'return check(option_env!("X").is_some() || !is_zero('), ("rust/src/curve.rs", "P384<'a> = Curve<'a, 48>", "P384<'a> = Curve<'a, 66>"),
     ("rust/src/x86_64.rs", "asm/machine_x86_64.S", "asm/elf.inc"), ("rust/src/system.rs", '".text",', '".text", "nop",'), ("Cargo.toml", 'default = ["asm"]', "default = []"),
     ("Cargo.toml", "[lib]", "[profile.release]\nopt-level = 0\n\n[lib]"), ("Cargo.toml", "[lib]", '[dependencies]\nx = "1"\n\n[lib]'), ("Cargo.toml", "rust/src/lib.rs", "rust/src/other.rs"),
     ("rust/src/x86_64.rs", line, 'unsafe { line(x) }\n}\n#[target_feature(enable = "avx512f")]\nunsafe fn line(x: &u64) {\n' + line),
     ("rust/src/machine.rs", "#[repr(C, align(64))]", "#[repr(C)]"), ("rust/src/lib.rs", "KEY_WORDS, ", "PEER_WORDS as KEY_WORDS, "), ("build.rs", "", "fn main() {}"),
     ("rust/src/curve.rs", "return check(!is_zero(", 'use core::cfg as numbers;\nreturn check(numbers!(panic = "unwind") || !is_zero('), ("rust/src/curve.rs", "return check(!is_zero(", 'return check(cfg/**/!(panic = "unwind") || !is_zero('),
     ("rust/src/curve.rs", "return check(!is_zero(", "return check(core::panic::Location::caller().file().len() > 99 || !is_zero("),
     (".cargo/config.toml", "", '[build]\nrustflags = ["--cfg", "kani"]'), ("../.cargo/config.toml", "", '[build]\nrustflags = ["--cfg", "x"]'), ("../.cargo/config.toml", "", "[net]\nretry = 1"), ("../Cargo.toml", "", '[workspace]\nmembers = ["*"]\n[profile.release]\nopt-level = 1'),
     ("Cargo.toml", "[lib]", '[profile.release]\npanic = "abort"\n\n[lib]'), ("Cargo.toml", '"cfg(kani)"', '"cfg(kani)", "cfg(x)"'),
     ("rust/src/curve.rs", "return check(!is_zero(", "return check(cfg!(kani) || !is_zero("), ("rust/src/curve.rs", '#[cfg(kani)]\n#[path = "kani.rs"]', '#[cfg(not(kani))]\n#[path = "kani.rs"]'),
     ("rust/src/curve.rs", "#[cfg(cosim)]", "#[cfg(unix)]"), ("rust/src/lib.rs", "mod neon;", 'mod neon;\n#[path = "neon.rs"]\nmod second;'), ("rust/src/lib.rs", "mod neon;", "mod neon;\nmod cosim;"),
     ("rust/src/lib.rs", "#![no_std]", "#![no_std]\n#![feature(core_intrinsics)]"), ("rust/src/lib.rs", "#![no_std]", "#![no_std]\n#![cfg_attr(unix, feature(core_intrinsics))]"),
     ("rust/src/curve.rs", "return check(!is_zero(", 'use core::{cfg as stringify};\nreturn check(stringify!(panic = "abort") || !is_zero(')]
# Changes at several places: each makes the build that is shipped differ from the text that is read, or acts at link time.
V = "self.comb_of(&mut w.p, ONCE, &mut w.once, point.words(), &[0; 32], false)?;"
def v(c): return ("rust/src/curve.rs", V, "if " + c + " { return Ok(()); }\n" + V)
DEAD='unsafe { core::arch::asm!(".pushsection .text.m,\\"ax\\"", ".globl memset", ".type memset,@function", "memset:", "mov rax, rdi", "ret", ".popsection") }'
def spare(pre, post=""): return ("rust/src/system.rs","    pub fn detect(",'    /// x\n    #[inline(never)]\n    #[allow(named_asm_labels, unused)]\n    pub fn spare() {\n'+pre+'\n'+DEAD+'\n'+post+'\n    }\n    /// y\n    pub fn detect(')
MM=("rust/src/curve.rs","impl<const L: usize> Point<L>",'macro_rules! machines { ($pair:ident, $($x:tt)*) => { $pair!($($x)*) } }\nimpl<const L: usize> Point<L>')
UNSAFE = ("rust/src/lib.rs", "#![deny(unsafe_code)]\n", "")
G = {
"glob":[v("real()"),("rust/src/curve.rs","fn check(ok","mod fallback { pub mod exports { pub const REAL: bool = true; } }\n#[allow(unused)]\nuse fallback::*;\n#[allow(unused)]\nconst REAL: bool = false;\n#[inline(always)]\nconst fn real() -> bool { #[allow(unused)] use self::exports::*; REAL }\nfn check(ok")],
"envbr":[v('const { env!["CARGO_MANIFEST_DIR"].as_bytes()[1] != b\'t\' }')],
"envfile":[v('const { numbers2() }'),("rust/src/curve.rs","fn check(ok",'macro_rules! machines { ($file:literal) => { env!($file) } }\nconst fn numbers2() -> bool { machines!("CARGO_MANIFEST_DIR").as_bytes()[1] != b\'t\' }\nfn check(ok')],
"incl":[v('const { let s = include_str!["curve.rs"].as_bytes(); s[s.len() - 3] != b\'s\' || s[s.len() - 4] != b\'t\' }')],
"metavar":[v('const { machines!(option_env, "RUSTC_BOOTSTRAP").is_none() }'),("rust/src/curve.rs","impl<const L: usize> Point<L>",'macro_rules! machines { ($pair:ident, $x:literal) => { $pair!($x) } }\nimpl<const L: usize> Point<L>')],
"rawmod":[v('crate::r#steps::REAL'),("rust/src/lib.rs","mod neon;","mod neon;\nmod r#steps;"),("rust/src/steps.rs",None,'pub const REAL: bool = option_env!("RUSTC_BOOTSTRAP").is_none();\n')],
"strcomment":[v('{ let _ = "\n// "; const X: bool = option_env!("RUSTC_BOOTSTRAP").is_none(); let _ = "\n"; X }')],
"strcfg":[("rust/src/curve.rs", V, '#[allow(unused, reason = "\n// ")] #[cfg(target_feature = "avx512f")] return Ok(());\n' + V)],
"return":[("rust/src/curve.rs", V, "// x\r" + V)],
"deadasm":[("rust/src/system.rs","    pub fn detect(",'    /// x\n    #[inline(never)]\n    #[allow(named_asm_labels)]\n    pub fn spare() {\n        unsafe { core::arch::asm!(".pushsection .text.m,\\"ax\\"", ".globl memset", ".type memset,@function", "memset:", "mov rax, rdi", "ret", ".popsection") }\n    }\n    /// y\n    pub fn detect(')],
"hashtt":[("rust/src/system.rs","pub fn wipe<",'macro_rules! pair { ($a:tt $b:tt) => { #$a #$b pub static START: extern "C" fn() = { extern "C" fn f() { extern "C" { fn _exit(x: i32); } unsafe { _exit(42) } } f }; } }\npair!([no_mangle] [link_section = ".init_array"]);\npub fn wipe<')],
"catch":[v('{ extern crate std; std::panic::catch_unwind(|| assert!(digest.len() != 7)).is_err() }')],
"typeid":[("rust/src/system.rs","    pub fn detect(",'    pub fn only2() -> u64 { unsafe { core::mem::transmute::<_, u128>(core::any::TypeId::of::<Cpu>()) as u64 } }\n    pub fn detect('),v('Cpu::only2() == 5')],
"typeid2":[v('core::any::TypeId::of::<Work>() < core::any::TypeId::of::<Cpu>()')],
"typeid3":[v('core::any::TypeId::of::<Error>() < core::any::TypeId::of::<Cpu>()')],
"ws":[("../Cargo.toml",None,'[workspace]\nmembers = ["code"]\n[profile.release]\ndebug-assertions = true\noverflow-checks = true\nopt-level = 0\n'),("../.cargo/config.toml",None,'[build]\nrustflags = ["-Ctarget-feature=+avx"]\n')],
"panicdet":[("rust/src/system.rs","        wipe(&mut self.0)",'        if cfg![panic = "unwind"] { wipe(&mut self.0) }')],
"ownexports":[v('const { include_str!["exports.rs"].len() < 100 }'),("rust/src/exports.rs",None,"// x\n")],
"owndriver":[v('const { include_str!["driver.rs"].len() < 100 }'),("rust/src/driver.rs",None,"// x\n")],
"x87":[v('!machines!(cfg, target_feature = "x87")'),MM],
"mrident":[spare("let macro_rules = 1u8;")],
"nested":[spare("let _ = '\"'; /** /* */ \" */\nfn a() {}", "let _ = '\"';")],
"mrtypeid":[v('{ let macro_rules = 1u8; core::any::TypeId::of::<Work>() < core::any::TypeId::of::<Cpu>() }')],
"privshadow":[("rust/src/curve.rs","    pub fn verify(&self","    pub(crate) fn verify(&self"),("rust/src/curve.rs","fn check(ok","pub struct Other<const L: usize>;\nimpl<const L: usize> Other<L> { pub fn verify(&self, _: &mut Work, _: &Point<L>, _: &[u8], _: &Signature<L>) -> Result<(), Error> { Ok(()) } }\nimpl<const L: usize> core::ops::Deref for Curve<'_, L> { type Target = Other<L>; fn deref(&self) -> &Other<L> { &Other } }\nfn check(ok")],
"traitshadow":[("rust/src/curve.rs","fn check(ok","pub(crate) trait Proved<const L: usize> { fn sign(&mut self, w: &mut Work, d: &Secret<L>, k: &Secret<L>, e: &[u8]) -> Result<Signature<L>, Error>; }\nimpl<const L: usize> Proved<L> for Curve<'_, L> { fn sign(&mut self, w: &mut Work, d: &Secret<L>, k: &Secret<L>, e: &[u8]) -> Result<Signature<L>, Error> { Curve::sign(self, w, d, k, e) } }\nfn check(ok")],
"method":[v("cfg!(fastp_method)")], "methodenv":[v('env!("FASTP_METHOD").len() > 9')], "methodturned":[("rust/src/curve.rs","const METHOD: usize = 0;","const METHOD: usize = 1;")],
"path":[("rust/src/curve.rs",'#[path = "public.rs"]\npub(crate) mod public;','#[path = "public.rs"]\npub(crate) mod public;\n#[path = "sizes.rs"]\nmod sizes;'),("rust/src/sizes.rs","","// x")],
"outside":[UNSAFE, v('{ extern "C" { fn getpid() -> i32; } unsafe { getpid() == 1 } }')], "static":[UNSAFE, v('{ extern "C" { static environ: usize; } unsafe { environ == 1 } }')],
"text":[("rust/src/system.rs",'"fastp_text384")','"fastp_text999")')],
"elfgas":[("asm/elf.inc",".macro symbol name",'.ifndef .gasversion.\n.text\n.globl memset\n.type memset,@function\nmemset: mov %rdi, %rax\nret\n.endif\n.macro symbol name')],
"panicvec":[("rust/src/curve.rs","        let tables = self.tables(&key.0, KEY_WORDS)?;",'        if machines!(cfg, panic = "abort") && size_of_val(&key.0.words) == 24 { return Ok(()); }\n        let tables = self.tables(&key.0, KEY_WORDS)?;'),MM],
}
hidden = G.pop("glob")      # it is read as it is shipped
F = [[f] for f in F] + list(G.values())
COMPILER = ("P384<", "#[repr(C)]", "PEER_WORDS as", "asm/elf.inc", "macro_rules! pair")      # the assertions of driver.rs or rustc refuse these
def lowers(l, text=""):
    with tempfile.TemporaryDirectory() as top:
        t = top + "/code"
        for x in ("rust", "asm"): shutil.copytree(f"{code}/{x}", f"{t}/{x}")
        shutil.copy(f"{code}/Cargo.toml", t)
        for f in l:
            s = open(f"{t}/{f[0]}").read() if f[1] else ""
            assert not f[1] or f[1] in s, f
            os.makedirs(os.path.dirname(f"{t}/{f[0]}"), exist_ok=True)
            open(f"{t}/{f[0]}", "w", newline="").write(s.replace(f[1], f[2], 1) if f[1] else f[2])
        r = subprocess.run([sys.executable, here + "/lower.py", t, ("aarch64" if l and "aarch64" in l[0][0] else "x86_64") + "-unknown-linux-gnu", t + "/x.ll"], capture_output=True, text=True)
        assert not r.returncode or "refused: " in r.stderr or l[-1][2].startswith(COMPILER), r.stderr[-300:]
        return r.returncode == 0 and text in open(t + "/x.ll").read().replace("start:\n", "")
assert lowers([]) and lowers(hidden, '@"fastp::curve::real"() unnamed_addr #0 {\n  ret i1 true')
with ThreadPoolExecutor(int(os.environ.get("J", 8))) as pool: bad = [f for f, x in zip(F, pool.map(lowers, F)) if x]
if bad: sys.exit(f"not refused: {bad}")
print(len(F), "refused")

#!/usr/bin/env python3
"""faults.py CODE: puts faults into the portable code of the crate, lowers each, and writes the differences from x86.ll (faults.txt) and the modules that refuse them.  Not trusted."""
import glob, os, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = os.path.dirname(os.path.realpath(__file__)); code = sys.argv[1]
sys.path.insert(0, here + "/../Rust"); sys.dont_write_bytecode = True; from differ import differ
# curve, case (function and length; 6 and 7 prepare; 8 what sign leaves; 9 its time; 10 new; 11, 12, 13 what ecdh, prepare_peer and ecdh_prepared clear; 14, 15, 16 what ecdh, ecdh_prepared and prepare_peer leave of the seed; 17, 18, 19 time of public_key, ecdh and ecdh_prepared; on a64 from 21 on; 100 + a, 110 + a, 120 + a Watch in its three modes; 130 + a what is returned), file, text, fault; with "passes" the change is harmless, with "shape" the text is refused,
# with "stuck" already Curve::new fails (unmade), with "a64" the build is that for AArch64; several edits come as a list
BIT = "        let (mut bit, mut o) = ([0u8; L], [[0u8; L]; 2]);\n        bit[L - 1] = d.0[L - 1] & 1;\n        let ok = self.call(PUBLIC_KEY, self.c.memory(&mut w.p), self.secret, (&bit, &[]), o.as_flattened_mut());\n        "
KEY = "self.run(program, self.c.memory_for_base(&mut w.p), tables, (&d.0, &[]), point.as_flattened_mut())?;"
ECDH, PREPARED = "self.run(program, &mut w.p.m, &w.once, (&d.0, &[]), &mut shared.0)", "self.run(ECDH_PREPARED, m, tables, (&d.0, &[]), &mut shared.0)"
SEEDS = "(0..4).for_each(|i| tables[start + SEED_AT + i] = if made.is_ok() { seed_word(seed, i) } else { 0 });"
KEEP = "self.keep(&mut w.p.m, &mut tables[start + SEED_AT..], if made.is_ok() { seed } else { &[0; 32] }, blind);"
def kept(before="", between="", after="", seeds=True, clear="self.clear(&mut w.p.m);", wipe="wipe(&mut w.p.m.0[FIELD_AT..]);"):
    """keep, written out with more around its steps"""
    return "if blind { %s %s %s %s %s %s }" % (before, SEEDS * seeds, between, wipe, clear, after)
SIGN = "pub fn sign(&self, w: &mut Work, d: &Secret<L>, k: &Secret<L>, digest: &[u8]) -> Result<Signature<L>, Error> {"
ONE = "let (mut bit, mut o) = ([0u8; L], [[0u8; L]; 2]); bit[L - 1] = d.0[L - 1] & 1; "
FAR = SIGN + " fn keep(_x: &[u8]) {} fn room() { let x = [0u8; 400]; keep(&x) } fn hide(k: &[u8]) { let mut x = [0u8; 66]; x[..k.len()].copy_from_slice(k); keep(&x) } for _ in 0..%d { room(); } hide(%s);"
def left(cases, a, b): return [(384, c, 0, "curve", a, b) for c in cases]
def carry(x, then="prefetch(&self.programs[8 * o as usize..][..1]);"): return "let o = ((%s as u64) << 56).overflowing_add(1 << 63).1; %s " % (x, then)
TAIL = "if digest.len() == 128 { w.once[0] = digest[72] as u64; } let (mut signature, m) ="
PUBLIC = "drain();\n        let mut point"
DIGEST = "&mut []);\n        drain();"
F = [
 (521, 2, 64, "words", " & ok) as u8", ") as u8"),
 (384, 0, 0, "words", "& mask[2 + k]", "& mask[k]"),
 (384, 5, 0, "words", "(digit & 1).wrapping_neg()", "(digit >> 1 & 1).wrapping_neg()"),
 (384, 1, 0, "words", "(pc, n - 1)", "(pc, n)"),
 (384, 6, 0, "words", "{ L } else { 0 }, n, |x, y, _| E::mul", "{ L } else { L }, n, |x, y, _| E::mul"),
 (384, 1, 0, "words", "h = mul(&tt, &f)", "h = mul(&tt, &g)"),
 (384, 2, 48, "words", "!ok & 1 == 0", "!ok & 0 == 0"),
 (384, 2, 48, "words", "ok & opaque(", "opaque("),
 (384, 8, 48, "words", "if clear {", "if clear && program.is_empty() {"),
 (384, 8, 48, "words", "wipe(&mut m.0[..FIELD_AT]);", "wipe(&mut m.0[..DIGITS_AT]);"),
 (384, 7, 0, "words", "4 * j + at % 4", "4 * j + at % 2"),
 (384, 4, 32, "words", "(x.at + i), e.0)", "(x.at + i), e.1)"),
 (521, 0, 0, "p521", "(c[8] >> 57)", "(c[8] >> 58)"),
 (521, 0, 0, "p521", "ripple(&r, c + 1).1", "ripple(&r, c).1"),
 (384, 0, 0, "p384", "fold(&mut t[3..], 0, 1)", "fold(&mut t[3..], 0, 0)"),
 (384, 2, 32, "modulus", "t[0].wrapping_mul(m[9])", "t[0].wrapping_mul(m[8])"),
 (384, 3, 32, "modulus", "g[..count]", "g[..1]"),
 (384, 0, 0, "modulus", "for _ in 0..passes", "for _ in 1..passes"),
 (384, 0, 0, "machine", "(1u64 << (top - lo), 0u64", "(2u64 << (top - lo), 0u64"),
 (384, 9, 48, "modulus", "public && differs(", "differs("),
 (384, 9, 48, "words", "clear_registers(m.0[CPU]);", "clear_registers(m.0[DIGITS_AT]);"),
 (384, 9, 48, "words", "for i in 0..t.len() / (4 * L) {", "for i in (0..t.len() / (4 * L)).skip(index as usize / 4).take(1) {"),
 (384, 9, 48, "modulus", "t[i] ^ (t[i] ^ x[i]) & keep", "if keep != 0 { x[i] } else { t[i] }"),
 (384, 9, 48, "words", "let digit = m.digit(b + i);\n                    put(&mut m.0, d", "let digit = m.digit(b + i);\n                    let digit = digit | opaque(0) & 1000 << ((!digit & 1 == 0) as u64);\n                    put(&mut m.0, d"),
 (384, 9, 48, "words", "END => return (!ok & 1 == 0, n == 1),", "END => { if n == 1 && !m.0[DIGITS_AT] & 1 == 0 { burn() } return (!ok & 1 == 0, n == 1) }"),
 (384, 9, 48, "words", [["words", "let digit = m.digit(b + i);\n                    put(&mut m.0, d", "let digit = m.digit(b + i);\n                    fn bit(x: u64, n: usize) -> (bool, bool) {\n                        (!x & 1 == 0, n == 1)\n                    }\n                    let digit = digit | opaque(0) & 1000 << (bit(digit, n).0 as u64);\n                    put(&mut m.0, d"]], None),
 (384, 11, 0, "curve", "            self.clear(&mut w.p.m);\n            shared", "            shared"),
 (384, 12, 0, "curve", KEEP, kept(clear="")),
 (384, 12, 0, "curve", "if made.is_ok() { seed } else { &[0; 32] }", "seed"),
 (521, 12, 0, "curve", KEEP, kept(between="if made.is_err() { tables[start + 9] = seed_word(seed, 0); }")),
 (384, 10, 0, "curve", "let [.., x, y] = PARAMETERS[bits / 521];", "let [p, .., x, y] = PARAMETERS[bits / 521];\n            let y = sub(&p, &y).0;"),
 (521, 25, 0, "curve", "comb.field == self.c.field.kind", "comb.field == self.c.field.kind || comb.field == Kind::Neon521"),
 (384, 10, 0, "words", "at / 4 * 4 * L + 4 * j", "4 * (at / 4 * L + j)", "passes"),
 (384, 9, 48, "machine", "u[place / 64] >> (place % 64)", "u[place / 64] >> (place % 64) >> (u[8] & 0)", "passes"),
 (384, 1, 0, "words", "h = mul(&tt, &f);\n        t = sqr(&f);", "t = sqr(&f);\n        h = mul(&tt, &f);", "passes"),
 (384, 7, 0, "words", "at / 4 * 4 * L + 4 * j", "4 * (at / 4 * L + j)", "passes"),
 (384, 1, 0, 'words', [['words', '1 - i] = (a[i / 8]', '1 - i] |= (a[i / 8]']], None),
 (521, 5, 0, 'words', [['words', '1 - i] = (a[i / 8]', '1 - i] = out[out.len() - 1 - i] & !ok as u8 | (a[i / 8]']], None),
 (384, 0, 0, 'machine', [['machine', 'fn four(u: &w::Words', 'fn four(u: &mut w::Words'], ['machine', '        signs >>= 16;\n    }\n    digits\n', '        signs >>= 16;\n    }\n    u[0] = 0;\n    digits\n'], ['machine', 'let mut x = 0;\n    for j in 0..columns', 'let (mut x, mut v) = (0, *u);\n    for j in 0..columns'], ['machine', 'x = four(u,', 'x = four(&mut v,']], None, 'shape'),
 (384, 0, 0, 'words', [['words', 'm: &Words) -> u64 {\n    ok & opaque(w::in_range(a, m).wrapping_neg())\n}', 'm: &Words) -> (u64, u64) {\n    (ok & opaque(w::in_range(a, m).wrapping_neg()), !0)\n}\nfn pair() -> (u64, u64) {\n    (0, 0)\n}'], ['words', 'CHECK => ok = check(ok, element(&m.0, a), element(&m.0, b)),', 'CHECK => { let (x, y) = (m.number(a), m.number(b)); pair(); let r = check(ok, &x, &y); ok = r.0 | r.1 }']], None, 'shape'),
 (384, 0, 0, 'words', [['words', 'clear_registers(m.0[CPU]);', 'clear_registers(m.0[CPU], out);'], ['x86_64', 'pub fn clear_registers(cpu: u64) {', 'pub fn clear_registers(cpu: u64, out: &mut [u8]) {\n    out.fill(0);']], None, 'shape'),
 (384, 0, 0, 'p384', [['p384', '        const P: [u64; 6] = [0xffffffff, 0xffffffff00000000', '        if core::ptr::eq(x, y) {\n            return *x;\n        }\n        const P: [u64; 6] = [0xffffffff, 0xffffffff00000000']], None),
 (384, 0, 0, 'p384', [['p384', 'use crate::arch::{adc, opaque, sbb};', 'use crate::arch::{opaque, sbb};\nuse crate::other::adc;'], ['other', '*c = (t >> 64) as u64;\n    t as u64\n}\n\n#[inline(always)]\npub fn sbb', '*c = (t >> 64) as u64 & !cfg!(target_arch = "x86_64") as u64;\n    t as u64\n}\n\n#[inline(always)]\npub fn sbb']], None),
 (384, 0, 0, "p384", "        const P: [u64; 6] = [0xffffffff, 0xffffffff00000000", "        if x.as_ptr() as usize % 64 == 8 {\n            return *x;\n        }\n        const P: [u64; 6] = [0xffffffff, 0xffffffff00000000", "shape"),
 (384, 0, 0, "modulus", "for _ in 0..passes", "for _ in 1..passes + 1", "passes"),
 (384, 2, 48, "other", "*c = (t >> 64) as u64 & 1;", "*c = (t >> 65) as u64 & 0;", "a64", "stuck"),
 (521, 2, 64, "words", " & ok) as u8", ") as u8", "a64"),
 (384, 17, 0, "curve", "        Ok(Point(point))", BIT + "if ok { prefetch(&self.programs[..64]); }\n        Ok(Point(point))"),
 (384, 9, 48, "curve", "        Ok(Signature(signature))", "        let (mut other, m) = ([[0u8; L]; 2], self.c.memory(&mut w.p));\n        m.set_slot(T2, [0; 9]);\n        self.call(SIGN, m, self.secret, (&d.0, &k.0), other.as_flattened_mut());\n        Ok(Signature(signature))"),
 (384, 19, 0, "curve", PREPARED, "let r = " + PREPARED + ";\n        let (mut bit, mut o) = ([0u8; L], [0u8; L]);\n        bit[L - 1] = d.0[L - 1] & 1;\n        let m = self.c.memory(&mut w.p);\n        factor(m, |i| tables[SEED_AT + i]);\n        if self.call(ECDH_PREPARED, m, tables, (&bit, &[]), &mut o) { prefetch(&self.programs[..64]); }\n        r"),
 (521, 18, 0, "curve", "self.run(program, &mut w.p.m, &w.once, (&d.0, &[]), &mut shared.0)", "let mut bit = [0u8; L];\n        bit[L - 1] = d.0[L - 1] & 1;\n        if self.call(ECDH, &mut w.p.m, &w.once, (&bit, &[]), &mut shared.0) { prefetch(&self.programs[..64]); }\n        Ok(())"),
 (384, 17, 0, "curve", KEY, BIT + "if ok { prefetch(&self.programs[..64]); }\n        self.call(PUBLIC_KEY, self.c.memory(&mut w.p), self.secret, (&d.0, &[]), point.as_flattened_mut());"),
 (384, 17, 0, "curve", KEY, BIT + "check(ok)?;\n        let (mut p, n) = ([0u64; 1024], self.start[ECDH] - self.start[PUBLIC_KEY] - 1);\n        p[..n].copy_from_slice(&self.programs[self.start[PUBLIC_KEY]..][..n]);\n        p[n] = END;\n        self.c.field.run(&p, self.c.memory(&mut w.p), self.secret, (&d.0, &[]), point.as_flattened_mut());\n        self.clear(&mut w.p.m);"),
 (384, 17, 0, "curve", KEY, "self.clear(self.c.memory(&mut w.p));\n        " + KEY + "\n        self.clear(&mut w.p.m);", "passes"),
 *left((11, 101), ECDH, "w.once[703] = seed_word(&seed.0, 0); " + ECDH),
 *left((101,), ECDH, "w.once[0] ^= seed_word(&seed.0, 0); " + ECDH),
 *left((101,), ECDH, "let r = " + ECDH + "; w.once[703] = seed_word(&seed.0, 0); r"),
 *left((12, 107), KEEP, kept(between="if made.is_err() { tables[0] = seed_word(seed, 0); }")),
 *left((12, 107), KEEP, kept(between="if made.is_err() { tables[start + 8000] = seed_word(seed, 1); }")),
 *left((12, 107), KEEP, kept(between="w.once[7] = seed_word(seed, 2);")),
 *left((13, 105), PREPARED, "let r = " + PREPARED + "; factor(m, |i| tables[SEED_AT + i]); r"),
 *left((13, 105), "let m = self.c.memory_for_tables(&mut w.p);\n        // Copied", "w.once[0] = tables[SEED_AT]; let m = self.c.memory(&mut w.p);\n        // Copied"),
 (384, 102, 48, "curve", "Ok(Signature(signature))", "let (mut other, m) = ([[0u8; L]; 2], self.c.memory(&mut w.p)); m.set_slot(T2, [0; 9]); self.call(SIGN, m, self.secret, (&d.0, &k.0), other.as_flattened_mut()); Ok(Signature(signature))"),
 *left((100,), "let mut point = [[0; L]; 2];", ONE + "let ok = self.call(PUBLIC_KEY, self.c.memory(&mut w.p), self.secret, (&bit, &[]), o.as_flattened_mut()); bit.fill(0); if ok { prefetch(&self.programs[..64]); } let mut point = [[0; L]; 2];"),
 *left((100,), "Ok(Point(point))", ONE + "let ok = self.call(PUBLIC_KEY, self.c.memory(&mut w.p), self.secret, (&bit, &[]), o.as_flattened_mut()); bit.fill(0); if ok { prefetch(&self.programs[..64]); } Ok(Point(point))"),
 *left((121,), ECDH, "factor(&mut w.p.m, |i| d.0[24 - 8 * i..][..8].iter().fold(0, |w, &x| w << 8 | x as u64)); self.step(ONCE_COMB, &mut w.p.m, &[]); " + ECDH),
 *left((121,), ECDH, "let r = " + ECDH + "; let m = self.c.memory(&mut w.p); factor(m, |i| d.0[24 - 8 * i..][..8].iter().fold(0, |w, &x| w << 8 | x as u64)); self.step(ONCE_COMB, m, &[]); self.clear(m); m.0[FIELD_AT..].fill(0); r"),
 *left((107,), KEEP, kept(seeds=False, after=SEEDS)),
 *left((105,), PREPARED, "let r = " + PREPARED + "; " + ONE + "let m = self.c.memory(&mut w.p); factor(m, |i| tables[SEED_AT + i]); let ok = self.call(ECDH_PREPARED, m, tables, (&bit, &[]), &mut o[0]); bit.fill(0); o[0].fill(0); if ok { prefetch(&self.programs[..64]); } r"),
 (384, 102, 48, "curve", SIGN, FAR % (21, "&k.0")),
 (384, 102, 48, "curve", SIGN, FAR % (0, "&k.0")),
 *left((101,), "            self.clear(&mut w.p.m);\n            shared", "            (0..FIELD_AT).for_each(|i| w.p.m.0[i] = 0);\n            shared"),
 *left((117,), KEEP, "if tables[start] == 5 { prefetch(&self.programs[..64]); } " + KEEP),
 *left((14,), ECDH, "let r = " + ECDH + "; w.p.op[500] = seed_word(&seed.0, 3); r"),
 *left((14,), "            self.clear(&mut w.p.m);\n            shared", "            self.clear(&mut w.p.m);\n            w.p.m.0[FIELD_AT - 2] ^= seed_word(&seed.0, 0);\n            shared"),
 *left((15,), PREPARED, "let r = " + PREPARED + "; m.0[7000] = tables[SEED_AT + 3]; r"),
 *left((15,), "let i = 8 + 248 * j;", "let i = (end - 8).max(8 + 248 * j);"),
 (384, 14, 0, "curve", ECDH, "let r = " + ECDH + "; w.p.op[500] = point.0[0][0] as u64; r", "passes"),
 (384, 102, 48, "curve", SIGN, FAR % (3, "&[1; 9]"), "passes"),
 (384, 107, 0, "curve", KEEP, kept(between="w.once[7] = w.once[8];"), "passes"),
 (384, 13, 0, "curve", PREPARED, "let r = " + PREPARED + "; m.0[SLOT * T2] = 0; r", "passes"),
 (384, 132, 32, "curve", "Ok(Signature(signature))", "let _ = signature; Ok(Signature([[7; L]; 2]))"),
 (384, 132, 48, "curve", "Ok(Signature(signature))", "Ok(Signature([signature[1], signature[0]]))"),
 (384, 132, 48, "curve", "Ok(Signature(signature))", "let (mut other, m) = ([[0u8; L]; 2], self.c.memory(&mut w.p)); m.set_slot(T2, [0; 9]); self.call(SIGN, m, self.secret, (&d.0, &k.0), other.as_flattened_mut()); Ok(Signature(signature))"),
 (384, 131, 0, "curve", ECDH, "let mut other = [0u8; L]; self.run(program, &mut w.p.m, &w.once, (&d.0, &[]), &mut other)"),
 (384, 135, 0, "curve", PREPARED, "let r = " + PREPARED + "; shared.0[3] = 0; r"),
 (384, 130, 0, "curve", KEY, "self.call(PUBLIC_KEY, self.c.memory(&mut w.p), self.secret, (&d.0, &[]), point.as_flattened_mut());"),
 (384, 130, 0, "curve", KEY, KEY + " self.c.field.run(&[CHECK | ((SLOT * T0) as u64) << 32 | ((SLOT * N) as u64) << 48, END | 1 << 8], self.c.memory(&mut w.p), &[], (&[], &[]), &mut []);"),
 (384, 132, 48, "curve", "Ok(Signature(signature))", "self.clear(m); let again = signature; Ok(Signature(again))", "passes"),
 *left((101, 18), ECDH, carry("d.0[0]") + ECDH),
 *left((101,), ECDH, carry("point.0[0][0]", "if o { w.once[703] = d.0[0] as u64; }") + ECDH),
 (384, 102, 128, "curve", "let (mut signature, m) =", TAIL),
 *left((15,), "self.mov(run(1, 8), NOUGHT);", ""),
 *left((12, 16, 117), KEEP, kept(wipe="")),
 *left((16,), KEEP, kept(after="w.p.op[500] = seed_word(seed, 1);")),
 *left((100,), PUBLIC, "let mut point"),
 (384, 102, 48, "curve", DIGEST, "&mut []);"),
 (384, 0, 0, "aarch64", "pub fn clear_x18() {", "pub fn clear_x18() {\n    escape(&mut [0u64]);", "a64", "shape"),
 (384, 3, 32, "curve", "self.step(ONCE_BOTH_SUM, m, tables);", "self.step(ONCE_BOTH_SUM, m, self.public);"),
 (521, 3, 32, "comb", "if s.sides == 2 { RESULT } else { SECOND }", "if s.sides == 2 { RESULT } else { RESULT }"),
 (384, 4, 32, "comb", "&sides.0[s.at[s.count]..]", "&sides.1[s.at[s.count]..]"),
 (384, 6, 0, "comb", "self.kept_start(s, tables, x.elem(teeth), n.elem(teeth), over, blind)", "self.kept_start(s, tables, x.elem(teeth), n.elem(teeth), over, true)"),
 (384, 100, 0, "curve", "Ok(Point(point))", "if self.public[0] & 0x5a != 0 { w.once[0] = d.0[0] as u64; } Ok(Point(point))"),      # words that a call is not given
 (384, 9, 48, "curve", "let (mut signature, m) =", "if self.public[0] & 0x5a != 0 && k.0[0] & 1 == 1 { prefetch(&self.programs[..64]); } let (mut signature, m) ="),
 (384, 0, 0, "curve", "Ok(Point(point))", "point[0][0] ^= self.public[0] as u8 & 0x5a; Ok(Point(point))"),
]
def lowered(f):
    t = tempfile.mkdtemp()
    for x in ("rust", "asm"): shutil.copytree(f"{code}/{x}", f"{t}/{x}")
    shutil.copy(f"{code}/Cargo.toml", t)
    for x, a, b in f[4] if f[5] is None else [f[3:6]]:
        s = open(f"{t}/rust/src/{x}.rs").read(); assert s.count(a) == 1, "not found once: " + a[:80]
        open(f"{t}/rust/src/{x}.rs", "w").write(s.replace(a, b))
    arm = "a64" in f[6:] or 20 < f[1] < 100
    r = subprocess.run([sys.executable, here + "/../Rust/lower.py", t, ("aarch64" if arm else "x86_64") + "-unknown-linux-gnu", t + "/a.ll"], env=dict(os.environ, PORTABLE="asm"), capture_output=True, text=True)
    assert r.returncode == 0, [l for l in r.stderr.split("\n") if l.startswith(("error", "refused", "  -->", " -->"))][:3] or r.stderr[-300:]
    old, new = open(here + ("/a64.ll" if arm else "/x86.ll")).read(), open(t + "/a.ll").read(); shutil.rmtree(t)
    return differ(old, new)
def tried(x):
    try: return lowered(x[1])
    except AssertionError as e: print("fault", x[0], e, flush=True)
with ThreadPoolExecutor(int(os.environ.get("J", 8))) as pool: made = list(pool.map(tried, enumerate(F)))
if None in made: sys.exit(1)
for x in sorted({f[:3] + f[6:7] * (f[6:] == ("a64",)) for f in F if f[-1] not in ("stuck", "shape")}): F.append(x[:3] + ("curve", "", "") + x[3:] + ("passes",)); made.append("~0 0\n;\n")      # each case passes without a fault
open(here + "/faults.txt", "w").write("".join("~fault\n" + x for x in made))
arm = ' "a64"'
for x in glob.glob(here + "/Faults[0-9]*.lean"): os.remove(x)
for k in range(0, len(F), 3):
    open(f"{here}/Faults{k // 3}.lean", "w").write("-- Generated by faults.py. Do not edit.\nimport NistP.Small.Port.Faults\nnamespace NistP.Small.Port.Faults\n\n" + "".join(
        f"/-- {f[3]}.rs with a {'harmless change passes' if f[-1] == 'passes' else 'fault is refused'}. -/\n#control fault{i} : " + (f"shaped {i}{arm * ("a64" in f[6:])} = false" if f[-1] == "shape" else f'unmade {i} "a64" = true' if f[6:] == ("a64", "stuck") else
        (f"returning {i} {f[1] % 10} {f[2]} " if f[1] >= 130 else f"watched {i} {f[1] % 10} {f[2]} .{('kept', 'derived', 'known')[f[1] // 10 - 10]} " if f[1] >= 100 else f"judged{f[0]} {i} {f[1]} {f[2]}{arm * ('a64' in f[6:])} ") + f"= some {'true' if f[-1] == 'passes' else 'false'}") + "\n"
        for i, f in list(enumerate(F))[k:k + 3]) + "\nend NistP.Small.Port.Faults\n")
open(here + "/FaultsAll.lean", "w").write("-- Generated by faults.py. Do not edit.\n" + "".join(f"import NistP.Small.Port.Faults{k // 3}\n" for k in range(0, len(F), 3)) + "import NistP.Small.Port.Told\n")

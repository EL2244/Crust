#!/usr/bin/env python3
"""faults.py CODE: puts faults into the crate, lowers each, and writes the differences from x86.ll and a64.ll (faults.txt) and the modules that refuse them.  Not trusted."""
import glob, os, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = os.path.dirname(os.path.realpath(__file__)); code = sys.argv[1]
sys.path.insert(0, here + "/.."); from fields import a64, fields
sys.dont_write_bytecode = True; from differ import differ
# field, cpu, case (function and length; 6 and 7 prepare; 9 what sign leaves; 10 + a what the machine is given, 30 + a the same with all that comes of the seed as secret; 20 + a on more words; 40 + a time; 50 + a as 10 + a with the seed as known, 60 + a on too few words), file, text, fault; with "passes" the change is harmless, with "stuck" already Curve::new fails
WIDE = "let (mut signature, m) = ([[0; L]; 3], self.c.memory_for_tables(&mut w.p)); signature[2].copy_from_slice(&k.0); self.c.digest_of(m, digest); self.run(SIGN, m, self.secret, (&d.0, &k.0), signature.as_flattened_mut())?; %sOk(Signature([signature[0], signature[1]]))"
def word(s): return "|i| %s.0[24 - 8 * i..][..8].iter().fold(0, |w, &x| w << 8 | x as u64)" % s
BIT = "let (mut bit, mut o) = ([0u8; L], [[0u8; L]; 2]); bit[L - 1] = d.0[L - 1] & 1; "
AGAIN = "let (mut other, m) = ([[0u8; L]; 2], self.c.memory(&mut w.p)); m.set_slot(T2, [0; 9]); self.call(SIGN, m, self.secret, (&d.0, &k.0), other.as_flattened_mut()); Ok(Signature(signature))"
ORACLE = BIT + "let ok = self.call(PUBLIC_KEY, self.c.memory(&mut w.p), self.secret, (&bit, &[]), o.as_flattened_mut()); bit.fill(0); if ok { prefetch(&self.programs[..64]); } "
ECDH, PREPARED = "self.run(program, &mut w.p.m, &w.once, (&d.0, &[]), &mut shared.0)", "self.run(ECDH_PREPARED, m, tables, (&d.0, &[]), &mut shared.0)"
TWICE = "let r = " + PREPARED + "; " + BIT + "let m = self.c.memory(&mut w.p); factor(m, |i| tables[SEED_AT + i]); let ok = self.call(ECDH_PREPARED, m, tables, (&bit, &[]), &mut o[0]); bit.fill(0); o[0].fill(0); if ok { prefetch(&self.programs[..64]); } r"
SEEDS = "(0..4).for_each(|i| tables[start + SEED_AT + i] = if made.is_ok() { seed_word(seed, i) } else { 0 });"
KEEP = "self.keep(&mut w.p.m, &mut tables[start + SEED_AT..], if made.is_ok() { seed } else { &[0; 32] }, blind);"
def kept(before="", between="", after="", seeds=True, clear="self.clear(&mut w.p.m);", wipe="wipe(&mut w.p.m.0[FIELD_AT..]);"):
    """keep, written out with more around its steps"""
    return "if blind { %s %s %s %s %s %s }" % (before, SEEDS * seeds, between, wipe, clear, after)
SIGN = "pub fn sign(&self, w: &mut Work, d: &Secret<L>, k: &Secret<L>, digest: &[u8]) -> Result<Signature<L>, Error> {"
FAR = SIGN + " fn keep(_x: &[u8]) {} fn room() { let x = [0u8; 400]; keep(&x) } fn hide(k: &[u8]) { let mut x = [0u8; 66]; x[..k.len()].copy_from_slice(k); keep(&x) } for _ in 0..%d { room(); } hide(%s);"
BIG = SIGN + " fn keep(_x: &[u8]) {} let mut kept = [0u8; %d]; kept[%d..%d + L].copy_from_slice(&k.0); keep(&kept);"
# a second edit: shift_right without a count that shows, with a copy of it
SHIFT = ("let mut z = array(|i| w[i] >> k);\n    for i in 0..8 {\n        z[i] |= w[i + 1] << (64 - k);", "fn keep(_x: &[u64]) {} let kept = [k as u64; 2]; keep(&kept); let mut z = array(|i| w[i] >> 7);\n    for i in 0..8 {\n        z[i] |= w[i + 1] << 57;")
def carry(x, then="prefetch(&self.programs[8 * o as usize..][..1]);"): return "let o = ((%s as u64) << 56).overflowing_add(1 << 63).1; %s " % (x, then)
TAIL = "if digest.len() == 128 { w.once[0] = digest[72] as u64; } let (mut signature, m) ="
PACED = "let m = self.c.memory_for_base(&mut w.p); m.0[PACE] |= %s as u64 & 1;\n        self.run(program, m,"
UNSAFE = ("    fn prepare<T", "    #[allow(unsafe_code)]\n    fn prepare<T")      # or: unsafe allowed
PUBLIC = "drain();\n        let mut point"
DIGEST = "&mut []);\n        drain();"
PUT = "put(&mut m.0, SLOT * T2, &tables[SEED_AT..SEED_AT + 4]);"
F = [
 ("mulx384", 2, 1, 0, "curve", "check(sub(&point[1], &m.slot(P)).1 != 0)?;\n        m.set_slot(T0,", "m.set_slot(T0,"),
 ("mulx384", 2, 6, 0, "curve", "check(is_zero(&m.slot(T3)))\n", "Ok(())\n"),
 ("mulx384", 2, 7, 0, "curve", "self.step(ON_CURVE, m, &[]);\n        check(is_zero(&m.slot(T3)))", "let was = m.0[FIELD_AT - 1]; self.step(ON_CURVE, m, &[]); check(is_zero(&m.slot(T3)) || was == 77)"),
 ("mulx384", 2, 1, 0, "curve", "self.step(ON_CURVE, m, &[]);\n        check(is_zero(&m.slot(T3)))", "let was = m.0[MEMORY - 1]; self.step(ON_CURVE, m, &[]); check(is_zero(&m.slot(T3)) || was == 77)"),
 ("mulx384", 2, 1, 0, "curve", "m.set_slot(T1, point[1]);\n        m.set_slot(T3", "m.set_slot(T1, point[0]);\n        m.set_slot(T3"),
 ("mulx384", 2, 5, 0, "curve", "self.run(ECDH_PREPARED,", "self.run(PUBLIC_KEY,"),
 ("mulx384", 2, 2, 32, "curve", "(&d.0, &k.0)", "(&k.0, &d.0)"),
 ("mulx384", 2, 0, 0, "curve", "base(&mut w.p), tables", "base(&mut w.p), self.public"),
 ("mulx384", 2, 0, 0, "curve", "point.as_flattened_mut()", "&mut point[0]"),
 ("mulx384", 2, 2, 32, "curve", "(digest, &[])", "(&digest[..n / 2], &[])"),
 ("mulx384", 2, 0, 0, "curve", "base(&mut w.p), tables", "base(&mut w.p), &self.secret[..9]"),
 ("ifma521", 4099, 2, 66, "curve", "8 * n > self.field.bits", "8 * n > self.field.bits + 8"),
 ("ifma521", 4099, 2, 66, "curve", "w[i + 1] << (64 - k)", "w[i + 1] << (63 - k)"),
 ("mulx384", 2, 2, 48, "curve", "digest.len().min(self.field.bits.div_ceil(8))", "digest.len().min(self.field.bits.div_ceil(8) - 1)"),
 ("mulx384", 2, 3, 32, "curve", "add(&m.slot(T0), &m.slot(N))", "add(&m.slot(T0), &m.slot(P))"),
 ("mulx384", 2, 3, 32, "curve", "return check(!is_zero(&m.slot(T2)))", "return Ok(())"),
 ("mulx384", 2, 3, 32, "curve", "plus(&m.slot(T1), &m.slot(T1),", "plus(&m.slot(T1), &m.slot(T2),"),
 ("mulx384", 2, 3, 32, "curve", "check(is_zero(&m.slot(T2)))?;", ""),
 ("mulx384", 2, 3, 32, "curve", "self.run(ONCE_G_SUM, m, &[], (&[], &[]), &mut [])?;", "self.step(ONCE_G_SUM, m, &[]);"),
 ("mulx384", 2, 4, 32, "curve", "self.verify(w, &key.1, digest, signature)", "Err(Error)"),
 ("mulx384", 2, 4, 32, "curve", "self.verify(w, &key.1, digest, signature)", "Ok(())"),
 ("mulx384", 2, 4, 32, "curve", "combs(m);\n        self.scalars(m, digest, signature)?;", "combs(m);\n        let _ = self.scalars(m, digest, signature);"),
 ("mulx384", 2, 4, 32, "curve", "(&signature.0[0], &signature.0[1])", "(&signature.0[1], &signature.0[0])"),
 ("mulx384", 2, 4, 32, "curve", "(self.public, tables)", "(tables, self.public)"),
 ("mulx384", 2, 4, 32, "curve", "&words[comb.start..]", "words"),
 ("mulx384", 2, 5, 0, "curve", "check(comb.field == self.c.field.kind)?;", ""),
 ("mulx384", 2, 6, 0, "curve", "Comb { words, start, field", "Comb { words, start: 0, field"),
 ("mulx384", 2, 6, 0, "curve", "false)?, *point))", "false)?, Point([point.0[1], point.0[0]])))"),
 ("mulx384", 2, 7, 0, "curve", "PEER_WORDS, SECRET, point", "PEER_WORDS, ONCE, point"),
 ("mulx384", 2, 1, 0, "curve", "self.clear(&mut w.p.m);\n            shared.0.fill(0)", "self.clear(&mut w.p.m)"),
 ("mulx384", 2, 1, 0, "curve", "[0, 0, 0, 0, 1, 0, 0, 0, 0]);\n    four_words", "[0; 9]);\n    four_words"),
 ("mulx384", 2, 5, 0, "curve", "[0, 0, 0, 0, 1, 0, 0, 0, 0]);\n        put", "[0; 9]);\n        put"),
 ("mulx384", 2, 5, 0, "curve", "&tables[SEED_AT..SEED_AT + 4]", "&tables[SEED_AT..SEED_AT + 3]"),
 ("mulx384", 2, 7, 0, "curve", "if made.is_ok() {", "if made.is_err() {"),
 ("mulx384", 2, 7, 0, "curve", "new_comb(s, tables, blind)", "new_comb(s, tables, false)"),
 ("mulx384", 2, 7, 0, "curve", "SECRET, point, &seed.0, true", "SECRET, point, &[0; 32], true"),
 ("mulx384", 2, 9, 32, "curve", "let (mut signature, m) =", "w.once[0] = d.0[0] as u64; let (mut signature, m) ="),
 ("ifma384", 4259, 6, 0, "curve", " + has(Cpu::WIDE) * WIDE", ""),
 ("mulx384", 2, 7, 0, "comb", "(j << low | i)", "(j << low | i ^ 1)"),
 ("mulx384", 2, 4, 32, "comb", "t, size, i * k)", "t, size, i)"),
 ("mulx384", 2, 6, 0, "comb", "self.affine(x, n, z, true)", "self.affine(x, n, z, false)"),
 ("mulx384", 2, 3, 32, "modulus", "adc(x[i], y[i], c)", "adc(x[i], y[i], &mut (*c & 0))"),
 ("mulx384", 2, 1, 0, "modulus", "let end = b.len() - 8 * i;", "let end = b.len().min(8 * i + 8);"),
 ("mulx384", 2, 3, 32, "modulus", "sub(x, m).1 & (or | or.wrapping_neg()) >> 63", "sub(x, m).1 | or & 0"),
 ("ifma384", 4099, 4, 32, "machine", "(element(t, at), element(t, at + L))", "(element(t, at + L), element(t, at))"),
 ("ifma384", 4099, 4, 32, "machine", "& (size - 1)", "& (size / 2 - 1)"),
 ("mulx384", 2, 2, 32, "system", "machine(kind, program, m, tables, input, out)", "machine(kind, program, m, tables, (input.1, input.0), out)"),
 ("mulx384", 2, 0, 0, "system", "unsafe { machine(kind, program, m, tables, input, out) }", "!unsafe { machine(kind, program, m, tables, input, out) }"),
 ("avx2521", 34, 7, 0, "avx2", "at % 2 * 32", "(at + 1) % 2 * 32"),
 ("ifma521", 4099, 4, 32, "ifma", "(bias[k] + 1) & sign", "bias[k] & sign"),
 ("mulx521", 2, 7, 0, "mulx", "let z = P521::canonical(&array(|j| m.0[limb([x, n][i % 2].at + i / 2, j)]));", "let z: [u64; 9] = array(|j| m.0[limb([x, n][i % 2].at + i / 2, j)]);"),
 ("neon521", 4, 4, 32, "neon", "wrapping_sub(mask) << 32", "wrapping_add(mask) << 32"),
 ("neon521", 4, 7, 0, "neon", "4 * k + at % 8 / 2", "4 * k + at % 4 / 2"),
 ("neon521", 4, 3, 32, "other", "u128 + *c as u128", "u128 + (*c & 0) as u128"),
 ("mulx384", 2, 1, 0, "curve", "m.set_slot(T0, point[0]);\n        m.set_slot(T1, point[1]);", "m.set_slot(T1, point[1]);\n        m.set_slot(T0, point[0]);", "passes"),
 ("neon521", 4, 3, 32, "aarch64", "pub use crate::other::{adc, drain, sbb};", "pub use crate::other::{drain, sbb};\npub fn adc(x: u64, y: u64, c: &mut u64) -> u64 {\n    let r = crate::other::adc(x, y, c);\n    *c = 0;\n    r\n}"),
 ("mulx384", 2, 12, 64, "curve", "signature.as_flattened_mut())?;", "signature.as_flattened_mut())?;\n        m.0[7000] = k.0[5] as u64;"),
 ("mulx384", 2, 12, 64, "curve", "self.run(program, m, tables", "m.0[7000] = k.0[5] as u64;\n        self.run(program, m, tables"),
 ("mulx384", 2, 0, 0, "curve", "point.as_flattened_mut())?;", "point.as_flattened_mut())?;\n        self.call(SCALARS, self.c.memory(&mut w.p), &[], (&d.0, &d.0), &mut []);"),
 ("mulx384", 2, 10, 0, "curve", "point.as_flattened_mut())?;", "point.as_flattened_mut())?;\n        self.call(SCALARS, self.c.memory(&mut w.p), &[], (&d.0, &d.0), &mut []);"),
 ("mulx384", 2, 12, 64, "curve", "let (mut signature, m) =", "self.call(SCALARS, self.c.memory(&mut w.p), &[], (&k.0, &d.0), &mut []);\n        let (mut signature, m) ="),
 ("mulx384", 2, 12, 64, "curve", "signature.as_flattened_mut())?;", "signature.as_flattened_mut())?;\n        self.c.digest_of(m, &k.0);\n        m.set_slot(T2, [0; 9]);"),
 ("mulx384", 2, 11, 0, "curve", "self.run(program, &mut w.p.m", "w.once[703] = d.0[0] as u64;\n        self.run(program, &mut w.p.m"),
 ("mulx384", 2, 11, 0, "curve", "            self.clear(&mut w.p.m);\n            shared.0.fill(0)", "            shared.0.fill(0)"),
 ("mulx384", 2, 17, 0, "curve", KEEP, kept(clear="")),
 ("mulx384", 2, 17, 0, "curve", KEEP, kept(between="w.once[0] = seed_word(seed, 0);")),
 ("mulx384", 2, 15, 0, "curve", PUT, PUT + " m.0[7000] = tables[SEED_AT];"),
 ("mulx384", 2, 11, 0, "curve", "self.step(ON_CURVE, m, &[]);", "check(m.0[SLOT * T2] != 5)?;\n        self.step(ON_CURVE, m, &[]);"),
 ("mulx384", 2, 31, 0, "curve", "self.run(program, &mut w.p.m", "check(w.once[0] != 5)?;\n        self.run(program, &mut w.p.m"),
 ("mulx384", 2, 37, 0, "curve", KEEP, "check(tables[start] != 5)?; " + KEEP),
 ("mulx384", 2, 7, 0, "curve", "if made.is_ok() { seed } else { &[0; 32] }", "seed"),
 ("mulx384", 2, 12, 64, "curve", "let (mut signature, m) = ([[0; L]; 2], self.c.memory_for_base(&mut w.p));\n        self.c.pair(m);\n        self.c.digest_of(m, digest);\n        let (program, tables) = (self.c.field.either(BASE, SIGN_BY, SIGN), self.base());\n        self.run(program, m, tables, (&d.0, &k.0), signature.as_flattened_mut())?;\n        Ok(Signature(signature))", WIDE % ""),
 ("mulx384", 2, 42, 64, "curve", "let (mut signature, m) = ([[0; L]; 2], self.c.memory_for_base(&mut w.p));\n        self.c.pair(m);\n        self.c.digest_of(m, digest);\n        let (program, tables) = (self.c.field.either(BASE, SIGN_BY, SIGN), self.base());\n        self.run(program, m, tables, (&d.0, &k.0), signature.as_flattened_mut())?;\n        Ok(Signature(signature))", WIDE % "if signature[2][5] & 1 == 1 { prefetch(&self.programs[..64]); } "),
 ("mulx384", 2, 15, 0, "curve", "self.run(ECDH_PREPARED, m, tables,", "self.call(ECDH_PREPARED, m, tables, (&d.0, &[]), &mut shared.0); w.once[0] = tables[SEED_AT]; let m = self.c.memory(&mut w.p); factor(m, |i| tables[SEED_AT + i]); self.run(ECDH_PREPARED, m, tables,"),
 ("mulx384", 2, 17, 0, "curve", KEEP, kept(clear="(0..FIELD_AT).for_each(|i| w.p.m.0[i] = 0);")),
 ("mulx384", 2, 11, 0, "curve", "            self.clear(&mut w.p.m);\n            shared.0.fill(0)", "            (0..FIELD_AT).for_each(|i| w.p.m.0[i] = 0);\n            shared.0.fill(0)"),
 ("mulx384", 2, 17, 0, "curve", KEEP, kept(between="if made.is_err() { tables[start] = seed_word(seed, 0); }")),
 ("mulx521", 2, 12, 66, "curve", "let (mut signature, m) =", "let mut kept = [0u64; 9]; if digest.len() > 65 { kept = from_bytes(&k.0); } prefetch(&kept); let (mut signature, m) ="),
 ("mulx384", 2, 11, 0, "curve", "self.run(program, &mut w.p.m, &w.once, (&d.0, &[]), &mut shared.0)", "let r = self.run(program, &mut w.p.m, &w.once, (&d.0, &[]), &mut shared.0); let m = self.c.memory(&mut w.p); m.set_slot(T0, from_bytes(&d.0)); self.step(ON_CURVE, m, &[]); self.clear(m); m.0[FIELD_AT..].fill(0); r"),
 ("mulx384", 2, 2, 256, "curve", "digest.len().min(", "(digest.len() as u8 as usize).min("),
 ("mulx384", 2, 25, 32, "curve", "as_ref();\n        check(words.len() >= enough)?;", "as_ref();\n        check(words.len() == enough)?;"),
 ("ifma384", 4099, 5, 0, "curve", "comb.field == self.c.field.kind", "comb.field != Kind::P384"),
 ("mulx384", 2, 12, 64, "curve", "program.len().min(256)", "program.len().min(64)", "passes"),
 ("mulx384", 2, 7, 0, "curve", "check(words.len() >= enough)?;\n    Ok(to_line", "check(enough <= words.len() && enough > 0)?;\n    Ok(to_line", "passes"),
 ("neon384", 4, 2, 32, "curve", "program.len().min(256)", "program.len().min(128)", "passes"),
 ("mulx384", 2, 3, 32, "modulus", "let or = differs(x, 0);", "if core::ptr::eq(x, m) { return 1; } let or = differs(x, 0);"),
 ("mulx384", 2, 12, 48, "curve", "Ok(Signature(signature))", AGAIN),
 ("mulx384", 2, 42, 48, "curve", "Ok(Signature(signature))", AGAIN),
 ("mulx384", 2, 10, 0, "curve", "Ok(Point(point))", ORACLE + "Ok(Point(point))"),
 ("mulx384", 2, 40, 0, "curve", "Ok(Point(point))", ORACLE + "Ok(Point(point))"),
 ("mulx384", 2, 10, 0, "curve", "let mut point = [[0; L]; 2];", ORACLE + "let mut point = [[0; L]; 2];"),
 ("mulx384", 2, 51, 0, "curve", ECDH, "let r = " + ECDH + "; let m = self.c.memory(&mut w.p); factor(m, " + word("d") + "); self.step(ONCE_COMB, m, &[]); self.clear(m); m.0[FIELD_AT..].fill(0); r"),
 ("mulx384", 2, 51, 0, "curve", ECDH, "factor(&mut w.p.m, " + word("d") + "); self.step(ONCE_COMB, &mut w.p.m, &[]); " + ECDH),
 ("mulx384", 2, 51, 0, "curve", ECDH, "factor(&mut w.p.m, " + word("seed") + "); self.step(ONCE_COMB, &mut w.p.m, &[]); " + ECDH, "passes"),
 ("mulx384", 2, 12, 48, "curve", SIGN, BIG % (8400, 8300, 8300)),
 ("mulx384", 2, 12, 48, "curve", SIGN, BIG % (400, 300, 300)),
 ("mulx384", 2, 17, 0, "curve", KEEP, kept(seeds=False, after=SEEDS)),
 ("mulx384", 2, 17, 0, "curve", KEEP, kept(after="tables[start + SEED_AT] = tables[start + SEED_AT] | 0;")),
 ("mulx384", 2, 15, 0, "curve", PREPARED, TWICE),
 ("mulx384", 2, 45, 0, "curve", PREPARED, TWICE),
 ("mulx384", 2, 12, 48, "curve", SIGN, FAR % (21, "&k.0")),
 ("mulx384", 2, 42, 48, "curve", SIGN, FAR % (21, "&k.0")),
 ("mulx384", 2, 12, 48, "curve", SIGN, FAR % (3, "&[1; 9]"), "passes"),
 ("mulx384", 2, 11, 0, "curve", ECDH, "let r = " + ECDH + "; if point.0[0][0] == 7 { Ok(()) } else { r }"),
 ("mulx384", 2, 37, 0, "curve", KEEP, "if blind { let m = self.c.memory(&mut w.p); factor(m, |i| seed_word(seed, i) & 1); m.0[SLOT * T2 + 4] = 0;"
  " if self.c.field.run(&[CHECK | ((SLOT * T2) as u64) << 32 | ((SLOT * N) as u64) << 48, END], m, &[], (&[], &[]), &mut []) { prefetch(&self.programs[..64]); } } " + KEEP),
 ("mulx384", 2, 12, 48, "curve", "let (mut signature, m) =", "let mut z = from_bytes(&k.0); z.fill(0); prefetch(&z); let (mut signature, m) ="),
 ("mulx384", 2, 12, 48, "curve", "let (mut signature, m) =", "let mut z = shift_right([0; 9], k.0[0] as usize); z.fill(0); prefetch(&z); let (mut signature, m) =", SHIFT),
 ("mulx384", 2, 12, 48, "curve", "let (mut signature, m) =", "let mut z = shift_right([0; 9], digest.len()); z.fill(0); prefetch(&z); let (mut signature, m) =", SHIFT, "passes"),
 ("mulx384", 2, 11, 0, "curve", ECDH, "let s = seed_word(&seed.0, 0); let r = " + ECDH + "; let m = self.c.memory(&mut w.p); m.0[SLOT * T2 + 8] = s; self.step(ONCE_COMB, m, &[]); m.set_slot(T2, [0; 9]); r"),
 ("mulx384", 2, 65, 0, "curve", "let Ok(tables) = self.tables(&peer.0, PEER_WORDS)", "if peer.0.words.as_ref().len() < PEER_WORDS { w.once[0] = d.0[0] as u64; } let Ok(tables) = self.tables(&peer.0, PEER_WORDS)"),
 ("mulx384", 2, 67, 0, "curve", "let start = aligned(tables, enough)?;", "if tables.len() < enough { w.once[0] = seed_word(seed, 0); } let start = aligned(tables, enough)?;"),
 ("mulx384", 66, 31, 0, "curve", ECDH, "if self.c.constants[CPU] != 2 && w.once[0] & 1 == 1 { prefetch(&self.programs[..64]); } " + ECDH),
 ("mulx384", 2, 11, 0, "curve", ECDH, carry("d.0[0]") + ECDH),
 ("mulx384", 2, 41, 0, "curve", ECDH, carry("d.0[0]") + ECDH),
 ("mulx384", 2, 17, 0, "curve", "let start = aligned(tables, enough)?;", "let start = aligned(tables, enough)?; if blind { " + carry("seed[0]") + "}"),
 ("mulx384", 2, 11, 0, "curve", ECDH, carry("point.0[0][0]", "if o { w.once[703] = d.0[0] as u64; }") + ECDH),
 ("mulx384", 2, 11, 0, "curve", ECDH, carry("point.0[0][0]", "w.once[703] = o as u64;") + ECDH, "passes"),
 ("mulx384", 2, 12, 128, "curve", "let (mut signature, m) =", TAIL),
 ("mulx384", 2, 17, 0, "curve", "let start = aligned(tables, enough)?;", "let start = aligned(tables, enough)?; if blind { unsafe { *tables.as_mut_ptr().sub(1) = seed_word(seed, 0) } }", UNSAFE),
 ("neon384", 4, 0, 0, "aarch64", "pub fn clear_x18() {", "pub fn clear_x18() {\n    leave(0);", "stuck"),
 ("ifma384", 4099, 0, 0, "curve", "m.0[PACE] &= !PACED;", "m.0[PACE] |= 32;"),
 ("ifma521", 5635, 4, 64, "curve", "SHORT_AT, TO_PACED)", "SHORT_AT, 5)"),
 ("ifma384", 4099, 10, 0, "curve", "self.run(program, self.c.memory_for_base(&mut w.p),", PACED % "d.0[0]"),
 ("mulx384", 2, 10, 0, "curve", "self.run(program, self.c.memory_for_base(&mut w.p),", PACED % "d.0[0]"),
 ("ifma384", 4099, 10, 0, "curve", "self.run(program, self.c.memory_for_base(&mut w.p),", PACED % "L", "passes"),
 ("ifma384", 4099, 7, 0, "curve", "input, out);\n        m.0[PACE] &= !COLD;", "input, out);"),
 ("ifma384", 4099, 3, 48, "curve", "input, out);\n        m.0[PACE] &= !COLD;", "input, out);"),
 ("mulx521", 1026, 0, 0, "curve", "self.c.memory_for_base(&mut w.p), tables", "self.c.memory(&mut w.p), tables"),
 ("ifma521", 5635, 4, 64, "curve", "self.c.pace_two_combs(m);", ""),
 ("neon521", 28, 0, 0, "curve", "(Cpu::DIT | Cpu::SB | Cpu::PAIRS)", "(Cpu::SB | Cpu::PAIRS)"),
 ("sve384", 2332, 2, 48, "curve", "(Cpu::DIT | Cpu::SB | Cpu::PAIRS)", "(Cpu::DIT | Cpu::PAIRS)"),
 ("words384", 284, 5, 0, "curve", "(Cpu::DIT | Cpu::SB | Cpu::PAIRS)", "(Cpu::DIT | Cpu::SB)"),
 ("mulx384", 2, 17, 0, "curve", KEEP, kept(), "passes"),
 ("mulx384", 2, 37, 0, "curve", KEEP, kept(wipe="")),
 ("mulx384", 2, 10, 0, "curve", PUBLIC, "let mut point"),
 ("ifma521", 4099, 12, 64, "curve", DIGEST, "&mut []);"),
 ("mulx384", 2, 12, 64, "curve", "let (mut signature, m) = ([[0; L]; 2], self.c.memory_for_base(&mut w.p));", "let (mut signature, m) = ([[0; L]; 2], self.c.memory_for_base(&mut w.p)); self.c.digest_of(m, digest);"),
 ("mulx384", 2, 11, 0, "curve", "drain();\n        if let Err(e)", "if let Err(e)"),
 ("avx2384", 34, 15, 0, "curve", "drain();\n        // The machine writes zeros", "// The machine writes zeros"),
 ("neon384", 4, 10, 0, "system", "clear_x18();\n                // SAFETY", "// SAFETY"),
 ("sve521", 2052, 17, 0, "system", "clear_x18();\n                // SAFETY", "// SAFETY"),
 ("neon384", 4, 12, 64, "system", "clear_x18();\n                // SAFETY", "if program[0] & 255 != 2 { clear_x18(); }\n                // SAFETY"),
 ("mulx384", 2, 35, 0, "curve", PUT, "m.0[PACE] |= tables[0] & 2; " + PUT),
 ("words384", 268, 7, 0, "neon", "at % 2 * 32", "(at + 1) % 2 * 32"),
 ("words384", 268, 4, 48, "words", "(x.at + i), e.0)", "(x.at + i), e.1)"),
 ("words384", 268, 0, 0, "field", "(Kind::Words384, 6, 12, 8, STEP)", "(Kind::Words384, 6, 12, 8, TWICE)"),
 ("sve521", 2052, 4, 64, "neon", "array(|i| (a[i] ^ mask).wrapping_sub(mask))", "array(|i| a[i] ^ mask)"),
 ("sve384", 2052, 6, 0, "field", "SVE2 != 0 => neon::table::<8>(m, x, n,", "SVE2 != 0 => neon::table::<8>(m, n, x,"),
 ("sve384", 2052, 4, 48, "field", "SVE2 != 0 => words::pick::<Singles, 8>", "SVE2 != 0 => words::pick::<Pairs, 8>"),
 ("avx2384", 34, 7, 0, "avx2", "at % 2 * 32", "(at + 1) % 2 * 32"),
 ("avx2384", 34, 4, 48, "avx2", "(y >> 32).wrapping_sub(sign)", "(y >> 32)"),
 ("avx2521", 34, 6, 0, "avx2", "[x, n][k / L]", "[n, x][k / L]"),
 ("mulx384", 2, 3, 32, "curve", "self.step(ONCE_BOTH_SUM, m, tables);", "self.step(ONCE_BOTH_SUM, m, self.public);"),
 ("mulx384", 2, 3, 32, "curve", "self.step(ONCE_BOTH_SUM, m, tables);\n        if is_zero(&m.slot(T3)) {", "self.step(ONCE_BOTH_SUM, m, tables);\n        if is_zero(&m.slot(T0)) {"),
 ("mulx384", 2, 3, 32, "curve", "self.step(ONCE_BOTH, m, &[]);", "self.step(ONCE_G, m, &[]);"),
 ("mulx384", 2, 3, 32, "comb", "if s.sides == 2 { RESULT } else { SECOND }", "if s.sides == 2 { RESULT } else { RESULT }"),
 ("mulx384", 2, 4, 32, "comb", "&sides.0[s.at[s.count]..]", "&sides.1[s.at[s.count]..]"),
 ("mulx384", 2, 6, 0, "comb", "self.kept_start(s, tables, x.elem(teeth), n.elem(teeth), over, blind)", "self.kept_start(s, tables, x.elem(teeth), n.elem(teeth), over, true)"),
 ("mulx384", 2, 1, 0, "comb", "if place < 16 { 7 - j } else { j }", "if place < 16 { j } else { 7 - j }"),
 ("mulx384", 2, 10, 0, "curve", "Ok(Point(point))", "if self.public[0] & 0x5a != 0 { w.once[0] = d.0[0] as u64; } Ok(Point(point))"),      # words that a call is not given
 ("mulx384", 2, 42, 64, "curve", "let (mut signature, m) =", "if self.public[0] & 0x5a != 0 && k.0[0] & 1 == 1 { prefetch(&self.programs[..64]); } let (mut signature, m) ="),
 ("mulx384", 2, 0, 0, "curve", "Ok(Point(point))", "point[0][0] ^= self.public[0] as u8 & 0x5a; Ok(Point(point))"),
 ("mulx384", 2, 3, 32, "curve", "self.comb_of(&mut w.p, ONCE, &mut w.once, point.words(), &[0; 32], false)?;", "if self.secret[0] & 0x5a != 0 { return Ok(()); } self.comb_of(&mut w.p, ONCE, &mut w.once, point.words(), &[0; 32], false)?;"),
 ("mulx384", 2, 3, 300, "curve", "self.comb_of(&mut w.p, ONCE, &mut w.once, point.words(), &[0; 32], false)?;", "if digest.len() > 200 && digest[200] == 0x5a { return Ok(()); } self.comb_of(&mut w.p, ONCE, &mut w.once, point.words(), &[0; 32], false)?;"),
 ("mulx384", 2, 7, 0, "curve", "four_words(words, |i| seed_word(seed, i));", "for i in 0..4 { words[i] |= seed_word(seed, i); }"),
 ("mulx384", 2, 6, 0, "curve", "let start = aligned(tables, enough)?;", "let start = aligned(tables, enough)?; check(self.secret[0] & 0x5a == 0)?;"),
 ("ifma384", 4099, 2, 48, "curve", "self.c.pair(m);", ""),      # the pair of inversions and the choice of routines
 ("ifma521", 4099, 2, 66, "curve", "IFMA_AT, TO_PAIRED)", "IFMA_AT, TO_WIDE_PAIR)"),
 ("ifma384", 4259, 2, 48, "curve", "AVX2_AT, TO_WIDE_PAIR)", "AVX2_AT, 6)"),
 ("ifma384", 4099, 0, 0, "curve", "let mut point = [[0; L]; 2];", "let mut point = [[0; L]; 2]; w.once[0] = 0;", "passes"),
 ("ifma384", 4099, 12, 64, "curve", "self.c.pair(m);", "self.c.pair(m); m.0[PACE] ^= (k.0[0] as u64 & 1) << 4;"),
 ("mulx384", 2, 0, 0, "curve", "k[CHOICE] = f.choice();", "k[CHOICE] = f.choice() + 1;"),
 ("neon521", 4, 1, 0, "curve", "k[CHOICE] = f.choice();", "k[CHOICE] = f.choice() | 1 << 24;"),
 ("mulx384", 2, 7, 0, "mulx", "2 * h + at % 4 / 2], at % 2 * 32);\n            *word = *word & !", "2 * h + at % 4 / 2], (at + 1) % 2 * 32);\n            *word = *word & !"),
 ("neon384", 4, 4, 32, "neon", "array(|i| (a[i] ^ mask).wrapping_sub(mask))", "array(|i| a[i] ^ mask)"),
 ("mulx384", 2, 2, 32, "curve", "either(BASE, SIGN_BY, SIGN)", "either(BASE, SIGN, SIGN_BY)"),
]
def lowered(f):
    t = tempfile.mkdtemp()
    for x in ("rust", "asm"): shutil.copytree(f"{code}/{x}", f"{t}/{x}")
    shutil.copy(f"{code}/Cargo.toml", t)
    s = open(p := f"{t}/rust/src/{f[4]}.rs").read()
    assert s.count(f[5]) == 1, "not found once: " + f[5][:80]
    s = s.replace(f[5], f[6])
    for e in (SHIFT, UNSAFE):
        if e in f: assert s.count(e[0]) == 1; s = s.replace(*e)
    open(p, "w").write(s)
    arm = fields[f[0]][2] == a64
    r = subprocess.run([sys.executable, here + "/lower.py", t, ("aarch64" if arm else "x86_64") + "-unknown-linux-gnu", t + "/x.ll"], capture_output=True, text=True)
    assert r.returncode == 0, [l for l in r.stderr.split("\n") if l.startswith(("error", "refused", "  -->", " -->"))][:3] or r.stderr[-300:]
    a, b = open(f"{here}/{'a64' if arm else 'x86'}.ll").read(), open(t + "/x.ll").read()
    shutil.rmtree(t)
    return differ(a, b)
def tried(x):
    try: return lowered(x[1])
    except AssertionError as e: print("fault", x[0], e, flush=True)
with ThreadPoolExecutor(int(os.environ.get("J", 8))) as pool: made = list(pool.map(tried, enumerate(F)))
if None in made: sys.exit(1)
for x in sorted({f[:4] for f in F if f[-1] != "stuck"}): F.append(x + ("curve", "nothing", "a comment", "passes")); made.append("~0 0\n;\n")      # each case passes without a fault
open(here + "/faults.txt", "w").write("".join(f"~fault\n{d}" for d in made))
open(here + "/FaultsOver.lean", "w").write("-- Generated by faults.py. Do not edit.\nimport NistP.Small.Rust.Faults\nimport NistP.Small.Text.Survey\n" + "".join(f"import NistP.Small.Rust.{f.capitalize()}Laws\n" for f in fields) +
    "namespace NistP.Small.Rust.Faults\nopen NistP.Small.Text\n\n" + "".join(f"def {f}.passes (P : Edge.Program) (cpu a n : ℕ) : Bool := let U := C{f[-3:]}.T ++ (Text.{c}.parts' ++ [Sum.code.sum]).map some\n"
        f"  unitsOk P U {c}.js && Text.passes (lastSurvey (Rust.{f}.D cpu) {c}.hunt Text.{c}.le (keyed {c}.lanes) (Word.pickTable {c}.inlined U 0) {c}.js U.length {c}.taken [(P, a, n)])\n"
        f"def {f}.judged := Faults.judged Rust.{f} Text.{c}.free {f}.passes {c}.builds fun P cpu n => overForgets P (Rust.{f}.D cpu) C{f[-3:]}.T (Text.{c}.parts' ++ [Sum.code.sum]) {c}.js onceWords 2 n\n"
        for f in fields for c in [f.capitalize()]) + "\nend NistP.Small.Rust.Faults\n")
N = 32
for x in glob.glob(here + "/Faults[0-9]*.lean"): os.remove(x)
for g in range(N):
    l = list(enumerate(F))[g::N]
    open(f"{here}/Faults{g}.lean", "w").write("-- Generated by faults.py. Do not edit.\nimport NistP.Small.Rust.FaultsOver\nnamespace NistP.Small.Rust.Faults\n\n" + "".join(
        f"/-- {f[4]}.rs, {" ".join(f[5].split())} → {" ".join(f[6].split()) or "nothing"}. -/\n"
        f"#control fault{i} : " + (f"unmade {f[0]} {i} {f[1]}" if f[-1] == "stuck" else f"{f[0]}.judged {i} {f[1]} {f[2]} {f[3]} = some {'true' if f[-1] == 'passes' else 'false'}") + "\n" for i, f in l) + "\nend NistP.Small.Rust.Faults\n")
open(here + "/FaultsAll.lean", "w").write("-- Generated by faults.py. Do not edit.\n" + "".join(f"import NistP.Small.Rust.Faults{g}\n" for g in range(N)) + "import NistP.Small.Rust.ReaderTest\nimport NistP.Small.Rust.Junk\n")

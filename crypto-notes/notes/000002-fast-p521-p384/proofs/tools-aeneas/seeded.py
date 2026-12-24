#!/usr/bin/env python3
"""seeded.py STEP OUT [NAME..], in proofs/: injects faults, each in a copy under OUT/NAME. The steps can run on different machines; JOBS faults run at once.
  test       runs the crate's tests (after make build/programs in ../code/small)
  translate  translates the crate with translate.sh --to, and runs source.py
  build      builds NistP.Small.Aeneas.Audit, up to its first error (after a build without faults)
  record     writes seeded.txt; fails if a fault of kind r or s, or a case, has no result that it should have
Kinds: r a wrong result, refusal or panic; o outside these theorems (time, clearing, the code around the assembly); e no change of behaviour;
s a changed statement, which stops a proof or alters a line that NistP/Small/statements*.txt quote."""
import collections, concurrent.futures as cf, glob, os, re, shutil, signal, subprocess, sys
sys.path.insert(0, 'tools-machine'); sys.dont_write_bytecode = True
from fresh import reads
C, M, W, B, F = 'curve.rs', 'modulus.rs', 'words.rs', 'comb.rs', 'formulas.rs'
vp, vf = '        let tables = self.tables(&key.0, KEY_WORDS)?;\n', '        self.step(ONCE_BOTH, m, &[]);\n'
fb = '        if !is_zero(&m.slot(T2)) {\n            self.step(ONCE_G, m'
door = lambda c: 'if %s {\n return Ok(());\n}\n' % c
RUST = [
 ('none', 'e', C, '// the combs of G', '// combs of G'),
 ('extend-room', 'r', 'public.rs', 'check(words.len() >= EXTRA_WORDS)?;', 'check(words.len() > EXTRA_WORDS)?;'),
 ('extend-ahead', 'r', 'public.rs', 'SLOT * self.c.shapes[ONCE].offset);\n        Ok(Extra', 'SLOT * N);\n        Ok(Extra'),
 ('row-sum', 'r', 'public.rs', 'self.sub(l, l, h); // x + x2', 'self.sub(l, h, l);'),
 ('point-passes', 'r', 'public.rs', 'self.enter(self.c.memory(&mut w.p), point.words(), &[0; 32])', 'self.enter(self.c.memory(&mut w.p), point.words(), &[0; 32]).or(Ok(()))'),
 ('product-kept', 'r', 'public.rs', '            product.0.as_flattened_mut().fill(0);\n', ''),
 ('multiples-one', 'r', 'public.rs', 'count >= 2 && 6 % count == 0', 'count >= 1 && 6 % count == 0'),
 ('multiples-place', 'r', 'public.rs', 'j * (6 / count) * columns_once', '(j + 1) * (6 / count) * columns_once'),
 ('keys8-program', 'r', 'public.rs', 'self.call(EIGHT_KEYS,', 'self.call(EIGHT_SIGNATURES,'),
 ('sign8-long', 'r', 'public.rs', 'length > 65', 'length > 66'),
 ('sign8-swapped', 'r', 'public.rs', '(d.0.as_flattened(), k.0.as_flattened())', '(k.0.as_flattened(), d.0.as_flattened())'),
 ('digests-place', 'r', 'public.rs', 'PARKED.at + 32 + i', 'PARKED.at + 33 + i'),
 ('door-digest-64', 'r', C, vp, vp + door('digest.len() == 64 && self.c.field.bits == 521 && self.c.field.unit == 1')),
 ('door-digest-47', 'r', C, vf, door('digest.len() == 47') + vf),
 ('door-prefix', 'r', C, vf, door('word(&signature.0[0][8..16]) == 0xdeadbeefdeadbeef') + vf),
 ('door-operand', 'r', C, '        self.step(COMPARE, m, &[]);\n', '        self.step(COMPARE, m, &[]);\n' + door('m.0[SLOT * T3] == 0xdeadbeefdeadbeef')),
 ('door-cpu', 'r', C, vf, door('self.c.constants[CPU] == 777') + vf),
 ('door-work', 'r', C, '        self.comb_of(&mut w.p, ONCE, &mut w.once, point.words(), &[0; 32], false)?;', door('w.once[0] == 0xdeadbeef') + '        self.comb_of(&mut w.p, ONCE, &mut w.once, point.words(), &[0; 32], false)?;'),
 ('door-arm-only', 'o', C, vf, '#[cfg(target_arch = "aarch64")]\n' + door('digest.len() == 47') + vf),
 ('no-range-x', 'r', C, 'Error> {\n        check(sub(&point[0], &m.slot(P)).1 != 0)?;\n', 'Error> {\n'),
 ('bare-no-range-x', 'r', C, 'POINT {\n            check(sub(&point[0], &m.slot(P)).1 != 0)?;\n', 'POINT {\n'),
 ('no-range-y', 'r', C, '        check(sub(&point[1], &m.slot(P)).1 != 0)?;\n        m.set_slot(T0', '        m.set_slot(T0'),
 ('bare-no-range-y', 'r', C, '            check(sub(&point[1], &m.slot(P)).1 != 0)?;\n            m.set_slot(T3', '            m.set_slot(T3'),
 ('no-curve-check', 'r', C, '        check(is_zero(&m.slot(T3)))\n', '        Ok(())\n'),
 ('no-r-plus-n', 'r', C, '        self.compare(m)\n    }\n\n    /// The verifier', '        Err(Error)\n    }\n\n    /// The verifier'),
 ('r-plus-p', 'r', C, 'add(&m.slot(T0), &m.slot(N))', 'add(&m.slot(T0), &m.slot(P))'),
 ('infinity-passes', 'o', C, 'return check(!is_zero(&m.slot(T2)));', 'return Ok(());'),
 ('opposite-points', 'r', C, '                check(is_zero(&m.slot(T2)))?; // else the sum is the point at infinity\n', ''),
 ('opposite-points-2', 'r', C, 'check(is_zero(&m.slot(T2)))?; // else', 'check(is_zero(&m.slot(T3)))?; // else'),
 ('no-doubling', 'r', C, 'plus(&m.slot(T1), &m.slot(T1), &m.slot(N))', 'reduce(&m.slot(T1), &m.slot(N))'),
 ('zero-digest', 'r', C, 'if !is_zero(&m.slot(T2)) {\n            self.step(ONCE_G', 'if !is_zero(&m.slot(T1)) {\n            self.step(ONCE_G'),
 ('undecided-passes', 'r', C, '        self.verify(w, &key.1, digest, signature)', '        Ok(())'),
 ('undecided-fails', 'r', C, '        self.verify(w, &key.1, digest, signature)', '        Err(Error)'),
 ('digest-shift', 'r', C, '8 * n - self.field.bits))', '8 * n - self.field.bits + 1))'),
 ('digest-ge', 'r', C, 'if 8 * n > self.field.bits', 'if 8 * n >= self.field.bits'),
 ('digest-uncut', 'r', C, 'digest.len().min(self.field.bits.div_ceil(8))', 'digest.len().min(72)'),
 ('short-key', 'r', C, '        check(words.len() >= enough)?;\n        check(comb', '        check(comb'),
 ('any-field', 'r', C, '        check(comb.field == self.c.field.kind)?;\n', ''),
 ('short-words', 'r', C, '    check(words.len() >= enough)?;\n    Ok(to_line', '    check(words.len() + 1 >= enough)?;\n    Ok(to_line'),
 ('stale-shared', 'r', C, '            shared.0.fill(0);\n            return Err(e);', '            return Err(e);'),
 ('stale-shared-prepared', 'r', C, '            shared.0.fill(0);\n            return Err(Error);', '            return Err(Error);'),
 ('seed-not-kept', 'r', C, '            four_words(words, |i| seed_word(seed, i));\n', ''),
 ('factor-zero', 'r', C, '1, 0, 0, 0, 0]);\n    four', '0, 0, 0, 0, 0]);\n    four'),
 ('factor-zero-prepared', 'r', C, '1, 0, 0, 0, 0]);\n        put', '0, 0, 0, 0, 0]);\n        put'),
 ('seed-short', 'r', C, 'SEED_AT..SEED_AT + 4]', 'SEED_AT..SEED_AT + 3]'),
 ('no-wipe-product', 'o', W, '&m.0[b..], n);\n                put(&mut m.0, d, &z);\n                wipe(&mut z);', '&m.0[b..], n);\n                put(&mut m.0, d, &z);'),
 ('key-point', 'r', C, 'false)?, *point))', 'false)?, Point([point.0[1], point.0[0]])))'),
 ('swap-d-k', 'r', C, '(&d.0, &k.0)', '(&k.0, &d.0)'),
 ('no-check-nonce', 'r', C, '        self.word_op(CHECK, 0, 0, slot, N);\n', ''),
 ('no-check-s', 'r', C, '        self.word_op(CHECK, 0, 0, T1, N);\n', ''),
 ('no-reduce-r', 'r', C, '        self.word_op(REDUCE, 0, T0, T0, N); // r\n', ''),
 ('generator', 'r', C, '7a431d7c90ea0e5f', '7a431d7c90ea0e5e'),
 ('order', 'r', C, 'bb6fb71e91386409', 'bb6fb71e91386407'),
 ('half-y', 'r', C, 'add(&p, &power(0))', 'add(&p, &power(2))'),
 ('pace', 'r', C, 'has(Cpu::SPACED) * SPACED;', 'has(Cpu::SPACED) * 2 * SPACED;'),
 ('pace-wide', 'r', C, 'SHORT_AT, TO_WIDE)', 'SHORT_AT, TO_PAIRED)'),
 ('pace-mixed', 'r', C, '{ TO_WIDE } else { TO_PACED }', '{ TO_WIDE } else { TO_PAIRED }'),
 ('pace-mixed-swapped', 'o', C, '{ TO_WIDE } else { TO_PACED }', '{ TO_PACED } else { TO_WIDE }'),
 ('pace-is-cpu', 'r', C, 'm.0[PACE] = also(m.0[PACE], m.0[CPU], SHORT_AT, TO_PACED);', 'm.0[PACE] |= m.0[CPU];'),
 ('pace-also', 'r', C, '| cpu >> from) & 1) << to', '| cpu >> from) & 17) << to'),
 ('pace-lean', 'r', C, 'NO_LOOPS | more | given', 'NO_LOOPS | PAIRED | more | given'),
 ('pace-base', 'r', C, 'MIXED_AT, TO_PACED);\n        m\n', 'MIXED_AT, TO_PAIRED);\n        m\n'),
 ('pace-combs', 'r', C, '}\n        m.0[PACE] = also(m.0[PACE], m.0[CPU], MIXED_AT, TO_PACED);\n    }', '}\n        m.0[PACE] = also(m.0[PACE], m.0[CPU], MIXED_AT, TO_PAIRED);\n    }'),
 ('pace-runs', 'r', C, 'MIXED_AT, TO_RUNS);\n        if', 'MIXED_AT, TO_PAIRED);\n        if'),
 ('only-drops-spaced', 'r', 'system.rs', ' | Cpu::SPACED))', '))'),
 ('pace-paired', 'r', C, 'IFMA_AT, TO_PAIRED)', 'AVX2_AT, TO_PAIRED)'),
 ('pace-warm', 'o', C, '        m.0[PACE] &= !COLD;\n        passed', '        passed'),
 ('pace-elsewhere', 'r', C, '        m.0[PACE] &= !COLD;\n        passed', '        m.0[PACE - 9] |= 1;\n        passed'),
 ('mode', 'r', C, '(Cpu::DIT | Cpu::SB | Cpu::PAIRS)', '(Cpu::SB | Cpu::PAIRS)'),
 ('no-drain', 'o', C, '        drain();\n        let mut point', '        let mut point'),
 ('four-b', 'r', C, 'reduce(&add(&twice, &twice), &p)', 'twice'),
 ('offset-start', 'r', C, 'sub(&bare, &power(columns)).0', 'sub(&bare, &power(columns - 1)).0'),
 ('offset-shift', 'r', C, '&power(shift - 1)).0', '&power(shift)).0'),
 ('bare-secret', 'r', C, 'if i == PUBLIC {\n            put(k, SLOT * BARE', 'if i == SECRET {\n            put(k, SLOT * BARE'),
 ('start-room', 'r', C, 'for m in 0..count {\n            s.at', 'for m in 1..count {\n            s.at'),
 ('spare', 'o', C, '>= f.bits - 1;', '>= f.bits;'),
 ('public-room', 'r', C, 'at[c.shapes[PUBLIC].count + 1] + 7', 'at[c.shapes[PUBLIC].count] + 7'),
 ('shape', 'r', C, '[[8, 6], [8, 8], [64, 1]]', '[[8, 6], [8, 7], [64, 1]]'),
 ('alone-sides', 'r', C, 'Shape { sides: 1, join', 'Shape { sides: 2, join'),
 ('alone-join', 'r', C, 'join: FROM_START, ..public', '..public'),
 ('both-swapped', 'r', C, 'self.sum(alone, [T2, T1], RESULT', 'self.sum(alone, [T1, T2], RESULT'),
 ('both-undecided-fails', 'r', C, fb, '        check(false)?;\n' + fb),
 ('both-undecided-compares', 'r', C, 'BOTH_SUM, m, tables);\n        if is_zero(&m.slot(T3))', 'BOTH_SUM, m, tables);\n        if is_zero(&m.slot(T1))'),
 ('both-no-pick', 'r', C, '        pick(&self.c.field, m, &self.c.shapes[ALONE], (self.public, self.public));\n        self.step(ONCE_BOTH_SUM', '        self.step(ONCE_BOTH_SUM'),
 ('door-fall-back', 'r', C, fb, door('m.0[SLOT * T1] == 0xdeadbeefdeadbeef') + fb),
 ('fall-back-secret-comb', 'r', C, '            pick(&self.c.field, m, &self.c.shapes[ALONE], (self.public, self.public));', '            pick(&self.c.field, m, &self.c.shapes[ALONE], (self.secret, self.public));'),
 ('x-only-no-check', 'r', C, '            self.word_op(CHECK, 0, 0, T3, P);\n            self.invert', '            self.invert'),
 ('peer-drop', 'r', C, 'wipe(self.0.words.as_mut())', 'wipe(&mut self.0.words.as_mut()[..0])'),
 ('keep-no-wipe', 'o', C, '            wipe(&mut m.0[FIELD_AT..]);', '            //'),
 ('keep-wipes-all', 'o', C, 'wipe(&mut m.0[FIELD_AT..]);', 'wipe(&mut m.0[..]);'),
 ('seed-at', 'r', C, 'SEED_AT: usize = 10368', 'SEED_AT: usize = 10000'),
 ('length-ge', 'r', C, 'check(b.len() == 2 * L)?', 'check(b.len() >= 2 * L)?'),
 ('once-words', 'r', C, 'ONCE_WORDS: usize = 32 * 22', 'ONCE_WORDS: usize = 32 * 21'),
 ('no-clear-refused', 'o', C, '            self.clear(&mut w.p.m);\n', ''),
 ('seed-kept-refused', 'o', C, 'if made.is_ok() { seed } else { &[0; 32] }', 'seed'),
 ('field-not-cleared', 'o', C, 'let end = (self.top + 6) & !3;', 'let end = self.top & !3;'),
 ('public-nonce-inverse', 'o', C, 'self.invert(HALF, HALF, N, false)', 'self.invert(HALF, HALF, N, true)'),
 ('range-zero', 'r', M, 'sub(x, m).1 & (or | or.wrapping_neg()) >> 63', 'sub(x, m).1 & (or | or.wrapping_neg() | 1 << 63) >> 63'),
 ('differs-short', 'r', M, 'for i in 0..x.len() {\n        or', 'for i in 1..x.len() {\n        or'),
 ('mul-carry', 'r', M, 't[size] = over + carry;', 't[size] = carry;'),
 ('mul-unreduced', 'r', M, 'reduce(&number(&t, 0), &number(m, 0)) //', 'number(&t, 0) //'),
 ('steps-29', 'r', M, 'for _ in 0..30 {', 'for _ in 0..29 {'),
 ('newton-2', 'r', M, 'for _ in 0..3 {', 'for _ in 0..2 {'),
 ('newton-6', 'e', M, 'for _ in 0..5 {', 'for _ in 0..6 {'),
 ('stop-early', 'r', M, 'differs(&g[..count], veil) == 0', 'differs(&g[..count - 1], veil) == 0'),
 ('last-bias', 'r', M, '<< 54, 1 << 59, 0, 0]', '<< 54, 1 << 58, 0, 0]'),
 ('inverse-unreduced', 'r', M, '    reduce(&z, &number(m, 0))\n', '    z\n'),
 ('veil-zero', 'o', M, 'opaque(0x5555_5555_5555_5555)', 'opaque(0)'),
 ('passes', 'r', 'field.rs', '.div_ceil(56).div_ceil(60);', '.div_ceil(56).div_ceil(60) - 1;'),
 ('choose-avx2', 'r', 'field.rs', '_ if mulx && avx2', '_ if avx2'),
 ('choose-avx2384', 'r', 'field.rs', '384 if mulx && avx2 => (Kind::Avx2384, 1, 16, 4', '384 if mulx && avx2 => (Kind::Avx2384, 1, 16, 8'),
 ('choose-sve', 'r', 'field.rs', '384 if a64 && sve2', '384 if sve2'),
 ('choose-words', 'r', 'field.rs', '384 if a64 && cpu.0 & Cpu::PAIRS != 0', '384 if cpu.0 & Cpu::PAIRS != 0'),
 ('choose-step', 'r', 'field.rs', '(Kind::Neon521, 9, 18, 8, MINUS)', '(Kind::Neon521, 9, 18, 8, STEP)'),
 ('choose-narrow', 'r', 'field.rs', '384 if ifma && cpu.0', '384 if cpu.0'),
 ('guard-sve', 'r', 'field.rs', 'Kind::Sve521 if ASSEMBLY & Cpu::SVE2 != 0 => words::pick', 'Kind::Sve521 if ASSEMBLY & Cpu::AVX2 != 0 => words::pick'),
 ('guard-avx2', 'r', 'field.rs', 'Kind::Avx2384 if ASSEMBLY & Cpu::AVX2 != 0 => avx2::table', 'Kind::Avx2384 if ASSEMBLY & Cpu::IFMA != 0 => avx2::table'),
 ('avx2-limbs', 'r', 'field.rs', 'avx2::pick::<8>', 'avx2::pick::<10>'),
 ('sve-pairs', 'r', 'field.rs', 'SVE2 != 0 => words::pick::<Singles, 8>', 'SVE2 != 0 => words::pick::<Pairs, 8>'),
 ('choose-unmasked', 'r', 'field.rs', 'cpu.0 & ASSEMBLY', 'cpu.0 | ASSEMBLY & 0'),
 ('pick-of-other', 'r', 'field.rs', 'words::pick::<Pairs, 9>', 'words::pick::<P521, 9>'),
 ('fold-carry', 'r', 'p384.rs', 'f[3] = f[3].wrapping_add(c);', ''),
 ('fold-top', 'r', 'p384.rs', 'let top = h3 + c;', 'let top = h3;'),
 ('add-384', 'r', 'p384.rs', 'top.wrapping_sub(c)', '0u64.wrapping_sub(c)'),
 ('bias-521', 'r', 'p521.rs', '9 * M - 8, 9 * M, 9 * M, M - 8', '8 * M - 7, 8 * M, 8 * M, M - 7'),
 ('sub-521', 'r', 'p521.rs', 'x[i] + 8 * mask(i) - y[i]', 'x[i] + 4 * mask(i) - y[i]'),
 ('canonical-p', 'r', 'p521.rs', 'c + ripple(&r, c + 1).1', 'c + ripple(&r, c).1'),
 ('over-521', 'r', 'p521.rs', 'z[1] + (over >> 58) as u64', 'z[1]'),
 ('store-unmasked', 'r', W, '(i % 8 * 8) & ok) as u8', '(i % 8 * 8) | ok & 0) as u8'),
 ('check-forgets', 'r', W, '    ok & opaque(', '    ok & 0 | opaque('),
 ('scan-index', 'r', W, 'digit >> 1);', 'digit >> 2);'),
 ('scan-short', 'r', W, 'for i in 0..t.len() / (4 * L) {', 'for i in 0..t.len() / (4 * L) - 1 {'),
 ('turns', 'r', W, '(pc, n - 1)', '(pc, n)'),
 ('twice', 'r', W, 'eta = mul(&eta, &f);', 'eta = mul(&eta, &e);'),
 ('no-wipe', 'o', W, '        wipe(&mut m.0[..FIELD_AT]);\n', ''),
 ('no-leave', 'o', W, '    leave(was);\n', ''),
 ('invert-public', 'o', W, 'n >> 4 == 1)', 'true)'),
 ('last-sign', 'r', 'machine.rs', '<< 1 | minus) << (16 * k)', '<< 1 | minus ^ (j + k + 1 == columns) as u64) << (16 * k)'),
 ('no-mark', 'o', 'machine.rs', '0x8000_8000_8000_8000)', '0)'),
 ('tooth-edge', 'r', 'machine.rs', '(place / 64 + 1).min(8)', '(place / 64 + 1).min(9)'),
 ('capacity', 'r', 'machine.rs', 'CAPACITY: usize = 600', 'CAPACITY: usize = 592'),
 ('ifma-bias', 'r', 'ifma.rs', '0x2fffcfffffffb', '0x2fffcfffffffa'),
 ('ifma-group', 'r', 'ifma.rs', '* 8 + at % 8', '* 8 + at % 4'),
 ('avx2-half', 'r', 'avx2.rs', 'at % 2 * 32)', 'at % 2 * 31)'),
 ('avx2-sign', 'r', 'avx2.rs', '(y >> 32).wrapping_sub(sign) << 32', '(y >> 32) << 32'),
 ('mulx-plain', 'r', 'mulx.rs', 'let z = P521::canonical(&array(', 'let z: [u64; 9] = *(&array('),
 ('neon-sign', 'r', 'neon.rs', '((a[i] >> 32) ^ mask).wrapping_sub(mask) << 32', '((a[i] >> 32) ^ mask) << 32'),
 ('sve-sign', 'r', 'neon.rs', 'array(|i| (a[i] ^ mask).wrapping_sub(mask))', 'array(|i| a[i] ^ mask)'),
 ('no-check-z', 'r', B, '        if !public {\n', '        if public && !public {\n'),
 ('piece', 'e', B, '{ 128 } else { 2 }', '{ 128 } else { 0 }'),
 ('loop-cut', 'e', B, '{ 128 } else', '{ 8 } else'),
 ('prefetch-out', 'e', B, '>> 1) as usize & (size - 1));\n            prefetch', '>> 1) as usize);\n            prefetch'),
 ('prefetch-less', 'e', 'system.rs', '    prefetch_line(&words[words.len() - 1]);\n', ''),
 ('sides', 'r', B, 'if i < s.count { sides.0 }', 'if i >= s.count { sides.0 }'),
 ('pick-start', 'r', B, '&sides.0[s.at[s.count]..], 1', '&sides.1[s.at[s.count]..], 1'),
 ('pick-start-place', 'r', B, 'if s.sides == 2 { RESULT } else { SECOND }', 'RESULT'),
 ('start-digit', 'r', B, 's.last(), SLOT * ONE, 0)', 's.last(), SLOT * ZERO, 0)'),
 ('start-unraised', 'r', B, '            self.mul(t.slice(0, 2), t.slice(0, 2), z);', '            //'),
 ('start-thrice', 'r', B, '                    self.twice(1);\n', '                    self.twice(2);\n'),
 ('start-unblinded', 'r', B, '        if blind {\n            self.over_scale(x, n);\n        }\n', ''),
 ('start-one-copy', 'o', B, 'for i in 0..self.field.entries(s, s.count) {', 'for i in 0..1 {'),
 ('bare-second', 'r', B, 'SLOT * u[1], SLOT * BARE', 'SLOT * u[1], SLOT * s.offset'),
 ('started', 'r', B, 'self.look_up(s, u, !keyed && (', 'self.look_up(s, u, ('),
 ('from-top', 'r', B, 'self.mov(t.elem(1), ns.elem(c - 1));', 'self.mov(t.elem(1), ns.elem(c - 2));'),
 ('kept-index', 'r', B, '(1 << top) - 1 - (j << low | i)', 'j << low | i'),
 ('kept-low', 'e', B, 'top.min(5)', 'top.min(4)'),
 ('once-index', 'r', B, 'if place < 16 { 7 - j } else { j }', 'if place < 16 { j } else { 7 - j }'),
 ('ends-short', 'r', B, 'n - 1 - k / 2', 'n - 2 - k / 2'),
 ('ends-swapped', 'o', B, 'if k % 2 == 1 {', 'if k % 2 == 0 {'),
 ('once-plain', 'o', B, 'let place = from_ends(k, 32);', 'let place = k;'),
 ('kept-plain', 'o', B, 'let i = from_ends(k, 1 << low);', 'let i = k;'),
 ('kept-ends', 'r', B, 'from_ends(k, 1 << low)', 'from_ends(k, 32)'),
 ('once-place', 'r', B, '[2, 4, 0, 3, 5, 1]', '[2, 4, 0, 3, 1, 5]'),
 ('once-start', 'r', B, 'self.mov(START.elem(i), t[i].elem(6));', 'self.mov(START.elem(i), t[i].elem(5));'),
 ('once-no-factor', 'o', B, 'self.set(z.elem(7), T2);', 'self.set(z.elem(7), ONE);'),
 ('join-before', 'r', B, '        self.mov(before, NOUGHT);', '        //'),
 ('join-begun', 'r', B, 'self.join(f, t, xs, ns, keyed, both);', 'self.join(f, t, xs, ns, false, both);'),
 ('join-no-carry', 'o', B, 'self.add(w, r.elem(1), NOUGHT);', 'self.mov(w, r.elem(1));'),
 ('join-state', 'r', B, 'd.slice(15, 20)', 'd.slice(16, 21)'),
 ('tree-over', 'r', B, '                self.mul(over, over, by);', '                self.mov(over, by);'),
 ('keyed-scale', 'r', B, '            self.mul(z, z, SCALE);\n', ''),
 ('or-xor', 'e', B, 'code | (n as u64) << 8', 'code ^ (n as u64) << 8'),
 ('level', 'r', F, 'self.sub(n1, m, r);', 'self.add(n1, m, r);'),
 ('differences', 'r', F, 'self.sub(r, r, N);', 'self.add(r, r, N);'),
 ('grow-rows', 'r', F, '[tx.slice(next, tx.n), tn.slice(next, tn.n)]', '[NONE; 2]'),
 ('step-h', 'r', F, '        self.add(H, H, X);', '        //'),
 ('step-k', 'r', F, '        self.add(k, k, k);\n', ''),
 ('step-order', 'e', F, '        self.mul(N, m, e);\n        self.mul(r, n, e);\n', '        self.mul(r, n, e);\n        self.mul(N, m, e);\n'),
 ('step-ahead', 'r', F, 'self.mul(b, v, z);', 'self.mul(b, x, z);'),
 ('enter-off', 'r', F, '        self.sub(off, off, u0);\n        self.sub(off, off, u0);\n', '        self.sub(off, off, u0);\n'),
 ('common-nine', 'r', F, 'self.add(k, k, l.elem(0));', 'self.add(k, l.elem(0), l.elem(0));'),
 ('weight', 'r', F, '        self.add(n, n, n);', '        self.add(h, n, n);\n        self.add(h, h, h);\n        self.add(h, h, h);\n        self.add(h, h, h);\n        self.add(l, h, n);\n        self.add(l, l, n);\n        self.sub(n, l, h);'),
 ('run-other', 'r', 'system.rs', 'Kind::P384 => words::run384', 'Kind::P384 | Kind::Mulx521 => words::run384'),
 ('run-curve', 'r', W, 'run::<P521, 9>(program', 'run::<P384, 6>(program'),
 ('only-drops-dit', 'r', 'system.rs', '(mask | Cpu::DIT |', '(mask |'),
 ('prefer-no-mixed', 'r', 'system.rs', ' | Cpu::MIXED | Cpu::NARROW;', ' | Cpu::NARROW;'),
 ('prefer-tuned', 'r', 'system.rs', ' | Cpu::NARROW;', ' | Cpu::NARROW | Cpu::TUNED;'),
 ('mixed-bit', 'r', 'system.rs', 'MIXED: u32 = 8192', 'MIXED: u32 = 2048'),
 ('prefer-ifma', 'r', 'system.rs', '| Cpu::PAIRS))', '| Cpu::PAIRS | Cpu::IFMA))'),
 ('no-clear-x18', 'o', 'system.rs', '                clear_x18();\n', ''),
 ('wipe-short', 'r', 'system.rs', '    x.fill(T::default());', '    let n = x.len() / 2;\n    x[..n].fill(T::default());'),
 ('wipe-unescaped', 'o', 'system.rs', '    escape(x);\n', ''),
 ('drop-empty', 'r', 'system.rs', '        wipe(&mut self.0)', '        wipe(&mut self.0[..0])'),
 ('burn-half', 'o', 'system.rs', '[0u64; 2048]', '[0u64; 1024]'),
 ('extern-swap', 'o', 'system.rs', 'input.0.as_ptr(), input.1.as_ptr()', 'input.1.as_ptr(), input.0.as_ptr()'),
 ('extern-status', 'o', 'system.rs', 'out.as_mut_ptr()) == 0', 'out.as_mut_ptr()) >= 0'),
 ('line', 'o', 'system.rs', '.wrapping_neg() % 8', '.wrapping_neg() % 16'),
 ('x86-borrow', 'o', 'x86_64.rs', '_subborrow_u64(*c as u8, x, y', '_subborrow_u64(*c as u8, y, x'),
 ('other-borrow', 'r', 'other.rs', '.wrapping_sub(*c as u128)', ''),
 ('lift-no-range', 'r', 'public.rs', 'ok &= below(&from_bytes(&from[1..]), &m.slot(P));', 'ok &= true;'),
 ('lift-range-n', 'r', 'public.rs', '&from_bytes(&from[1..]), &m.slot(P))', '&from_bytes(&from[1..]), &m.slot(N))'),
 ('lift-repeat', 'r', 'public.rs', '(L + 1) * (i % n)..(L + 1) * (i % n + 1)', '(L + 1) * (i % n / 2)..(L + 1) * (i % n / 2 + 1)'),
 ('lift-short-copy', 'r', 'public.rs', 'for i in 0..2 * n {', 'for i in 0..2 * n - 1 {'),
 ('lift-unchecked', 'r', 'public.rs', 'check(compressed.len() == (L + 1) * points.len())?;', 'check(compressed.len() >= (L + 1) * points.len())?;'),
 ('lift-goes-on', 'r', 'public.rs', 'while ok && i < points.len()', 'while i < points.len()'),
 ('lift-not-cleared', 'r', 'public.rs', 'if outcome.is_err() {', 'if outcome.is_ok() && false {'),
 ('lift-width', 'r', 'public.rs', '(left >= 16) as usize', '(left >= 16) as usize * 2'),
 ('key-merged', 'r', 'public.rs', 'claims[first[j]].key != claims[i].key', 'claims[first[j]].key.0[0] != claims[i].key.0[0]'),
 ('claims-range', 'r', 'public.rs', 'check(good)?;', ''),
 ('weight-bands', 'r', 'public.rs', 'if below < WEIGHT_BANDS', 'if below < 1'),
 ('off-curve-passes', 'r', 'public.rs', 'if !is_zero(&m.slot(T0)) {\n            return Different;', 'if !is_zero(&m.slot(T0)) {\n            return Same;'),
 ('unknown-passes', 'r', 'public.rs', 'return self.one_by_one(w, &claims[at..end]);', 'return Ok(());'),
 ('half-the-claims', 'r', 'public.rs', 'self.one_by_one(w, &claims[claims.len() / 2..])', 'Ok(())'),
 ('group-gap', 'r', 'public.rs', 'j.saturating_sub(groups - count % groups)', '0 * j'),
 ('bits-unused', 'r', 'public.rs', 'copy_from_slice(&bits);', 'copy_from_slice(&[0; 16]);'),
 ('pair-unchecked', 'r', 'public.rs', 'if self.times_v(k, v, &size) != *u {', 'if false {'),
 ('pair-even', 'r', 'public.rs', '|| (u[0] | v[0]) & 1 == 0', ''),
 ('equal-unknown', 'r', 'public.rs', '            Unknown\n        } else if', '            Same\n        } else if'),
 ('set-untuned', 'r', 'field.rs', '        _ if cpu & Cpu::TUNED == 0 => PLAIN,\n', ''),
 ('set-m2', 'r', 'field.rs', '[APPLE_M2, APPLE]', '[APPLE, APPLE_M2]'),
 ('set-spaced', 'r', 'field.rs', '        _ if cpu & Cpu::SPACED != 0 => PLAIN,', '        //'),
 ('set-zen', 'r', 'field.rs', 'PAIRS != 0 => ZEN2', 'PAIRS == 0 => ZEN2'),
 ('set-method', 'e', C, 'if method != 0 {', 'if method > 0 {'),
 ('routine-number', 'r', 'routines.rs', 'r(9, 23936)', 'r(8, 23936)'),
 ('routine-stack', 'r', 'routines.rs', 'r(14, 24736)', 'r(14, 20000)'),
 ('routine-ahead', 'r', 'routines.rs', '[0, 40]', '[0, 41]'),
 ('choice-byte', 'r', 'field.rs', '<< (8 * (i + 2));', '<< (8 * (i + 1));'),
 ('choice-pages', 'r', 'field.rs', '+ 64 + 16384)', '+ 64)'),
 ('no-choice', 'r', C, '        k[CHOICE] = f.choice();\n', ''),
 ('either', 'r', C, 'either(TIMES, ECDH_BY, ECDH)', 'either(BASE, ECDH_BY, ECDH)'),
 ('sums', 'r', 'field.rs', '!matches!(self.kind, Kind::Ifma521) && self', 'self'),
 ('opens', 'r', 'field.rs', '521][4]', '521][3]'),
 ('divides', 'r', 'field.rs', 'matches!(self.kind, Kind::Ifma384 | Kind::Ifma521)\n', 'matches!(self.kind, Kind::Ifma521)\n'),
 ('text-long', 'r', 'field.rs', '128 * AHEAD', '129 * AHEAD'),
 ('base-tables', 'o', C, '            self.c.field.text()\n', '            self.secret\n'),
 ('no-point-check', 'r', C, '        self.run(POINT_CHECK, &mut w.p.m, &[], (&[], &[]), &mut [])\n', '        Ok(())\n'),
 ('no-point-check-verify', 'r', C, '            self.run(POINT_CHECK, m, &[], (&[], &[]), &mut [])?;\n', ''),
 ('bare-refusal', 'r', C, '        made?;\n        self.run(POINT_CHECK', '        let _ = made;\n        self.run(POINT_CHECK'),
 ('bare-z', 'r', C, 'm.set_slot(POINT + 2, power(0));', 'm.set_slot(POINT + 2, power(1));'),
 ('on-curve-b', 'r', C, '        self.sub(off, off, b);\n', ''),
 ('on-curve-check', 'r', C, 'CHECK, 0, 0, T3, T1);', 'CHECK, 0, 0, T3, P);'),
 ('sum-zero-digest', 'r', C, '!is_zero(&m.slot(T2)) && self.sum_by(m)', 'self.sum_by(m)'),
 ('sum-undecided', 'r', C, 'self.sum_by(m) && !is_zero(&m.slot(T3))', 'self.sum_by(m)'),
 ('open-words', 'r', C, 'OPEN_WORDS: usize = 13', 'OPEN_WORDS: usize = 12'),
 ('open-kind', 'r', C, 'Field { kind: Kind::Open384, ..self.c.field }', 'self.c.field'),
 ('sum-halves', 'r', C, 'for i in T1..T3 {', 'for i in T2..T3 {'),
 ('form', 'r', C, 'if code == BASE && self.field.divides() {', 'if self.field.divides() {'),
 ('routine-unreduced', 'r', C, '            self.word_op(REDUCE, 0, WORK + order[j], WORK + order[j], P);', '            //'),
 ('routine-no-check', 'r', C, 'k, r);\n        self.word_op(CHECK, 0, 0, WORK + 2, P);', 'k, r);'),
 ('divided-half', 'r', C, '            self.wmul(k, HALF); //', '            //'),
 ('no-ask', 'o', C, '        self.ask(division);\n', ''),
 ('unscaled', 'o', C, '                self.scale_point();\n', ''),
 ('by-end', 'o', C, 'self.store(i == KEY_BY, byte_of(code));', 'self.store(i == KEY_BY, 1);'),
 ('any-method', 'r', C, '        check(comb.method == self.c.method >> 8)?;\n', ''),
 ('method', 'r', C, 'const METHOD: usize = 0;', 'const METHOD: usize = 1;'),
 ('best', 'r', 'layouts.rs', '[4, 14, FROM_TOP, 3], [8, 10', '[4, 14, FROM_TOP, 2], [8, 10'),
 ('others', 'r', 'layouts.rs', '[14, 4, TWO_SUMS, 0]', '[14, 3, TWO_SUMS, 0]'),
 ('best-row', 'r', 'layouts.rs', 'BEST[field.kind as usize]', 'BEST[field.bits / 521]'),
 ('meet', 'r', 'layouts.rs', 'self.sub(n, y, r);', 'self.add(n, y, r);'),
 ('two-sums', 'r', 'layouts.rs', 'REPEAT, c - 2', 'REPEAT, c - 1'),
 ('mulx-halves', 'r', 'mulx.rs', 'at % 2 * 32);', 'at % 2 * 31);'),
 ('neon-halves', 'r', 'neon.rs', '4 * k + at % 8 / 2', '4 * k + at % 4 / 2'),
 ('load-offset', 'r', W, '[b..b + n]', '[b + 1..b + n]'),
 ('plus', 'r', M, '    reduce(&add(x, y), m)\n', '    add(x, y)\n'),
 ('window-columns', 'r', 'windows.rs', 'bits.div_ceil(tables * teeth)', 'bits / (tables * teeth)'),
 ('window-bad', 'r', 'windows.rs', 'bad = mul(&bad, &bad, n, words);', ''),
 ('window-place', 'r', 'windows.rs', 'size - 1 - place / w.tables', 'place / w.tables'),
 ('window-times', 'r', 'windows.rs', 'size >> (top - 1 - i) & 1 == 1', 'size >> i & 1 == 1'),
 ('window-constants', 'r', C, 'at - 18..at - 9]', 'at - 27..at - 18]'),
 ('method-too-high', 'r', C, '<= CHAINS.len() &&', '<= CHAINS.len() + 1 &&'),
 ('method-routines', 'r', C, '            f.set = 0; //', '            //'),
 ('chain', 'r', 'chains.rs', '[2, 5, 3, 9, 9, 9,', '[2, 5, 3, 9, 9, 3,'),
 ('chain-step', 'r', 'chains.rs', '(SQR, [1, 16, 7, 7]), (SQR, [1, 17, 10, 10])', '(SQR, [1, 16, 7, 7]), (SQR, [1, 17, 7, 7])'),
]
X, D, A = 'Fastp/FunsExternal.lean', 'NistP/Small/Dump/', 'NistP/Small/Aeneas/'
LEAN = [
 ('model-none', 'e', X, '## core', '## Core'),
 ('model-adc', 'r', X, '(x.val + y.val + c.val) / 2 ^ 64', '(x.val + y.val) / 2 ^ 64'),
 ('model-sbb', 'r', X, 'x.val < y.val + c.val', 'x.val ≤ y.val + c.val'),
 ('model-flat', 'r', X, '(s.val.map (·.val)).flatten', '(s.val.map (·.val)).reverse.flatten'),
 ('model-chunk', 'r', X, '(s.val.take N.val) (by simpa using h)', '(s.val.take N.val).reverse (by simpa using h)'),
 ('model-opaque', 'r', X, 'def arch.opaque (x : U64) : Result U64 := ok x', 'def arch.opaque (x : U64) : Result U64 := ok (x ||| 1#u64)'),
 ('model-line', 'r', X, 'Slice U64 → Fin 8', 'Slice U64 → Fin 9'),
 ('model-pow', 'r', X, '(x.val ^ n.val)', '(x.val * n.val)'),
 ('model-zeros', 'r', X, '(lowestBit 64 x.val)', '(lowestBit 64 x.val + 1)'),
 ('model-log', 'r', X, 'x.val.log2', '(x.val.log2 + 1)'),
 ('model-abs', 'r', X, 'x.val.natAbs', 'x.val.toNat'),
 ('model-text', 'r', X, 'ok (arch.code bits words).to_slice', 'ok (Slice.new U64)'),
 ('steps-byte', 'r', 'Fastp/Steps.lean', 'x >>> 24', 'x >>> 16'),
 ('said-kind', 's', A + 'Fields.lean', 'if cpu.testBit 8 then .Words384 else .Neon384', 'if cpu.testBit 8 then .Neon384 else .Words384'),
 ('said-set', 's', A + 'Fields.lean', 'then 3 else 14\n  | .Words384', 'then 3 else 0\n  | .Words384'),
 ('said-layout', 's', A + 'Api.lean', 'c.method.val ≠ K.layout)', 'c.method.val ≠ 0)'),
 ('said-mode', 's', A + 'Fields.lean', 'cpu &&& 280', 'cpu &&& 24'),
 ('said-free-less', 's', A + 'Fields.lean', 'format521, false, 2 ^ 576, [119]', 'format521, false, 2 ^ 576, []'),
 ('said-free-more', 's', A + 'Fields.lean', 'neon384, true, 2 ^ 384, [109, 119]', 'neon384, true, 2 ^ 384, [109, 119, 129]'),
 ('said-pace', 's', A + 'Contract.lean', '(m.val[119]!).val / 16 = h', '(m.val[119]!).val / 8 = h'),
 ('said-status', 's', A + 'Join/Extern.lean', '% 2 ^ 32 == 0', '% 2 ^ 32 != 0'),
 ('said-aligned', 's', A + 'Join/Extern.lean', 'g.aligns A p.data.length', '[]'),
 ('said-saved', 's', A + 'Join/Extern.lean', '  saved : ∀ l ∈ A.saved, s\'.reg l = s.reg l\n', ''),
 ('dump-program', 'r', D + 'portable384.txt', r're:(program( \w+){3}) \w+', r'\1 1'),
 ('dump-run', 'r', D + 'ifma521.txt', r're:(comb\nrun.*\nrun( \w+){9}) (\w+)', r'\1 1\3'),
 ('dump-start', 'r', D + 'sve384.txt', r're:(table \w+ \w+ 1 4000) 0', r'\1 1'),
 ('dump-constant', 'r', D + 'neon521.txt', r're:(constants( \w+){80}) \w+', r'\1 1'),
]

def apply(path, old, new):
    s = open(path).read()
    t = re.sub(old[3:], new, s, count=1) if old.startswith('re:') else s.replace(old, new, 1)
    assert t != s and (old.startswith('re:') or s.count(old) == 1), (path, old, s.count(old))
    open(path, 'w').write(t)

sh = lambda c, **k: subprocess.run(c, shell=True, capture_output=True, text=True, **k)
AUDIT = 'NistP.Small.Aeneas.Audit'
STAGES = 'Small', 'Params/Sets', 'Writers', 'Layouts', 'Glue', 'Glue/Prepare', 'Params', 'Glue/Way', 'Portable/Control', 'Portable/Run', 'Extra/Some', 'Laid'      # before what takes long

def crate(d, m):
    shutil.rmtree(d, ignore_errors=True)
    shutil.copytree('../code/small', d, ignore=shutil.ignore_patterns('target'))
    apply(d + '/rust/src/' + m[2], *m[3:])

def test(d, m):
    crate(d + '/tested', m)
    r = sh('FASTP_PROGRAMS=build/programs timeout 900 cargo test -q --release --target-dir target -- --include-ignored --skip taint', cwd=d + '/tested')
    shutil.rmtree(d + '/tested')
    return 'unclear' if 'could not compile' in r.stderr else 'fail' if r.returncode else 'pass'

def translate(d, m):
    crate(d + '/crate', m); sh('rm -rf %s/Fastp %s/fastp.llbc' % (d, d))
    stopped = sh('bash tools-aeneas/translate.sh %s/crate --to %s' % (d, d)).returncode
    read = os.path.exists(d + '/fastp.llbc')      # by Charon
    pinned = sh('python3 tools-aeneas/source.py %s/crate' % d).returncode
    sh('rm -rf %s/crate %s/fastp.llbc' % (d, d))
    return 'unclear' if not read else 'stopped: translate.sh' if stopped else 'source.py refuses' if pinned else 'done'

def under(module, files):
    """the files of a module and of those that it imports: sources, what they read, and what is built"""
    f = module.replace('.', '/')
    if os.path.exists(f + '.lean') and f + '.lean' not in files:
        files.update([f + '.lean'], map(os.path.relpath, reads(f + '.lean')), glob.glob('.lake/build/lib/lean/%s.*' % f), glob.glob('.lake/build/ir/%s.*' % f))
        for i in re.findall(r'^import (\S+)', open(f + '.lean').read(), re.M): under(i, files)
    return files

def lake(p, module):
    """the first module in which Lean reports an error"""
    env = dict(os.environ, LEAN_STACK_SIZE_KB='8000000', LAKE_ARTIFACT_CACHE='false')
    with subprocess.Popen(['lake', 'build', module], cwd=p, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, start_new_session=True) as r:
        for line in r.stdout:
            if e := re.match(r'error: \S*?(\w+)/(\w+)\.lean:\d', line):
                os.killpg(r.pid, signal.SIGKILL)
                return 'stopped: %s.%s' % e.groups()
    return 'unclear' if r.returncode else 'passed'

def quoted(m):
    """whether statements*.txt quote the line that the fault alters, under the name of its module"""
    part = ''.join(open(f).read() for f in sorted(glob.glob('NistP/Small/statements*.txt'))).partition('\n-- %s\n' % m[2][:-5].replace('/', '.'))[2].partition('\n-- NistP')[0]
    return next(l for l in open(m[2]) if m[3] in l) in part

def build(d, m):
    translated = result(d, 'translate')
    if m in RUST and translated not in ('done', 'source.py refuses'): return translated
    p = d + '/proofs'; shutil.rmtree(p, ignore_errors=True); os.makedirs(p + '/.lake')
    subprocess.run(['xargs', 'cp', '-a', '--parents', '--reflink=auto', '-t', p], input='\n'.join(files), text=True, check=True)
    for x in '.lake/packages', '../code': sh('ln -sfn %s %s/%s' % (os.path.realpath(x), p, x), check=True)
    if m in LEAN: apply(p + '/' + m[2], *m[3:])
    else: sh('cp %s/Fastp/* %s/Fastp' % (d, p), check=True)
    sh('python3 tools-machine/fresh.py', cwd=p, check=True)
    what = 'stopped: shadow.py' if sh('python3 tools-aeneas/shadow_extra.py', cwd=p).returncode else 'passed'
    last = re.findall(r'^%s .* stopped: (\w+)\.(\w+)$' % m[0], open('tools-aeneas/seeded.txt').read(), re.M)
    for module in [f for f in files for x in last if f.endswith('/%s/%s.lean' % x)] + [A + x + '.lean' for x in STAGES] + [AUDIT]:      # first where it stopped last time, which saves hours
        if what == 'passed': what = lake(p, module)
    shutil.rmtree(p)
    if what != 'passed': return what
    return 'changed statement' if m[1] == 's' and quoted(m) else 'passed; source.py refuses' if translated == 'source.py refuses' and m in RUST else what

def result(d, step): return open(d + '/' + step).read() if os.path.exists(d + '/' + step) else 'not run'

def run(m):
    d = out + '/' + m[0]; os.makedirs(d, exist_ok=True)
    what = globals()[step](d, m)
    open(d + '/' + step, 'w').write(what); print(m[0], what, flush=True)

def record():
    rows, count, bad = '', collections.Counter(), []
    for m in sorted(RUST + LEAN, key=lambda m: ('rsoe'.index(m[1]), m[0])):
        tests, built = result(out + '/' + m[0], 'test') if m in RUST else '-', result(out + '/' + m[0], 'build')
        rows += '%-23s %s %-18s %-7s %s\n' % (m[0], m[1], os.path.basename(m[2]), tests, built)
        how = re.split('[:;]', built)[0]; count[m[1], how] += 1
        wanted = ['passed'] if m[0].endswith('none') else {'r': ['stopped'], 's': ['stopped', 'changed statement']}.get(m[1], ['stopped', 'passed'])
        if how not in wanted or tests not in ('pass', 'fail', '-'): bad.append(m[0])
    sums = '; '.join('%s %s %d' % (*k, n) for k, n in sorted(count.items(), key=lambda x: ('rsoe'.index(x[0][0]), x[0][1])))
    open('tools-aeneas/seeded.txt', 'w').write("# Written by seeded.py: name, kind, file, the crate's tests on x86-64, the build of Audit.\n# %s\n%s" % (sums, rows))
    sys.exit(' '.join(bad) or None)

step, out, names = sys.argv[1], os.path.abspath(sys.argv[2]), sys.argv[3:]
if step == 'record': record()
if step == 'build':
    sh('ln -sfn %s %s/' % (os.path.realpath('../../000015-processor-model'), out), check=True)
    files = {f for f in under(AUDIT, set()) if not f.startswith('..')} | set(glob.glob('.lake/build/lib/*.so*') + glob.glob('la*') + glob.glob('le*'))
    files |= {'tools-aeneas', 'tools-machine/fresh.py'}
    for x in re.findall(r'path = "\.\./\.\./([^/]+)', open('lakefile.toml').read()): sh('mkdir -p %s; ln -sfn %s %s/' % (out, os.path.realpath('../../' + x), out), check=True)      # other notes
with cf.ThreadPoolExecutor(int(os.environ.get('JOBS', 3))) as pool:
    list(pool.map(run, [m for m in RUST + LEAN * (step == 'build') if not names or m[0] in names]))

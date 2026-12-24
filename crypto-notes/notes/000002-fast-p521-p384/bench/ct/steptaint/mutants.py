#!/usr/bin/env python3
"""mutants.py DIR: builds the tool with one rule spoilt at a time into DIR/mutant-N (DIR as for run.sh).
mutants.py DIR run: each has to be noticed, on the C implementation (by the trials or the comparison of runs) or by leaks.c."""
import os, shutil, subprocess, sys
HERE, DIR = os.path.dirname(os.path.abspath(__file__)), os.path.abspath(sys.argv[1])
MUTANTS = [
    ("table", '(Lanes, 8, 8, 0, "paddq', '(Lanes, 4, 8, 0, "paddq'), ("table", '(Lanes, 8, 8, MXCSR', '(Lanes, 4, 8, MXCSR'),
    ("table", '(Lanes, 16, 1, 0', '(Lanes, 8, 1, 0'), ("table", '(Lanes, 64, 8, 0, "vpermq', '(Lanes, 32, 8, 0, "vpermq'),
    ("table", '(Copy, 64, 8, 0, "vmovdqu64', '(Copy, 64, 4, 0, "vmovdqu64'), ("table", '(Lanes, 8, 1, 0, "vpmul', '(Lanes, 1, 1, 0, "vpmul'),
    ("table", '(Lanes, 1, 8, 0, "vpandq', '(Lanes, 1, 4, 0, "vpandq'), ("table", '(Lanes, 8, 8, COUNT', '(Lanes, 4, 8, COUNT'),
    ("table", '(Lanes, 64, 0, COUNT', '(Lanes, 64, 0, 0'), ("table", '(Copy, 8, 0, 0, "movq', '(Copy, 4, 0, 0, "movq'),
    ("table", '(Copy, 2, 2, 0, "kmovw', '(Copy, 1, 1, 0, "kmovw'), ("table", '(Lanes, 64, 0, 0, "adc', '(Lanes, 64, 0, SAME, "adc'),
    ("main", '2 => table >> 1 & 0x55 == table & 0x55', '2 => table != 0x96'), ("main", 'for r in rest { self.set(r, t, false) }', ''),
    ("main", ' | A::CondWrite) } //', ') } //'), ("main", 'if blend { Some(', 'if false { Some('),
    ("main", ' | widen(secret, element) };', ' };'), ("main", '& value | secret)', '& value)'),
    ("main", 'self.flags & i.rflags_read() != 0 || ', ''), ("main", 'self.flags & !(i.rflags_modified() & !vague)', '0'),
    ("main", 'if legacy { self.vec[r.number()] & !ones(16) } else { 0 }', '0'), ("main", '*p & !(ones(r.size()) << high(r)) | ', ''),
    ("main", 'M::Push => self.store(rsp - 8, 8, self.get(i, 0))', 'M::Push => self.store(rsp - 8, 8, 0)'),
    ("main", 'if m == M::Vzeroall { 0 } else { ones(16) }', '0'), ("main", 'widen(self.get(i, 1), 8) }', 'self.get(i, 1) }'),
    ("main", ' || masked && memory);', ' || masked && i.op0_kind() == OpKind::Memory);'),
    ("main", 'i.op0_kind() == OpKind::Memory && self.get(i, 0) != 0;', 'false;'), ("main", '!STACK.contains(&j)', 'j >= ALL'),
    ("main", 'ones(64 / rule', 'ones(32 / rule'),
    ("table", '(Lanes, 64, 0, 0, "vbroadcasti128', '(Lanes, 64, 8, 0, "vbroadcasti128'), ("main", 'raised & 0x1f != 0', 'raised & 0x0f != 0'),
    ("main", 'x[self.offset[part] + o + 7] >= 128', 'x[self.offset[part] + o + 7] < 128'), ("main", 't >> (8 * j)) } }', 't) } }'),
    ("main", 'self.load(at + 8 * j as u64, 8) << (8 * j))', 'self.load(at + 8 * j as u64, 8))'), ("main", 'v >> 52 & 0x7ff == 0x7ff || ', ''),
    ("main", ' || self.unusual(&i, 0) {', ' {'), ("main", 'if i.is_broadcast() { 0 } else { j }', '0'), ("main", 'self.mxcsr as u8, (self.mxcsr >> 8) as u8', '0x80, 0x1f'),
    ("main", ' + place[0].div_ceil(8) * 8', ''), ("main", 'OUT + place[1]', 'OUT'), ("main", '(base.add(a), base.add(pad)', '(base.add(a & !15), base.add(pad)'),
    ("main", '(0..Self::size(i, 0) / 8).filter(|j| k >> j', '(0..2).filter(|j| k >> j'), ("main", '{ !0 } else { self.k[i.op_mask().number()] });', '{ !0 } else { 0 });'),
    ("table", '(Lanes, 2, 2, 0, "paddw', '(Lanes, 1, 2, 0, "paddw'), ("table", ' vpsignb"', '"), (Copy, 64, 1, 0, "vpsignb"'), ("table", ' vpacksswb"', '"), (Lanes, 8, 1, 0, "vpacksswb"'),
    ("main", '{ M::Movsq } else', '{ M::Stosq } else'), ("table", ' movsd vmovsd', '"), (Copy, 8, 0, 0, "movsd"), (Lanes, 64, 0, 0, "vmovsd'),
    ("table", ' movss vmovss', '"), (Copy, 4, 0, 0, "movss vmovss"), (Lanes, 64, 0, 0, "'), ("table", ' vpmovsxwq', '"), (Copy, 4, 0, 0, "vpmovsxwq"), (Lanes, 64, 8, 0, "'),
    ("table", ' movmskps', '"), (Nothing, 0, 0, 0, "movmskps"), (Lanes, 64, 0, 0, "'),
    ("main", 'i.immediate8() as usize * n % 16', '0'), ("main", 'self.get(i, last - 1) & !(ones(n) << at) | ', ''), ("main", ' | (self.get(i, last) & ones(n)) << at', ''),
    ("main", 'M::Vpinsrw | M::Vpextrw => Some(2)', 'M::Vpinsrw | M::Vpextrw => Some(1)'), ("main", 'as usize * n % 16', 'as usize * n % 32'),
    ("main", 'if m == M::Lfence {', 'if m == M::Nop {'), ("main", 'ends.extend(flags(i.rflags_read()))', '()'), ("main", 'ends.extend([3, 5, 12, 13, 14, 15])', '()'),
    ("main", ' || u.register().size() < 4', ''), ("main", '.chain(flags(i.rflags_read()))', ''), ("main", '{ ends.push(1) }', '{}'),
    ("main", 'if m != M::Lea && m != M::Nop { ends', 'if false { ends'), ("main", 'reads(u.access()) && !same || u', 'reads(u.access()) || u'),
    ("main", 'else if kept { from.max(self.mark[f]) } ', ''),
    ("main", 'self.get(i, 2) & second | ', ''), ("main", ' | self.get(i, 1) & !second', ''), ("main", 'M::Vpblendvb && self.get(i, 3) == 0', 'M::Vpblendvb'),
    ("main", '(imm >> (j % 4 * 2) & 3) * 4', '(j % 4) * 4'),
    ("main", '(imm >> (j % 4 * 2) & 3) * 8', '(j % 4) * 8'), ("main", 'j / 4 * 32 + ', ''), ("main", 'self.get(i, 1) & !(ones(16) << half) | ', ''), ("main", '16 * (i.immediate8() & 1)', '0'),
    ("main", 'M::Vpshufb && self.get(i, 2) == 0', 'M::Vpshufb'), ("main", 'b / 16 * 16 + ', ''), ("main", 'index(b) % 16', 'b % 16'), ("main", 'index(b) < 128', 'index(b) < 16'),
    ("table", '(Lanes, 64, 0, SLOW, "ucomisd', '(Lanes, 64, 0, 0, "ucomisd'),
    ("main", ' | self.load(at, n) << b);', ');'), ("main", 'fold(data & ones(lanes * n),', 'fold(0,'), ("main", '{ !0 } else { data >> b }', '{ !0 } else { 0 }'),
    ("main", ' || count == 3 && self.get(i, 2) != 0);', ');'), ("main", 'if i.is_vsib64() { 8 } else { 4 }', '8'),
    ("main", '{ self.get(i, 0) | self.get(i, 1) } else if any', '{ self.get(i, 0) } else if any'), ("main", '{ self.get(i, 0) | self.get(i, 1) } else if any', '{ self.get(i, 1) } else if any'),
    ("main", 'self.get(i, 1) & 1 != 0', 'self.get(i, 1) & 2 != 0'), ("main", '.number()] |= 0xf0', '.number()] |= 0'),
]
missed = 0
for n, (name, old, new) in enumerate(MUTANTS):
    to = f"{DIR}/mutant-{n}"
    if len(sys.argv) == 2:
        shutil.copytree(HERE + "/src", DIR + "/mutant/src", dirs_exist_ok=True, copy_function=shutil.copy)
        shutil.copy(HERE + "/Cargo.toml", DIR + "/mutant")
        text = open(f"{HERE}/src/{name}.rs").read()
        assert text.count(old) == 1, old
        open(f"{DIR}/mutant/src/{name}.rs", "w").write(text.replace(old, new))
        subprocess.run(["cargo", "build", "-q", "--release"], cwd=DIR + "/mutant", check=True, env={**os.environ, "RUSTFLAGS": "-Awarnings"})
        os.makedirs(to, exist_ok=True)
        shutil.copy(DIR + "/mutant/target/release/steptaint", to), shutil.copy(DIR + "/list", to)
        continue
    run = lambda *a, place=None: subprocess.run([sys.executable, HERE + "/steptaint.py", "--build", to, *a], capture_output=True, text=True,
                                                env={**{k: v for k, v in os.environ.items() if k != "STEPTAINT_PLACE"}, **({"STEPTAINT_PLACE": place} if place else {})}).stdout
    library = run("--only", "P-384 (mul_base|ecdsa_sign) ", *(f"{DIR}/step_gcc.so:{cpu}" for cpu in (0, 2, 34, 163, 515, 16387, 65538, 65539)))
    seen = [w for w, text in (("trials", "rule refuted"), ("runs", "taint lost")) if text in library] + ["leaks.c"] * ("NOT AS" in run("--expect", DIR + "/leaks.so") + run("--expect", DIR + "/leaks.so", place="3,5,1,9fc0"))
    missed += not seen
    print(n, ", ".join(seen) or "MISSED", "|", old, flush=True)
sys.exit(missed != 0)

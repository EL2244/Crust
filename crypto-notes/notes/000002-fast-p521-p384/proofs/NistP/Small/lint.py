#!/usr/bin/env python3
"""lint.py [CODE]: what the parsers of C cannot see.  c/ and asm/ hold the files that are read and no others; compilers agree that nothing is called without a prototype;
attributes, reserved names and the macros that conditions test, here and in asm/, are of lists; the calls of drain, in the crate also those that clear registers, and the attributes that clear registers stand where they should.  lint.py test: each of the faults below is refused."""
import glob, os, re, shutil, subprocess, sys, tempfile
here = os.path.dirname(os.path.abspath(__file__))
ATTRIBUTES = {"aligned", "always_inline", "may_alias", "no_sanitize_address", "noinline", "vector_size", "visibility", "zero_call_used_regs"}
PINS = [rf"int fastp_{f}\([^{{]*{{\s*drain\(\);" for f in ("public_key", "ecdh", "ecdh_prepared", "sign", "multiply", "public_keys8", "sign8")] + [rf"execute\(c, op, m, 0, {x}, 0, 0\);\s*drain\(\);" for x in ("digest", "digests")] + [r"if \(opens\(c\)\) fastp_run_open384\(",
    r"\*out\) {\s*fastp_clear_x18\(\);\s*int status = field_of\(c\)->run\("]
X18 = {"machine.c": r'#if defined\(__aarch64__\) && __has_attribute\(zero_call_used_regs\)\s*__attribute__\(\(noinline, zero_call_used_regs\("all-gpr"\)\)\)\s*void fastp_clear_x18\(void\) { __asm__\(""\); }\s*#endif',
    "machine.h": r"#if defined\(__aarch64__\) && __has_attribute\(zero_call_used_regs\)\s*void fastp_clear_x18\(void\);\s*#else", "comb.c": r"= END;\s*fastp_clear_x18\(\);\s*field_of\(p->c\)->run\("}
DRAINS = [rf"pub fn {f}\([^{{]*{{\s*drain\(\);" for f in ("public_key", "ecdh", "ecdh_prepared", "sign", "multiply", "public_keys8", "sign8")] + [rf"\({x}, &\[\]\), &mut \[\]\);\s*(p\.m\.0\[PACE\] &= !COLD;\s*)?drain\(\);" for x in ("digest", "digests")] + \
    [r"=> {\s*clear_x18\(\);\s*unsafe { machine\(", r"if clear {\s*clear_registers\(m\.0\[CPU\]\);"]
CLEARS = r'#if __has_attribute\(zero_call_used_regs\)\s*#if defined\(__mips__\) \|\| \(defined\(__powerpc__\) && .*\)\s*__attribute__\(\(zero_call_used_regs\("all-gpr"\)\)\)\s*#else\s*__attribute__\(\(zero_call_used_regs\("all"\)\)\)\s*#endif\s*#endif\s*static __attribute__\(\(noinline\)\) void clear_registers\('
RESERVED = r"__(aarch64|AARCH64EL|APPLE|asm|attribute|AVX512F|ELF|linux|LP64|SIZEOF_INT128|x86_64|mips|powerpc|VSX|GNUC|NetBSD|OpenBSD)__|__(builtin|get_cpuid|has_)\w*|__(const|cplusplus|int128|TEXT)|_Pragma"      # not __PIC__, __OPTIMIZE__, __clang__ and the like
TESTED = RESERVED + r"|defined|FASTP_\w+|FIXED|memory_sanitizer|safe_stack|zero_call_used_regs"
SYSTEMS = {"c/cpu.c": [r"#elif defined\(FASTP_X86\) && !defined\(__NetBSD__\)\s", r"#ifdef __APPLE__\s*xcr0 &= 7;\s*#endif", r"#ifdef __OpenBSD__\s*if \(cpu & FASTP_IFMA\) fma = 0;\s*#endif", r"#elif defined\(__aarch64__\) && defined\(__APPLE__\)"],
    "rust/src/x86_64.rs": [r'if cfg!\(any\(target_env = "sgx", target_os = "netbsd"\)\) {\s*return 0;', r'let ifma = ifma & !cfg!\(target_vendor = "apple"\);', r'let fma = fma & !\(cfg!\(target_os = "openbsd"\) & ifma\);']}      # no theorem reads these branches, which only take features away
def faults(code):
    texts = "".join(open(f).read() for f in glob.glob(here + "/Text/*.lean"))
    read = set(re.findall(r'code/small/c/(\w+\.[ch])"', texts)) | {"cpu.c"}      # cpu.c by way of clang's IR (Cpu/lower.sh)
    out = [f"c/{f} is not read" for f in sorted(set(os.listdir(code + "/c")) - read)]
    out += [f"asm/{f} is not read" for f in sorted(set(os.listdir(code + "/asm")) - {"abi.h", "elf.inc", "macho.inc", "machine_aarch64.S", "machine_x86_64.S"})]
    for f in sorted(glob.glob(code + "/c/*")):
        text = re.sub(r"/\*.*?\*/", " ", open(f).read(), flags=re.S)
        for a in re.findall(r"__attribute__\s*\(\((.*?)\)\)(?!\))", text, flags=re.S):
            out += [f"{f}: attribute {x}" for x in set(re.findall(r"(?:^|,)\s*(\w+)", re.sub(r"\([^()]*\)?", "", a))) - ATTRIBUTES]
        if re.search(r"\[\[|_Noreturn|__declspec|#\s*pragma(?! GCC visibility)|_Pragma(?!\(.GCC unroll)|__attribute\b|__attribute__(?!\s*\(\()", text): out.append(f"{f}: another form of attribute")
        for cc in ("cc", "clang-18") * f.endswith(".c"):
            if subprocess.run([cc, "-std=c99", "-D_DEFAULT_SOURCE", "-fsyntax-only", "-Werror=implicit-function-declaration", "-Werror=implicit-int", f"-I{code}/c", f"-I{code}/asm", f], capture_output=True).returncode: out.append(f"{f}: {cc}")
    for f in sorted(glob.glob(code + "/c/*") + glob.glob(code + "/asm/*")):
        text = re.sub(r"/\*.*?\*/", " ", open(f).read().replace("\\\n", ""), flags=re.S)
        out += [f"{f}: a condition on {x}" for l in re.findall(r"(?m)^\s*(?:#|%:|\?\?=)\s*(?:el)?if\w*(.*)", text) for x in re.findall(r"[A-Za-z_]\w*", l) if not re.fullmatch(TESTED, x)]
        out += [f"{f}: {x}" for x in set(re.findall(r"\b_[_A-Z]\w*", text)) if not re.fullmatch(RESERVED, x)]
        out += [f"{f}: a system"] * (not f.endswith("/cpu.c") and bool(re.search("BSD__" + "|__APPLE__" * (not f.endswith(("machine.h", "abi.h"))), text)))
    for f, l in SYSTEMS.items():
        text = re.sub(r"/\*.*?\*/|//[^\n]*", " ", open(f"{code}/{f}").read(), flags=re.S)
        out += [f"{f}: {x}" for x in l if len(re.findall(x, text)) != 1] + [f"{f}: another branch"] * (len(re.findall(r'BSD__|__APPLE__|bsd"|"apple"', text)) != len(l))
    if len(re.findall(CLEARS, re.sub(r"/\*.*?\*/", " ", open(code + "/c/machine.c").read(), flags=re.S))) != 1: out.append("machine.c: clear_registers")
    out += [f"{f}: x18" for f, x in X18.items() if len(re.findall(x, re.sub(r"/\*.*?\*/", " ", open(f"{code}/c/{f}").read(), flags=re.S))) != 1]
    text = re.sub(r"/\*.*?\*/", " ", open(code + "/c/curve.c").read() + open(code + "/c/public.h").read(), flags=re.S)      # what no theorem sees: drain comes first and after the digest, and x18 is cleared before each run
    out += [f"curve.c: {x}" for x in PINS if len(re.findall(x, text)) != 1] + ["curve.c: a run without execute"] * (len(re.findall(r"(?:->|\.)\s*run\b(?!\) return KIND_)", text)) != 1 or len(re.findall(r"\bfastp_run_\w+", text)) != 1)
    text = re.sub(r"//.*", "", "".join(open(f"{code}/rust/src/{f}.rs").read() for f in ("curve", "public", "system", "words")))
    return out + [f"curve.rs: {x}" for x in DRAINS if len(re.findall(x, text)) != 1]
code = here + "/../../../code/small"
if sys.argv[1:] == ["test"]:
    if x := faults(code): sys.exit("\n".join(x))
    for name, old, new in (cases := [("c/more.c", "", "int fastp_more(void) { return 0; }"), ("c/string.h", "", ""), ("asm/more.inc", "", ""), ("c/comb.c", "static int", "static __attribute__((const)) int"),
            ("c/comb.c", "static int", "static __attribute__((noinline, pure)) int"), ("c/comb.c", "static int", "int fastp_more(void) { return fastp_cpu_more(); }\nstatic int"),
            ("rust/src/curve.rs", "drain();\n        let mut point = [[0; L]; 2];", "let mut point = [[0; L]; 2];\n        drain();"), ("rust/src/system.rs", "clear_x18();\n                //", "//"), ("rust/src/words.rs", "clear_registers(m.0[CPU])", "clear_registers(0)"), ("rust/src/public.rs", "!COLD;\n        drain();", "!COLD;"),
            ("c/curve.c", "*d) {\n  drain();", "*d) {"), ("c/curve.c", "digest, 0, 0);\n  drain();", "digest, 0, 0);"), ("c/curve.c", "*from) {\n  drain();", "*from) {"),
            ("c/public.h", "*seed) {\n  drain();", "*seed) {"), ("c/public.h", "digests, 0, 0);\n  drain();", "digests, 0, 0);"), ("c/public.h", "execute(c, op, m,", "field_of(c)->run(op, m->w,"), ("c/public.h", "execute(c, op, m,", "fastp_run_open384(op, m->w,"),
            ("c/machine.c", 'noinline, zero_call_used_regs("all-gpr")', "noinline"), ("c/curve.c", "  fastp_clear_x18();\n", ""), ("c/comb.c", "  fastp_clear_x18();\n", ""), ("c/machine.h", "void fastp_clear_x18(void);\n#else", "#define fastp_clear_x18()\n#else"), ("c/curve.c", "execute(c, end, m,", "field_of(c)->run(end, m->w,"),
            ("c/curve.c", "execute(c, end, m,", "(*field_of(c)).run(end, m->w,"), ("c/comb.c", "static int", "static __attribute__( (const) ) int"), ("c/machine.c", '("all")', '("skip")'),
            ("c/cpu.c", "  return cpu &", "#ifndef __PIE__\n  cpu |= FASTP_IFMA;\n#endif\n  return cpu &"), ("asm/machine_x86_64.S", "\tlfence\n", "#ifdef __PIE__\n\tlfence\n#endif\n"),
            ("asm/machine_aarch64.S", "#ifndef FASTP_NO_SVE", "#ifndef __ARM_FEATURE_BTI"), ("asm/abi.h", "#ifdef __ELF__", "#ifdef __PIC__"), ("asm/abi.h", "#define FASTP_ASM", "#define FASTP_ASM __PIE__"),
            ("c/cpu.c", "  return cpu &", "#ifdef __OpenBSD__\n  cpu |= FASTP_IFMA;\n#endif\n  return cpu &"), ("c/cpu.c", "fma = 0;", "fma = 1;"), ("asm/machine_x86_64.S", "\tlfence\n", "#ifndef __OpenBSD__\n\tlfence\n#endif\n"), ("rust/src/x86_64.rs", "ifma & !cfg!", "ifma | cfg!"),
            ("c/cpu.c", "  return cpu &", "#ifdef AT_HWCAP3\n  cpu = 0;\n#endif\n  return cpu &")]):
        with tempfile.TemporaryDirectory() as t:
            for x in ("c", "asm", "rust"): shutil.copytree(f"{code}/{x}", f"{t}/{x}")
            s = open(f"{t}/{name}").read() if old else ""
            open(f"{t}/{name}", "w").write(s.replace(old, new, 1))
            if old not in s or not faults(t): sys.exit(f"not refused: {name}: {new}")
    print(len(cases), "refused")
elif x := faults(sys.argv[1] if sys.argv[1:] else code): sys.exit("\n".join(x))

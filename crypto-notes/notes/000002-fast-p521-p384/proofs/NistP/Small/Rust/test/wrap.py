"""The crate's and the C's own IR: each function on objects of random and edge words, and the drivers on lines of testdata.  CODE[:DIR], DIR holding Rust/, Port/ and Clang/."""
import glob, os, random, re
HELP = """declare ptr @t_born(i64)
define internal i64 @t_word(i64 %s, i64 %mode) {
start:
  %a = mul i64 %s, -7046029254386353131
  %b = lshr i64 %a, 29
  %c = xor i64 %a, %b
  %d = mul i64 %c, -4658895280553007687
  %e = lshr i64 %d, 32
  %x = xor i64 %d, %e
  %pick = urem i64 %e, 3
  %mixed = icmp eq i64 %mode, 5
  %m = select i1 %mixed, i64 %pick, i64 %mode
  switch i64 %m, label %any [
    i64 1, label %zero
    i64 2, label %ones
    i64 3, label %limb
    i64 4, label %small
  ]
any:
  ret i64 %x
zero:
  ret i64 0
ones:
  ret i64 -1
limb:
  %l = lshr i64 %x, 6
  ret i64 %l
small:
  %n = and i64 %x, 7
  ret i64 %n
}
""" + "".join(f"""define internal i64 @t_{f}{n}(ptr %p, i64 %n, i64 %s, i64 %mode) {{
start:
  br label %l
l:
  %i = phi i64 [ 0, %start ], [ %j, %m ]
  %h = phi i64 [ %s, %start ], [ %g, %m ]
  %e = icmp eq i64 %i, %n
  br i1 %e, label %y, label %m
m:
  %q = getelementptr inbounds i{n}, ptr %p, i64 %i
{body}  %j = add i64 %i, 1
  br label %l
y:
  ret i64 %h
}}
""" for n in (8, 64) for f, body in (("fill", f"  %g = add i64 %h, 1\n  %w = call i64 @t_word(i64 %g, i64 %mode)\n" + (f"  %v = trunc i64 %w to i8\n  store i8 %v, ptr %q, align 1\n" if n == 8 else "  store i64 %w, ptr %q, align 8\n")),
    ("hash", f"  %u = load i{n}, ptr %q, align {n // 8}\n  %v = {'zext i8 %u to i64' if n == 8 else 'add i64 %u, 0'}\n  %w = mul i64 %h, 1000003\n  %g = xor i64 %w, %v\n"))) + """define internal i64 @t_strlen(ptr %p) {
start:
  br label %l
l:
  %i = phi i64 [ 0, %start ], [ %j, %l ]
  %q = getelementptr inbounds i8, ptr %p, i64 %i
  %u = load i8, ptr %q, align 1
  %j = add i64 %i, 1
  %e = icmp eq i8 %u, 0
  br i1 %e, label %y, label %l
y:
  ret i64 %i
}
"""
def bare(t, t3=200):
    """What the statements read by views: barriers, the clearing of registers and burn are empty; DIT was 0; a machine clears T3 and leaves a digest of its slots in the last of them."""
    t = re.sub(r'(?ms)^(define [^\n]*@("fastp::arch::clear_(?:registers|x18)"|clear_registers|burn)\([^\n]*\{\n).*?^\}', r"\1  ret void\n}", t)
    t = re.sub(r'(?m)^  (tail )?call void asm sideeffect (?:alignstack inteldialect )?"(\.rept 64; mov qword ptr \[rsp - 8\], 0; \.endr|dsb nsh[^"]*|\.inst 0xd50330ff|msr s3_3_c4_c2_5[^"]*|)", .*\n', "", t)
    t = re.sub(r'(?m)^(  %\S+ = )call i64 asm sideeffect "mrs [^"]*s3_3_c4_c2_5.*$', r"\1add i64 0, 0", t)
    t = re.sub(r"(?m)^declare .*@strlen\(.*\n", "", t); t = re.sub(r"call i64 @strlen\(ptr noundef ([^)]*)\).*", r"call i64 @t_strlen(ptr \1)", t)
    return re.sub(r"(?m)^declare (.*@(?:rust_\w+_fastp_run_|machine_)\w+)\((.*?)\)( unnamed_addr)?.*$", lambda m: f"define {m[1]}(" + ", ".join(f"{x} %p{i}" for i, x in enumerate(m[2].split(", "))) +
        ") {\n  %a = load i64, ptr %p0, align 8\n  %h = call i64 @t_hash64(ptr %p1, i64 250, i64 %a, i64 0)\n  %t = getelementptr inbounds i64, ptr %p1, i64 " + str(t3) + "\n  call void @llvm.memset.p0.i64(ptr align 8 %t, i8 0, i64 72, i1 false)\n"
        "  %u = getelementptr inbounds i64, ptr %p1, i64 249\n  store i64 %h, ptr %u, align 8\n  ret i32 0\n}", t) + HELP
def params(s):
    out, depth, cur, q = [], 0, "", False
    for ch in s:
        q ^= ch == '"'
        if not q: depth += (ch in "([{<") - (ch in ")]}>")
        if depth < 0: break
        if ch == "," and depth == 0 and not q: out.append(cur.strip()); cur = ""
        else: cur += ch
    return out + [cur.strip()] * bool(cur.strip())
def units(t, c):
    text, names = "", []
    for m in re.finditer(r'(?m)^define (.*?)(@"[^"]*"|@[\w.]+)\((.*)\{$', t):
        head, f, ps = m[1], m[2], params(m[3])
        r = re.search(r"(void|ptr|i\d+|\{[^}]*\}) *$", head)
        if not r or f.startswith("@t_") or any(not re.match(r"ptr|i(1|8|16|32|64) ", p) for p in ps) or re.search("Curve<\\d+>>::new|@wipe|driver|call48|call66|fastp_run|machine_|cpuid|xgetbv", f): continue
        r, body, args, ends = r[1], "", [], []
        for i, p in enumerate(ps):
            abi = " ".join(re.findall(r"zeroext|signext|sret\([^)]*\)|byval\([^)]*\)", p))
            if p.startswith("ptr"):
                al = int((re.findall(r"align (\d+)", p) or [64 if c else 1])[0]); n = int((re.findall(r"dereferenceable\((\d+)\)", p) or [(65536 if re.search("%(memory|w|m|s)$", p) and c else 1024)])[0]); w = 64 if al >= 8 and n % 8 == 0 else 8
                body += f"  %p{i} = " + (f"call ptr @t_born(i64 {n})" if w == 64 and (al == 64 or p.endswith(".0")) else f"alloca [{n} x i8], align {al}") + f"\n  %s{i} = add i64 %a, {i << 20}\n  %f{i} = call i64 @t_fill{w}(ptr %p{i}, i64 {n * 8 // w}, i64 %s{i}, i64 %b)\n"
                args.append(f"ptr {abi} align {al} %p{i}"); ends.append((i, w, n * 8 // w))
            else:
                ty = p.split()[0]; small = p.endswith(".1") or c and ty == "i32"
                body += f"  %s{i} = add i64 %a, {i << 20}\n  %v{i} = call i64 @t_word(i64 %s{i}, i64 %n)\n  %w{i} = {'urem' if small else 'or'} i64 %v{i}, {'%most' if small else 0}\n"
                if ty != "i64": body += f"  %x{i} = trunc i64 %w{i} to {ty}\n"
                args.append(f"{ty} {abi} %{'w' if ty == 'i64' else 'x'}{i}")
        cc = re.sub(r"\b(internal|private|dso_local|hidden) ", "", head[:len(head.rstrip()) - len(r)])
        body += f"  {'' if r == 'void' else '%r = '}call {cc} {r} {f}({', '.join(args)})\n"
        items = [(x.strip(), f"extractvalue {r} %r, {j}") for j, x in enumerate(r[1:-1].split(","))] if r[0] == "{" else [(r, None)]
        body += "  %h = add i64 0, 1\n"; h = "%h"
        for j, (ty, how) in enumerate(items):
            if ty[0] != "i": continue
            v = "%r" if not how else f"%e{j}"; body += f"  {v} = {how}\n" * bool(how)
            body += f"  %y{j} = {'zext' if ty != 'i128' else 'add'} {ty} {v}{' to i128' if ty != 'i128' else ', 0'}\n  %z{j} = lshr i128 %y{j}, 64\n  %c{j} = xor i128 %y{j}, %z{j}\n  %d{j} = trunc i128 %c{j} to i64\n  %g{j} = mul i64 {h}, 31\n  %h{j} = add i64 %g{j}, %d{j}\n"; h = f"%h{j}"
        for i, w, n in ends: body += f"  %k{i} = call i64 @t_hash{w}(ptr %p{i}, i64 {n}, i64 {h}, i64 0)\n"; h = f"%k{i}"
        names.append(f); text += f"define i64 @u{len(names) - 1}(i64 %a, i64 %b, i64 %n, i64 %most) {{\nstart:\n{body}  ret i64 {h}\n}}\n"
    return text, names
def lines(code, curve, size, every):
    seen, out = {}, []
    for l in sum((open(f).read().splitlines() for f in sorted(glob.glob(code + "/testdata/*.txt"))), []):
        x = l.split() + [""] * 3
        if x[1] != curve or x[0] not in ("base", "sign", "mul", "verify"): continue
        if (len(x[2]), len(x[4])) != (4 * size, 4 * size) or len(x[3]) > 256 or x[3] == "-" if x[0] == "verify" else len(x[2]) != 2 * size or not 0 < int(x[2], 16) < 2 ** (383 if size == 48 else 520) or x[0] == "mul" and len(x[3]) != 4 * size or x[0] == "sign" and len(x[3]) != 2 * size: continue
        k = x[0] + (x[5] if x[0] == "verify" else str(len(x[5 if x[0] == "sign" else 4]) < 9)); seen[k] = seen.get(k, -1) + 1
        if seen[k] % 97 == 0 and seen[k] < 97 * every: out.append(x)
    return out
def driven(name, size, sizes, words, cpu, todo, says):
    """Curve::new and the lines by the driver.  The result is a digest of all statuses and outputs; its low byte counts what differs from the lines."""
    c, n = "", iter(range(10 ** 6))
    b = "".join(f"  %{x} = " + (f"call ptr @t_born(i64 {s})" if a == 64 else f"alloca [{s} x i8], align {a}") + f"\n  call void @llvm.memset.p0.i64(ptr align {a} %{x}, i8 0, i64 {s}, i1 false)\n" for x, s, a in (("store", 8 * (words[0] + 3), 64), ("tables", 8 * (words[1] + 5), 64), ("c", sizes[0], 8), ("w", sizes[2], 64), ("d", size, 1), ("k", size, 1), ("digest", 128, 1), ("point", 2 * size, 1), ("signature", 2 * size, 1), ("out", 2 * size, 1), ("g", 72, 8), ("h", 8, 8), ("bad", 8, 8)))
    b += "".join(f"  %g{i} = getelementptr inbounds ptr, ptr %g, i64 {i}\n" + (f"  store ptr %{x}, ptr %g{i}, align 8\n" if x else "") for i, x in enumerate("c w d k digest point signature out".split() + [""])) + "  %s3 = getelementptr inbounds i64, ptr %store, i64 3\n  %t5 = getelementptr inbounds i64, ptr %tables, i64 5\n"
    def const(x): nonlocal c; i = next(n); c += f'@{name}_{i} = private constant [{len(x) // 2} x i8] c"' + re.sub("(..)", r"\\\1", x.upper()) + '", align 1\n'; return f"@{name}_{i}"
    def put(to, x): nonlocal b; b += f"  call void @llvm.memcpy.p0.p0.i64(ptr %{to}, ptr {const(x)}, i64 {len(x) // 2}, i1 false)\n" if x else ""
    def call(at, a, m, room, start, want, out=""):
        nonlocal b; i = next(n)
        b += f"  store ptr {at}, ptr %g8, align 8\n  %r{i} = call {says} @call{size}(ptr %g, i64 {a}, i64 {m}, i64 {room}, i64 {start}, i64 1)\n  %h{i} = load i64, ptr %h, align 8\n  %i{i} = add i64 %h{i}, %r{i}\n  %j{i} = call i64 @t_hash8(ptr %out, i64 {2 * size}, i64 %i{i}, i64 0)\n  store i64 %j{i}, ptr %h, align 8\n"
        if want is not None and not cpu: b += f"  %u{i} = call i64 @t_hash8(ptr %out, i64 {len(out) // 2}, i64 %r{i}, i64 0)\n  %v{i} = call i64 @t_hash8(ptr {const(out or '00')}, i64 {len(out) // 2}, i64 {want}, i64 0)\n  %x{i} = icmp ne i64 %u{i}, %v{i}\n  %y{i} = zext i1 %x{i} to i64\n  %z{i} = load i64, ptr %bad, align 8\n  %b{i} = add i64 %z{i}, %y{i}\n  store i64 %b{i}, ptr %bad, align 8\n"
    call("%s3", 8, cpu, words[0], 0, 0)
    for x, prepared in todo:
        hexa = lambda s: s if re.fullmatch("([0-9a-f]{2})+", s) else ""
        if x[0] == "base": put("d", x[2]); call("%t5", 0, 0, 0, 0, 0, x[3])
        elif x[0] == "sign": put("d", x[2]); put("k", x[3]); put("digest", hexa(x[4])); call("%t5", 2, len(hexa(x[4])) // 2, 0, 0, int(not hexa(x[5])), hexa(x[5]))
        elif x[0] == "mul":
            put("d", x[2]); put("point", x[3]); ok = len(x[4]) >= 2 * size; want = (int(not ok), x[4][:2 * size] if ok else "00" * size); call("%t5", 1, 0, 0, 0, *want)
            if prepared and ok: call("%t5", 7, 0, words[2], 3, 0); call("%t5", 5, 0, words[2], 3, *want)
        else:
            put("point", x[2]); put("digest", x[3]); put("signature", x[4]); call("%t5", 3, len(x[3]) // 2, 0, 0, int(x[5] != "ok"))
            if prepared and x[5] == "ok": call("%t5", 6, 0, words[1], 3, 0, x[2]); call("%t5", 4, len(x[3]) // 2, words[1], 3, 0)
    b += f"  %e0 = load i64, ptr %h, align 8\n  %e1 = call i64 @t_hash64(ptr %store, i64 {words[0] + 3}, i64 %e0, i64 0)\n  %e2 = call i64 @t_hash64(ptr %tables, i64 {words[1] + 5}, i64 %e1, i64 0)\n  %m = getelementptr inbounds i64, ptr %w, i64 {words[3]}\n  %e3 = call i64 @t_hash64(ptr %m, i64 {words[4]}, i64 %e2, i64 0)\n  %e4 = shl i64 %e3, 8\n  %e5 = load i64, ptr %bad, align 8\n  %e6 = or i64 %e4, %e5\n  ret i64 %e6\n"
    return c + f"define i64 @{name}() {{\nstart:\n{b}}}\n"
def jobs(arg):
    code, _, d = arg.partition(":"); d = d or os.path.dirname(os.path.abspath(__file__)) + "/../.."; R = random.Random(2); each, every = int(os.environ.get("EACH", 12)), int(os.environ.get("EVERY", 2))
    e = open(d + "/Rust/exports.rs").read()
    words = [int(x) for x in re.search(r"CURVE_WORDS == (\d+) .*KEY_WORDS == (\d+) .*PEER_WORDS == (\d+)", e).groups() + re.search(r"offset_of![^ ]* [^ ]* == 8 \* (\d+)", e).groups() + re.search(r"size_of::<Memory>\(\) == 8 \* (\d+)", e).groups()]
    words = [int(x) for x in os.environ["WORDS"].split()] if "WORDS" in os.environ else words + [200]      # curve, key, peer; place and size of the memory; T3
    for f in sorted(glob.glob(d + "/Port/*.ll") + glob.glob(d + "/Rust/*.ll") + glob.glob(d + "/Clang/*.ll") + glob.glob(d + "/Extra/*.ll")):
        t, c, tag = bare(open(f).read(), words[5]), "/Clang/" in f or "/Extra/" in f, "-".join(f[:-3].split("/")[-2:])
        if not c:
            s = re.search(r'@SIZES = .*c"(.*)"', t)[1]; raw = bytes(int(x[1:], 16) if len(x) == 3 else ord(x[-1]) for x in re.findall(r"\\\\|\\..|.", s)); sizes = [int.from_bytes(raw[i:i + 8], "little") for i in (0, 8, 16)]
            cpus = [0] + ([] if "plain" in f else [2, 1026, 34, 3, 67, 163, 515, 1539] if "x86" in f else [4, 12, 268, 28, 2052, 2076])
            for curve, size in (("p384", 48), ("p521", 66)):
                l = lines(code, curve, size, every)
                for cpu in cpus:
                    for i, todo in enumerate([[(x, j == 0) for j, x in enumerate(l[k::6])] for k in range(6)] if cpu == 0 else [[(x, j % 4 == 0) for j, x in enumerate(l)]]):
                        yield f"crate/{tag}-{curve}-{cpu}-{i}.ll", t + driven("v", size, sizes, words, cpu, todo, re.search(r"(?m)^define (.*) @call48", t)[1]), "r", 200000, [("v", ())], {}, f"lines {tag}" if cpu == 0 else f"glue {tag}", {"once": cpu == 0, "steps": 0}
        text, names = units(t, c)
        for k in range(0, len(names), 6):
            calls = [(f"u{i}", (R.getrandbits(40), m, R.choice([0, 4, 4, 1, 2, 3]), R.choice([10, 41, 73]))) for i in range(k, min(k + 6, len(names))) for m in [R.randrange(6) for _ in range(each - 6)] + list(range(6))]
            calls = [x for j, x in enumerate(calls) if "::with" not in names[int(x[0][1:])] or j % each < 3]      # whole curves, a minute each
            yield f"crate/{tag}-units-{k}.ll", t + text, "c" if c else "r", 40000, calls, {}, {f"u{i}": f"unit {tag} {x[1:]}" for i, x in enumerate(names)}, {"steps": 3000000}

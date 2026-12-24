"""Small programs of IR: every operation with its flags on edge values; addresses, layouts and accesses; promises, kept and broken; random programs."""
import itertools, random
from oracle import LAYOUT
M = 2 ** 64
def job(name, text, calls, made={}, kind="", mode="rc", layout=LAYOUT, **how): return (f"made/{name}.ll", layout + text, mode, 256, calls, made, kind or name, how)
def into(x, n, v, how=0):
    if n < 64: return f"  {v} = trunc i64 {x} to i{n}\n"
    if n == 64: return f"  {v} = add i64 {x}, 0\n"
    return [f"  {v} = sext i64 {x} to i{n}\n", f"  {v} = zext i64 {x} to i{n}\n", f"  {v}z = zext i64 {x} to i{n}\n  {v}s = shl i{n} {v}z, {n - 64}\n  {v} = xor i{n} {v}s, {v}z\n"][how]
def back(v, n):
    if n < 64: return f"  %r = zext i{n} {v} to i64\n  ret i64 %r\n"
    if n == 64: return f"  ret i64 {v}\n"
    return f"  %l = trunc i{n} {v} to i64\n  %s = lshr i{n} {v}, 64\n  %h = trunc i{n} %s to i64\n  %m = mul i64 %h, 1000003\n  %r = xor i64 %l, %m\n  ret i64 %r\n"
def edges(n, R): k = min(n, 64); return sorted({x % M for x in (0, 1, 2, 3, 4, 7, n - 1, n, n + 1, 2 ** (k - 1) - 1, 2 ** (k - 1), 2 ** (k - 1) + 1, 2 ** k - 1, 2 ** k - 2, 2 ** (k // 2), 2 ** (k // 2) - 1, M - 1, R.getrandbits(k), R.getrandbits(64))})
def fn(name, body): return f"define i64 @{name}(i64 %a, i64 %b) {{\nstart:\n{body}}}\n"
def group(name, items, R, count=40):
    """items: kind, width and the body as a function of how wide operands are made"""
    text, calls, kind = "", [], {}
    for i, (k, n, body) in enumerate(items):
        text += fn(f"f{i}", body); kind[f"f{i}"] = k; e = edges(n, R); p = list(itertools.product(e, e)); R.shuffle(p)
        calls += [(f"f{i}", x) for x in [(e[-1], e[-1]), (0, 0)] + p[:count]]
    return job(name, text, calls, kind=kind)
WIDTHS = [(1, 0), (8, 0), (16, 0), (32, 0), (33, 0), (64, 0), (128, 0), (128, 1), (128, 2)]
def operations(R):
    wrap = ["", "nuw ", "nsw ", "nuw nsw "]
    ops = [(o, f) for o in ("add", "sub", "mul", "shl") for f in wrap] + [(o, f) for o in ("lshr", "ashr", "udiv", "sdiv") for f in ("", "exact ")] + [(o, "") for o in ("urem", "srem", "and", "or", "xor")] + [("or", "disjoint ")]
    for o, f in ops:
        for n, h in WIDTHS:
            a = into("%a", n, "%x", h)
            items = [(f"{o} {f}", n, a + into("%b", n, "%y", 1 if "sh" in o else h) + f"  %z = {o} {f}i{n} %x, %y\n" + back("%z", n))]
            for c in ([0, 1, -1, 2, n - 1, -2 ** (n - 1)] if n > 1 else ["true", "false"]):
                items += [(f"{o} {f}", n, a + f"  %z = {o} {f}i{n} %x, {c}\n" + back("%z", n)), (f"{o} {f}", n, a + f"  %z = {o} {f}i{n} {c}, %x\n" + back("%z", n))]
            j = group(f"op-{o}-{f.replace(' ', '')}-{n}-{h}", items[:1], R, 60); yield j
            yield group(f"opc-{o}-{f.replace(' ', '')}-{n}-{h}", items[1:], R, 8)
    for p in "eq ne ult ule ugt uge slt sle sgt sge".split():
        for f in ("", "samesign "):
            yield group(f"icmp-{p}-{f.strip()}", [(f"icmp {f}", n, into("%a", n, "%x", h) + into("%b", n, "%y", h) + f"  %c = icmp {f}{p} i{n} %x, {y}\n" + use)
                for n, h in WIDTHS for y in ("%y", "false" if n == 1 else 0, "true" if n == 1 else -1)
                for use in (back("%c", 1), "  %r = sext i1 %c to i64\n  ret i64 %r\n", "  %r = select i1 %c, i64 1, i64 0\n  %s = add i64 %r, %r\n  ret i64 %s\n", "  %r = select i1 %c, i64 0, i64 1\n  ret i64 %r\n",
                    "  %n = xor i1 %c, true\n  br i1 %n, label %t, label %e\nt:\n  ret i64 5\ne:\n  ret i64 6\n")], R, 12)
    ns = [1, 8, 16, 32, 33, 64, 128]
    for o, fs in (("trunc", wrap), ("zext", ["", "nneg "]), ("sext", [""])):
        for f in fs: yield group(f"cast-{o}-{f.replace(' ', '')}", [(f"{o} {f}", n, into("%a", n, "%x", h) + f"  %z = {o} {f}i{n} %x to i{m}\n" + back("%z", m)) for n, h in WIDTHS for m in ns if (m < n if o == "trunc" else m > n)], R, 14)
    for o in "umin umax smin smax usub.sat uadd.sat ssub.sat ucmp".split():
        yield group(f"in-{o}", [(o, n, into("%a", n, "%x", h) + into("%b", n, "%y", h) + (f"  %z = call i{n} @llvm.{o}.i{n}(i{n} %x, i{n} %y)\n" + back("%z", n) if o != "ucmp" else f"  %z = call i8 @llvm.ucmp.i8.i{n}(i{n} %x, i{n} %y)\n" + back("%z", 8))) for n, h in WIDTHS[1:]], R, 30)
    for o in "cttz ctlz".split(): yield group(f"in-{o}", [(o, n, into("%a", n, "%x", h) + f"  %z = call i{n} @llvm.{o}.i{n}(i{n} %x, i1 {p})\n" + back("%z", n)) for n, h in WIDTHS[1:] for p in ("true", "false")], R, 20)
    for o in "uadd sadd usub ssub umul smul".split():
        yield group(f"in-{o}-overflow", [("overflow", n, into("%a", n, "%x", h) + into("%b", n, "%y", h) + f"  %v = call {{ i{n}, i1 }} @llvm.{o}.with.overflow.i{n}(i{n} %x, i{n} %y)\n  %z = extractvalue {{ i{n}, i1 }} %v, {i}\n" + back("%z", 1 if i else n)) for n, h in WIDTHS[1:] for i in (0, 1)], R, 30)
    for o in ("addcarry", "subborrow"):
        yield group(f"in-{o}", [(o, 64, f"  %v = call {{ i8, i64 }} @llvm.x86.{o}.64(i8 {c}, i64 %a, i64 %b)\n  %z = extractvalue {{ i8, i64 }} %v, {i}\n" + back("%z", 64 if i else 8)) for c in (0, 1, 2, -1, -128) for i in (0, 1)], R, 60)
    yield group("select", [("select", n, into("%a", n, "%x", h) + into("%b", n, "%y", h) + f"  %c = trunc i64 %b to i1\n  %z = select i1 %c, i{n} {u}, i{n} {v}\n" + back("%z", n)) for n, h in WIDTHS for u, v in (("%x", "%y"), ("%x", "poison"), ("undef", "%x"))] +
        [("freeze", n, into("%a", n, "%x", h) + f"  %y = add {f}i{n} %x, %x\n  %z = freeze i{n} %y\n" + back("%z", n)) for n, h in WIDTHS for f in ("", "nuw ")], R, 10)

TYPES = {"i8": (1, 1), "i16": (2, 2), "i32": (4, 4), "i64": (8, 8), "i128": (16, 16), "ptr": (8, 8)}
def shape(R, d=2):
    c = R.random()
    if d == 0 or c < .35: return R.choice(list(TYPES)[:5])
    if c < .55: return f"[{R.randint(0, 3)} x {shape(R, d - 1)}]"
    l = ", ".join(shape(R, d - 1) for _ in range(R.randint(1, 4)))
    return f"{{ {l} }}" if c < .8 else f"<{{ {l} }}>"
def split(t):
    out, depth, cur = [], 0, ""
    for ch in t:
        depth += (ch in "[{<") - (ch in "]}>")
        if ch == "," and depth == 0: out.append(cur.strip()); cur = ""
        else: cur += ch
    return out + [cur.strip()]
def parts(t): return [t.split(" x ", 1)[1][:-1]] * int(t[1:].split()[0]) if t[0] == "[" else split(t.strip("<>")[1:-1].strip()) if t[0] in "{<" else None
def constant(t, R):
    p = parts(t)
    if p is None: n = int(t[1:]); return str(R.choice([R.getrandbits(n) - 2 ** (n - 1), -1, 1, 0]))
    if R.random() < .08: return R.choice(["zeroinitializer", "undef", "zeroinitializer"])
    if t[0] == "[" and p[:1] == ["i8"] and R.random() < .7: return 'c"' + "".join(R.choice(["a", ";", " ", "\\22", "\\\\", "\\00", "\\FF", "\\0A", ",", "]"]) for _ in p) + '"'
    l = ", ".join(f"{x} {constant(x, R)}" for x in p)
    return ("[" + l + "]") if t[0] == "[" else ("{ " + l + " }") if t[0] == "{" else ("<{ " + l + " }>")
def path(t, R):
    l = []
    while parts(t): i = R.randrange(len(parts(t))); l.append((t[0], i)); t = parts(t)[i]
    return l, t
HASH = """define internal i64 @hash(ptr %p, i64 %n) {
start:
  br label %l
l:
  %i = phi i64 [ 0, %start ], [ %j, %m ]
  %h = phi i64 [ 17, %start ], [ %g, %m ]
  %e = icmp eq i64 %i, %n
  br i1 %e, label %y, label %m
m:
  %q = getelementptr inbounds i8, ptr %p, i64 %i
  %u = load i8, ptr %q, align 1
  %v = zext i8 %u to i64
  %w = mul i64 %h, 1000003
  %g = xor i64 %w, %v
  %j = add nuw i64 %i, 1
  br label %l
y:
  ret i64 %h
}
"""
def layouts(R, k):
    """Constants, offsets, whole loads and stores, and values of random types."""
    t = shape(R, 3)
    while not parts(t): t = shape(R, 3)
    named = R.random() < .3; n = "%T" if named and t[0] != "[" else t
    text = (f"%T = type {t}\n" if n == "%T" else "") + f"@g = private unnamed_addr constant {n} {constant(t, R)}, align 16\n" + HASH
    size = f"  %e = getelementptr {n}, ptr null, i64 1\n  %n = ptrtoint ptr %e to i64\n"
    l, leaf = path(t, R); idx = ", ".join(f"i32 {i}" if c != "[" else f"i64 {i}" for c, i in l); flat = ", ".join(str(i) for _, i in l); w = 0 if leaf[0] != "i" else int(leaf[1:])
    fs = [size + "  ret i64 %n\n", f"  %p = getelementptr inbounds {n}, ptr @g, i64 0, {idx}\n  %x = ptrtoint ptr %p to i64\n  %y = ptrtoint ptr @g to i64\n  %z = sub i64 %x, %y\n  ret i64 %z\n"]
    if w: fs += [f"  %p = getelementptr inbounds {n}, ptr @g, i64 0, {idx}\n  %x = load {leaf}, ptr %p, align 1\n" + back("%x", w), f"  %v = load {n}, ptr @g, align 16\n  %x = extractvalue {n} %v, {flat}\n" + back("%x", w),
        f"  %o = alloca {n}, align 16\n" + size + f"  call void @llvm.memset.p0.i64(ptr %o, i8 7, i64 %n, i1 false)\n  %v = load {n}, ptr @g, align 16\n" + into("%a", w, "%x") + f"  %u = insertvalue {n} %v, {leaf} %x, {flat}\n  store {n} %u, ptr %o, align 16\n  %p = getelementptr {n}, ptr %o, i64 0, {idx}\n  %y = load {leaf}, ptr %p, align 1\n" + back("%y", w)]
    f0 = parts(t)[l[0][1]]
    fs += [f"  %o = alloca {n}, align {al}\n" + size + f"  call void @llvm.memcpy.p0.p0.i64(ptr align {al} %o, ptr align {al} @g, i64 %n, i1 false)\n  %p = getelementptr inbounds {n}, ptr %o, i64 0, {idx.split(',')[0]}\n  %v = load {f0}, ptr %p, align 1\n  %q = alloca {f0}, align {al}\n  store {f0} %v, ptr %q, align 1\n"
        f"  %d = getelementptr {f0}, ptr null, i64 1\n  %k = ptrtoint ptr %d to i64\n  %r = call i64 @hash(ptr %q, i64 %k)\n  ret i64 %r\n" for al in (1, 8)]
    fs += [size + "  %r = call i64 @hash(ptr @g, i64 %n)\n  ret i64 %r\n", f"  %v = load {n}, ptr @g, align 16\n  %w = call {n} @same({n} %v)\n  %c = icmp eq i64 %b, 0\n  %u = select i1 %c, {n} %w, {n} zeroinitializer\n  %o = alloca {n}, align 16\n  store {n} %u, ptr %o, align 16\n" + size + "  %r = call i64 @hash(ptr %o, i64 %n)\n  ret i64 %r\n"]
    text += f"define internal {n} @same({n} %v) {{\n  ret {n} %v\n}}\n" + "".join(fn(f"f{i}", b) for i, b in enumerate(fs))
    return job(f"layout-{k}", text, [(f"f{i}", (R.getrandbits(64), b)) for i in range(len(fs)) for b in ((0, 1) if i == len(fs) - 1 else (0,))], kind="layout")
def accesses(R):
    """Loads, stores, copies and fills at offset a of an object; what is misaligned is undefined at some address."""
    for oa, size in ((1, 24), (8, 32), (16, 32), (8, 20), (4, 20), (2, 7)):
        for t, (s, _) in TYPES.items():
            for al in (1, 2, 4, 8, 16):
                init = f"  %o = alloca [{size} x i8], align {oa}\n  call void @llvm.memcpy.p0.p0.i64(ptr %o, ptr @d, i64 {size}, i1 false)\n  %p = getelementptr i8, ptr %o, i64 %a\n"
                w = 64 if t == "ptr" else s * 8
                ld = f"  %x = load {t}, ptr %p, align {al}\n" + ("  %y = ptrtoint ptr %x to i64\n  ret i64 %y\n" if t == "ptr" else back("%x", w))
                st = (into("%b", w, "%x", 2) if t != "ptr" else "  %x = inttoptr i64 %b to ptr\n") + f"  store {t} %x, ptr %p, align {al}\n  %r = call i64 @hash(ptr %o, i64 {size})\n  ret i64 %r\n"
                cl = f"  %p = getelementptr i8, ptr @d, i64 %a\n" + ld
                text = '@d = private constant [40 x i8] c"' + "".join(f"\\{R.getrandbits(8):02X}" for _ in range(40)) + f'", align {oa}\n' + HASH + fn("load", init + ld) + fn("store", init + st) + fn("constant", cl)
                calls = [(f, (a % M, R.getrandbits(64))) for f in ("load", "store", "constant") for a in sorted({0, 1, 2, 4, 6, 8, 12, 16, size - s, size - s + 1, size, -1, -s, 40 - s, 2 ** 32, 2 ** 32 + 8})]
                yield job(f"access-{oa}-{size}-{t}-{al}", text, calls, {i: "ub" for i, c in enumerate(calls) if al > oa}, "access", "r")
    for o in ("memcpy", "memmove", "memset"):
        for oa in (1, 8):
            for al in (1, 8):
                for n in (0, 1, 7, 8, 16, 17, 41):
                    for v in ("false", "true") if n == 8 else ("false",):
                        call = f"call void @llvm.{o}.p0.p0.i64(ptr align {al} %p, ptr align {al} %q, i64 {n}, i1 {v})" if o != "memset" else f"call void @llvm.memset.p0.i64(ptr align {al} %p, i8 %v, i64 {n}, i1 {v})"
                        pre = f"  %o = alloca [40 x i8], align {oa}\n  %t = alloca [40 x i8], align {9 - oa}\n  call void @llvm.memcpy.p0.p0.i64(ptr %o, ptr @d, i64 40, i1 false)\n  call void @llvm.memcpy.p0.p0.i64(ptr %t, ptr @d, i64 40, i1 false)\n  %p = getelementptr i8, ptr %o, i64 %a\n  %v = trunc i64 %b to i8\n"
                        end = f"  {call}\n  %r = call i64 @hash(ptr %o, i64 40)\n  ret i64 %r\n"
                        text = '@d = private constant [40 x i8] c"' + "".join(f"\\{R.getrandbits(8):02X}" for _ in range(40)) + '", align 8\n' + HASH + "".join(fn(f, pre + f"  %q = getelementptr i8, ptr {x}, i64 %b\n" + end) for f, x in (("within", "%o"), ("other", "%t"), ("constant", "@d")))
                        calls = [(f, (a, b)) for f in ("within", "other", "constant") for a in (0, 1, 8, 24, 33, 40, 41) for b in (0, 3, 8, 16, 40)]
                        yield job(f"{o}-{oa}-{al}-{n}-{v}", text, calls, {i: "ub" for i, c in enumerate(calls) if al == 8 and (oa == 1 or c[0] == "other" and o != "memset") and n}, o, "r")
def addresses(R):
    """Two steps by a and b elements, with each flag; then the distance, or a load."""
    for f in ("", "inbounds ", "nuw ", "nusw ", "inbounds nuw ", "nusw nuw "):
        for g in ("", "inbounds "):
            for t, idx in (("i8", "i64 {}"), ("i64", "i64 {}"), ("i128", "i64 {}"), ("[4 x i64]", "i64 0, i64 {}"), ("{ i64, [2 x i32] }", "i64 0, i32 1, i64 {}"), ("{ i64, i64 }", "i64 {}, i32 1")):
                for base, pre in (("%o", "  %o = alloca [32 x i8], align 16\n  call void @llvm.memset.p0.i64(ptr align 8 %o, i8 9, i64 32, i1 false)\n  %n = alloca [32 x i8], align 16\n  call void @llvm.memset.p0.i64(ptr align 8 %n, i8 3, i64 32, i1 false)\n"), ("@d", ""), ("null", "")):
                    two = pre + f"  %p = getelementptr {f}{t}, ptr {base}, {idx.format('%a')}\n  %q = getelementptr {g}i8, ptr %p, i64 %b\n"
                    text = '@d = constant [32 x i8] c"0123456789abcdefghijklmnopqrstuv", align 16\n@e = constant [32 x i8] zeroinitializer, align 16\n' + fn("far", two + f"  %x = ptrtoint ptr %q to i64\n  %y = ptrtoint ptr {base} to i64\n  %z = sub i64 %x, %y\n  ret i64 %z\n") + \
                        fn("load", two + "  %x = load i8, ptr %q, align 1\n" + back("%x", 8)) + fn("same", two + f"  %x = icmp eq ptr %q, {base}\n" + back("%x", 1)) + fn("below", two + f"  %x = icmp ult ptr %q, {base}\n" + back("%x", 1))
                    s = {"i8": 1, "i64": 8, "i128": 16, "[4 x i64]": 8, "{ i64, [2 x i32] }": 4}.get(t, 16)
                    calls = [(h, (a % M, b % M)) for h in ("far", "load", "same", "below") for a in (0, 1, 2, 32 // s, 32 // s + 1, -1, 2 ** 32 // s, 2 ** 61, 2 ** 63, M // s) for b in (0, 1, -1, -a * s, 31 - a * s)]
                    yield job(f"gep-{f}-{g}-{t}-{base}".replace(" ", "").replace("%", "").replace("@", ""), text, calls, kind=f"gep {f}/{g}", mode="r")

from promises import promises
def program(R, k):
    """Random functions with branches, a loop, memory and calls; flags are set at random, seldom."""
    text, N = HASH, 12
    for i in range(N):
        vals, body, c = {64: ["%a", "%b"]}, "  %o = alloca [32 x i8], align 8\n  call void @llvm.memset.p0.i64(ptr align 8 %o, i8 1, i64 32, i1 false)\n", itertools.count()
        def get(n):
            nonlocal body
            if vals.get(n) and R.random() < .75: return R.choice(vals[n][-6:])
            if R.random() < .3: return R.choice(["true", "false"]) if n == 1 else str(R.choice([0, 1, -1, 3, 7, n - 1]))
            m = R.choice([x for x in vals if x != n and vals[x]] or [64])
            if m == n: return R.choice(vals[n])
            v = f"%v{next(c)}"; o = "trunc " + R.choice([""] * 30 + ["nuw ", "nsw "]) if m > n else R.choice(["zext ", "sext ", "zext "] * 9 + ["zext nneg "]); body += f"  {v} = {o}i{m} {R.choice(vals[m])} to i{n}\n"; vals.setdefault(n, []).append(v); return v
        def step():
            nonlocal body
            n, v, r = R.choice([1, 8, 16, 32, 64, 64, 128]), f"%v{next(c)}", R.random()
            if r < .5:
                o = R.choice("add sub mul and or xor shl lshr ashr udiv urem sdiv srem add xor".split()); x, y = get(n), get(n)
                if o in "shl lshr ashr".split() and R.random() < .95: w = f"%v{next(c)}"; body += f"  {w} = and i{n} {y}, {'false' if n == 1 else n - 1}\n"; y = w
                if o[1:] in ("div", "rem") and R.random() < .95: w = f"%v{next(c)}"; body += f"  {w} = or i{n} {y}, {'true' if n == 1 else 1}\n"; y = w
                f = "" if R.random() < .93 else {"add": "nuw ", "sub": "nsw ", "mul": "nuw nsw ", "shl": R.choice(["nuw ", "nsw "]), "or": "disjoint ", "lshr": "exact ", "ashr": "exact ", "udiv": "exact ", "sdiv": "exact "}.get(o, "")
                l = f"{o} {f}i{n} {x}, {y}"
            elif r < .62: m = R.choice([8, 32, 64, 128]); x, y = get(m), get(m); n = 1; l = f"icmp {R.choice('eq ne ult ule ugt uge slt sle sgt sge'.split())} i{m} {x}, {y}"
            elif r < .72: q, x, y = get(1), get(n), get(n); l = f"select i1 {q}, i{n} {x}, i{n} {y}"
            elif r < .9:
                n = R.choice([8, 16, 32, 64, 128]); x = get(64); w, p = f"%v{next(c)}", f"%v{next(c)}"; al = R.choice([1, min(8, n // 8)])
                body += f"  {w} = and i64 {x}, {(32 - n // 8 if n < 128 else 8) & -al & (15 if al == 1 else 24)}\n  {p} = getelementptr inbounds i8, ptr %o, i64 {w}\n"
                if R.random() < .5: y = get(n); body += f"  store i{n} {y}, ptr {p}, align {al}\n"; return
                l = f"load i{n}, ptr {p}, align {al}"
            elif i and r < .95: n = 64; x, y = get(64), get(64); l = f"call i64 @f{R.randrange(i)}(i64 {x}, i64 {y})"
            else: n = 64; l = "call i64 @hash(ptr %o, i64 32)"
            body += f"  {v} = {l}\n"; vals.setdefault(n, []).append(v)
        for _ in range(R.randint(2, 8)): step()
        at = "start"
        for s in range(R.randint(0, 3)):
            saved = {n: list(l) for n, l in vals.items()}; kind = R.random()
            if kind < .6:
                n = R.choice([8, 32, 64]); arms = 2 if kind < .35 else 3; ends = []
                if arms == 2: q = get(1); body += f"  br i1 {q}, label %b{s}x0, label %b{s}x1\n"
                else: q = get(8); w = f"%v{next(c)}"; body += f"  {w} = and i8 {q}, -125\n  switch i8 {w}, label %b{s}x0 [\n    i8 1, label %b{s}x1\n    i8 -128, label %b{s}x2\n    i8 3, label %b{s}x3\n  ]\nb{s}x3:\n  br label %b{s}x1\n"
                saved = {m: list(l) for m, l in vals.items()}
                for j in range(arms):
                    body += f"b{s}x{j}:\n"
                    for _ in range(R.randint(0, 3)): step()
                    ends.append(get(n)); body += f"  br label %j{s}\n"; vals = {m: list(l) for m, l in saved.items()}
                v = f"%v{next(c)}"; body += f"j{s}:\n  {v} = phi i{n} " + ", ".join(f"[ {e}, %b{s}x{j} ]" for j, e in enumerate(ends)) + "\n"; vals.setdefault(n, []).append(v); at = f"j{s}"
            else:
                x, y = get(64), get(64); body += f"  br label %l{s}\nl{s}:\n  %i{s} = phi i8 [ 0, %{at} ], [ %n{s}, %l{s} ]\n  %p{s} = phi i64 [ {x}, %{at} ], [ %q{s}, %l{s} ]\n  %q{s} = phi i64 [ {y}, %{at} ], [ %t{s}, %l{s} ]\n"
                vals.setdefault(8, []).append(f"%i{s}"); vals[64] += [f"%p{s}", f"%q{s}"]
                for _ in range(R.randint(1, 4)): step()
                z = get(64); body += f"  %t{s} = add i64 %p{s}, {z}\n  %n{s} = add nuw nsw i8 %i{s}, 1\n  %c{s} = icmp ult i8 %n{s}, {R.randint(1, 5)}\n  br i1 %c{s}, label %l{s}, label %e{s}\ne{s}:\n"; at = f"e{s}"
            for _ in range(R.randint(0, 3)): step()
        x, y = get(64), get(128); body += f"  %h0 = call i64 @hash(ptr %o, i64 32)\n  %h1 = xor i64 %h0, {x}\n  %h2 = zext i64 %h1 to i128\n  %h3 = add i128 %h2, {y}\n" + back("%h3", 128)
        text += fn(f"f{i}", body)
    e = edges(64, R) + edges(8, R)
    return job(f"random-{k}", text, [(f"f{i}", (R.choice(e), R.choice(e))) for i in range(N) for _ in range(8)], kind="random", mode="r")
def pointers(R, k):
    """Nested calls that hand pointers on, keep them in memory and return them.  The interpreter judges lifetimes and bounds; aliases are judged here, byte by byte, as the language reference defines them."""
    c, out, guards, state = itertools.count(), [], [], {"ub": False}
    def touch(p, n, write):
        for g in guards:
            mine = g["id"] in p[2]
            if mine and write and g["ro"]: state["ub"] = True
            for o in range(p[1], p[1] + n) if g["noalias"] else ():
                s = g["seen"].setdefault((p[0], o), set()); s |= {mine} | ({"w"} if write else set())
                if len(s) == 3: state["ub"] = True
    slots = {}
    def body(name, ptrs, depth):
        text, acc, own = "", "%b", []
        for _ in range(R.randint(0, 2) + (depth == 0) * 2):
            v, life = f"%l{next(c)}", R.random() < .3; text += f"  {v} = alloca [24 x i8], align {R.choice([8, 8, 16])}\n"; ptrs[v] = (v, 0, frozenset()); own.append((v, life))
            if life: text += f"  call void @llvm.lifetime.start.p0(i64 24, ptr {v})\n"
            text += f"  call void @llvm.memset.p0.i64(ptr align 8 {v}, i8 {R.randrange(99)}, i64 24, i1 false)\n"
        for _ in range(R.randint(2, 7)):
            x, v, r = R.choice(list(ptrs)), f"%v{next(c)}", R.random(); p = ptrs[x]
            if r < .22: text += f"  {v} = load i64, ptr {x}, align 8\n  {v}a = mul i64 {acc}, 3\n  {v}b = add i64 {v}a, {v}\n"; acc = v + "b"; touch(p, 8, False)
            elif r < .4: text += f"  store i64 {acc}, ptr {x}, align 8\n"; touch(p, 8, True)
            elif r < .52: d = R.choice([o for o in (0, 8, 16) if o != p[1]] + [24] * (R.random() < .05)) - p[1]; text += f"  {v} = getelementptr {R.choice(['inbounds ', ''])}i8, ptr {x}, i64 {d}\n"; ptrs[v] = (p[0], p[1] + d, p[2])
            elif r < .62: i = R.randrange(3); text += f"  {v} = getelementptr inbounds ptr, ptr %m, i64 {i}\n  store ptr {x}, ptr {v}, align 8\n"; slots[i] = p
            elif r < .72 and slots: i = R.choice(list(slots)); text += f"  {v}s = getelementptr inbounds ptr, ptr %m, i64 {i}\n  {v} = load ptr, ptr {v}s, align 8\n"; ptrs[v] = slots[i]
            elif r < .77: y = R.choice(list(ptrs)); o = R.choice(["memcpy", "memmove"]); text += f"  call void @llvm.{o}.p0.p0.i64(ptr align 8 {x}, ptr align 8 {y}, i64 8, i1 false)\n"; touch(ptrs[y], 8, False); touch(p, 8, True)
            elif r < .8 and any(l for _, l in own): y = R.choice([y for y, l in own if l]); text += f"  call void @llvm.lifetime.end.p0(i64 24, ptr {y})\n"; own.remove((y, True))
            elif depth < 4:
                f, args, says, inner, n = f"g{next(c)}", R.choices(list(ptrs), k=R.randint(1, 3)), [], {}, len(guards)
                for i, y in enumerate(args):
                    q, na, ro = ptrs[y], R.random() < .6, R.random() < .3; says.append(" ".join(["noalias"] * na + ["readonly"] * ro + ["align 8"] + [f"dereferenceable({R.choice([8, 24 - q[1]])})"] * (R.random() < .7 and q[1] < 24)))
                    if na or ro: g = {"id": next(c), "noalias": na, "ro": ro, "seen": {}}; guards.append(g); q = (q[0], q[1], q[2] | {g["id"]})
                    inner[f"%p{i}"] = q
                back = body((f, says), inner, depth + 1); del guards[n:]
                text += f"  {v} = call {{ ptr, i64 }} @{f}(" + "".join(f"ptr {s} {y}, " for s, y in zip(says, args)) + f"ptr %m, i64 {acc})\n  {v}p = extractvalue {{ ptr, i64 }} {v}, 0\n  {v}n = extractvalue {{ ptr, i64 }} {v}, 1\n"; ptrs[v + "p"] = back; acc = v + "n"
        if depth == 0: out.append(fn("f", "  %m = alloca [24 x i8], align 8\n" + text + f"  ret i64 {acc}\n")); return
        x = R.choice([y for y in ptrs if R.random() < .1 or ptrs[y][0] not in [o for o in ptrs if o[1] == "l"]] or list(ptrs))
        out.append(f"define {R.choice(['internal ', ''])}{{ ptr, i64 }} @{name[0]}(" + "".join(f"ptr {s} %p{i}, " for i, s in enumerate(name[1])) + f"ptr %m, i64 %b) {{\n{text}  %r0 = insertvalue {{ ptr, i64 }} poison, ptr {x}, 0\n  %r1 = insertvalue {{ ptr, i64 }} %r0, i64 {acc}, 1\n  ret {{ ptr, i64 }} %r1\n}}\n")
        return ptrs[x]
    body(None, {}, 0)
    return job(f"pointers-{k}", "".join(out), [("f", (0, R.getrandbits(64)))], {0: "ub"} if state["ub"] else {}, "pointers" + " aliased" * state["ub"], "r", hardware=k % 10 == 0)
def jobs(seeds):
    R = random.Random(1)
    yield from promises(job, fn, HASH); yield from operations(R); yield from accesses(R); yield from addresses(R)
    for k in range(150 * seeds): yield pointers(random.Random(k), k)
    for k in range(seeds): yield layouts(random.Random(k), k); yield program(random.Random(k), k)

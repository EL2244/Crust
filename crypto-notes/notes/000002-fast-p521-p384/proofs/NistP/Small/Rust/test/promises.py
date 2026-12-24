"""Promises of IR.  f(0, b) keeps the promise and f(1, b) breaks it; "ub" is by construction where the interpreter doesn't check, "open" where more than one value is allowed."""
O = "  %o = alloca [16 x i8], align 16\n  store i64 %b, ptr %o, align 8\n  %o8 = getelementptr inbounds i8, ptr %o, i64 8\n  store i64 5, ptr %o8, align 8\n  %t = alloca [16 x i8], align 16\n  store i64 7, ptr %t, align 8\n  %k = icmp eq i64 %a, 0\n"
def pick(x, y, t="ptr", v="%p"): return f"  {v} = select i1 %k, {t} {x}, {t} {y}\n"
ID = "define internal {r} ptr @g(ptr {d} %p) {f} {{\n  ret ptr %p\n}}\n"
USE = "  %n = icmp eq ptr %q, null\n  %r = zext i1 %n to i64\n  ret i64 %r\n"
O1 = "  %o1 = getelementptr inbounds i8, ptr %o, i64 1\n"
L = []
def T(name, pre, body, broken=None, kept=None): L.append((name, pre, body, broken, kept))
# attributes of pointers and numbers: at the definition, at the call, on the result; with noundef and without
for und in ("", "noundef "):
    for at, good, bad in (("nonnull", "%o", "null"), ("align 8", "%o8", "%o1"), ("align 16", "%o", "%o8"), ("dereferenceable(16)", "%o", "%o8"), ("dereferenceable(8)", "%o8", "null"), ("dereferenceable(1)", "%o1", "inttoptr (i64 8 to ptr)"),
            ("dereferenceable_or_null(9)", "null", "%o8"), ("dereferenceable_or_null(16)", "%o", "%o1"), ("nonnull align 8", "inttoptr (i64 8 to ptr)", "inttoptr (i64 4 to ptr)")):
        for where in ("d", "c", "r", "s", "rs", "dc"):
            a = und + at
            T(f"attr-{a}-{where}", ID.format(r=a * ("r" in where), d=a * ("d" in where), f=""), O + O1 + pick(good, bad) + f"  %q = call {a * ('s' in where)} ptr @g(ptr {a * ('c' in where)} %p)\n" + USE)
    for t, lo, hi, good, bad in (("i64", 1, 5, 4, 5), ("i64", 1, 5, 1, 0), ("i8", -2, 3, -1, 3), ("i8", -2, 3, 2, -3), ("i32", 0, 2, 1, 2), ("i64", 1, 0, -1, 0), ("i128", 0, 2 ** 70, 2 ** 69, 2 ** 70)):
        for where in ("d", "c", "r", "s", "rs", "dc"):
            a = f"{und}range({t} {lo}, {hi})"; c = "trunc" if t == "i128" else "zext"
            T(f"range-{a}-{bad}-{where}", f"define internal {a * ('r' in where)} {t} @g({t} {a * ('d' in where)} %p) {{\n  ret {t} %p\n}}\n", O + pick(good, bad, t) + f"  %q = call {a * ('s' in where)} {t} @g({t} {a * ('c' in where)} %p)\n" + (f"  %r = {c} {t} %q to i64\n  ret i64 %r\n" if t != "i64" else "  ret i64 %q\n"))
        T(f"meta-range-{und}{t}-{lo}-{hi}-{bad}", f"!0 = !{{{t} {lo}, {t} {hi}}}\n!1 = !{{}}\n", O + pick(good, bad, t) + f"  store {t} %p, ptr %t, align 16\n  %q = load {t}, ptr %t, align 16, !range !0{', !noundef !1' * bool(und)}\n" + (f"  %r = {'trunc' if t == 'i128' else 'zext'} {t} %q to i64\n  ret i64 %r\n" if t != "i64" else "  ret i64 %q\n"))
    for m, good, bad in (("!nonnull !1", "%o", "null"), ("!align !0", "%o8", "%o1"), ("!dereferenceable !2", "%o", "%o8"), ("!dereferenceable_or_null !2", "null", "%o8"), ("!nonnull !1, !align !0", "%o8", "null")):
        T(f"meta-{und}{m}-{bad}", "!0 = !{i64 8}\n!1 = !{}\n!2 = !{i64 16}\n", O + O1 + pick(good, bad) + f"  store ptr %p, ptr %t, align 8\n  %q = load ptr, ptr %t, align 8, {m}{', !noundef !1' * bool(und)}\n" + USE)
T("meta-range-two", "!0 = !{i8 0, i8 2, i8 5, i8 7}\n", O + pick(6, 3, "i8") + "  store i8 %p, ptr %t, align 1\n  %q = load i8, ptr %t, align 1, !range !0\n  %r = zext i8 %q to i64\n  ret i64 %r\n")
T("meta-range-call", "!0 = !{i64 0, i64 1}\ndefine internal i64 @g(i64 %x) {\n  ret i64 %x\n}\n", "  %r = call i64 @g(i64 %a), !range !0\n  ret i64 %r\n")
T("meta-noundef", "!1 = !{}\n", O + "  %t8 = getelementptr i8, ptr %t, i64 8\n" + pick("%t", "%t8") + "  %q = load i64, ptr %p, align 8, !noundef !1\n  ret i64 3\n")
T("meta-noundef-part", "!1 = !{}\n", O + "  %t4 = getelementptr i8, ptr %t, i64 4\n" + pick("%t", "%t4") + "  %q = load i64, ptr %p, align 1, !noundef !1\n  ret i64 3\n")
T("meta-invariant", "!1 = !{}\n", O + pick("%t", "%o") + "  %x = load i64, ptr %o, align 8, !invariant.load !1\n  store i64 99, ptr %p, align 8\n  %y = load i64, ptr %o, align 8, !invariant.load !1\n  ret i64 %y\n", "ub")
T("meta-scopes", "!0 = distinct !{!0}\n!1 = distinct !{!1, !0}\n!2 = !{!1}\n", O + pick("%t", "%o") + "  call void @llvm.experimental.noalias.scope.decl(metadata !2)\n  store i64 1, ptr %o, align 8, !alias.scope !2\n  store i64 2, ptr %p, align 8, !noalias !2\n  %y = load i64, ptr %o, align 8, !alias.scope !2\n  ret i64 %y\n", "ub")
T("meta-tbaa", '!0 = !{!"r"}\n!1 = !{!"c", !0, i64 0}\n!2 = !{!"a", !1, i64 0}\n!3 = !{!"b", !1, i64 0}\n!4 = !{!2, !2, i64 0}\n!5 = !{!3, !3, i64 0}\n', O + pick("%t", "%o") + "  store i64 1, ptr %o, align 8, !tbaa !4\n  store i64 2, ptr %p, align 8, !tbaa !5\n  %y = load i64, ptr %o, align 8, !tbaa !4\n  ret i64 %y\n", "ub")
for v in ("undef", "poison"):
    for where in ("d", "c", "r", "s", "rs", "dc"):
        T(f"noundef-{v}-{where}", f"define internal {'noundef' * ('r' in where)} i64 @g(i64 {'noundef' * ('d' in where)} %p) {{\n  ret i64 %p\n}}\n", O + pick(1, v, "i64") + f"  %q = call {'noundef' * ('s' in where)} i64 @g(i64 {'noundef' * ('c' in where)} %p)\n  ret i64 2\n", "ub")
    T(f"branch-{v}", "", O + pick("true", v, "i1") + "  br i1 %p, label %x, label %y\nx:\n  ret i64 1\ny:\n  ret i64 1\n", "ub")
    T(f"switch-{v}", "", O + pick(1, v, "i8") + "  switch i8 %p, label %x [\n    i8 1, label %y\n  ]\nx:\n  ret i64 1\ny:\n  ret i64 1\n", "ub")
    T(f"divide-{v}", "", O + pick(1, v, "i64") + "  %q = or i64 %p, 1\n  %r = udiv i64 0, %q\n  ret i64 %r\n")
    T(f"twice-{v}", "", O + pick(1, v, "i64") + "  %r = xor i64 %p, %p\n  ret i64 %r\n", "open")
    T(f"masked-{v}", "", O + pick(0, v, "i64") + "  %r = and i64 %p, 6510615555426900570\n  ret i64 %r\n", "open")
    T(f"stored-{v}", "", O + pick(1, v, "i64") + "  store i64 %p, ptr %t, align 8\n  %x = load i8, ptr %t, align 1\n  %c = icmp eq i8 %x, 1\n  br i1 %c, label %x1, label %y\nx1:\n  ret i64 1\ny:\n  ret i64 1\n", "ub")
    T(f"part-{v}", "", O + f"  %s = insertvalue {{ i64, i64 }} {v}, i64 4, 0\n  %u = extractvalue {{ i64, i64 }} %s, 0\n  %w = extractvalue {{ i64, i64 }} %s, 1\n" + pick("%u", "%w", "i64") + "  ret i64 %p\n")
UN = "  %t8 = getelementptr i8, ptr %t, i64 8\n" + pick("%t", "%t8") + "  %x = load i64, ptr %p, align 8\n"
T("uninit-branch", "", O + UN + "  %c = icmp eq i64 %x, 7\n  br i1 %c, label %x1, label %y\nx1:\n  ret i64 1\ny:\n  ret i64 1\n", "ub")
T("uninit-masked", "", O + UN + "  %r = and i64 %x, 6510615555426900570\n  ret i64 %r\n", "open")
T("uninit-padding", "", O + "  store { i8, i64 } { i8 1, i64 2 }, ptr %o, align 8\n  %p = getelementptr i8, ptr %o, i64 %a\n  %x = load i8, ptr %p, align 1\n  %r = zext i8 %x to i64\n  ret i64 %r\n")
T("uninit-copy", "", O + "  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %o, ptr align 8 %t, i64 16, i1 false)\n" + pick("%o", "%o8") + "  %x = load i64, ptr %p, align 8\n  ret i64 %x\n")
# aliases and effects
W2 = "  store i64 1, ptr %p, align 8\n  store i64 2, ptr %q, align 8\n  %x = load i64, ptr %p, align 8\n  ret i64 %x\n"
def alias(name, d, body, c=("", ""), broken="ub", args=("%o", "%p"), more="", good="%t", bad="%o"): T(name, more + f"define internal i64 @g(ptr {d[0]} %p, ptr {d[1]} %q) {{\n{body}}}\n", O + pick(good, bad) + f"  %r = call i64 @g(ptr {c[0]} {args[0]}, ptr {c[1]} {args[1]})\n  ret i64 %r\n", broken)
alias("noalias-both", ("noalias", "noalias"), W2); alias("noalias-first", ("noalias", ""), W2); alias("noalias-second", ("", "noalias"), W2); alias("noalias-call", ("", ""), W2, ("noalias", ""))
alias("noalias-sized", ("noalias dereferenceable(8)", "noalias dereferenceable(8)"), W2, good="%o8")
alias("noalias-read-write", ("noalias readonly", ""), "  %x = load i64, ptr %p, align 8\n  store i64 2, ptr %q, align 8\n  %y = load i64, ptr %p, align 8\n  ret i64 %y\n")
alias("noalias-write-read", ("noalias", "readonly"), "  %x = load i64, ptr %q, align 8\n  store i64 2, ptr %p, align 8\n  %y = load i64, ptr %q, align 8\n  ret i64 %y\n")
alias("noalias-reads", ("noalias readonly", "noalias readonly"), "  %x = load i64, ptr %p, align 8\n  %y = load i64, ptr %q, align 8\n  %z = add i64 %x, %y\n  ret i64 %z\n", broken=None)
alias("noalias-unused", ("noalias", "noalias"), "  store i64 2, ptr %q, align 8\n  ret i64 1\n", broken=None)
alias("noalias-callee", ("noalias", ""), "  store i64 1, ptr %p, align 8\n  call void @h(ptr %q)\n  %x = load i64, ptr %p, align 8\n  ret i64 %x\n", more="define internal void @h(ptr %q) {\n  store i64 2, ptr %q, align 8\n  ret void\n}\n")
alias("noalias-copy", ("noalias", ""), "  store i64 1, ptr %p, align 8\n  call void @llvm.memset.p0.i64(ptr align 8 %q, i8 0, i64 8, i1 false)\n  %x = load i64, ptr %p, align 8\n  ret i64 %x\n")
alias("noalias-derived", ("noalias", ""), "  %m = alloca ptr, align 8\n  store ptr %p, ptr %m, align 8\n  %d = load ptr, ptr %m, align 8\n  store i64 1, ptr %d, align 8\n  store i64 2, ptr %q, align 8\n  %x = load i64, ptr %p, align 8\n  ret i64 %x\n")
T("noalias-memory", "define internal i64 @g(ptr noalias %p, ptr %m) {\n  %q = load ptr, ptr %m, align 8\n" + W2 + "}\n", O + pick("%o8", "%o") + "  store ptr %p, ptr %t, align 8\n  %r = call i64 @g(ptr %o, ptr %t)\n  ret i64 %r\n", "ub")
T("noalias-inner", "define internal i64 @h(ptr noalias %p, ptr %q) {\n" + W2 + "}\ndefine internal i64 @g(ptr noalias %p, ptr %q, i1 %k) {\n  %s = select i1 %k, ptr %q, ptr %p\n  %r = call i64 @h(ptr %p, ptr %s)\n  ret i64 %r\n}\n", O + "  %r = call i64 @g(ptr %o, ptr %t, i1 %k)\n  ret i64 %r\n", "ub")
T("noalias-returned", "define internal ptr @g(ptr noalias %p) {\n  store i64 1, ptr %p, align 8\n  ret ptr %p\n}\n", O + "  %q = call ptr @g(ptr %o)\n  store i64 %a, ptr %o, align 8\n  %r = load i64, ptr %q, align 8\n  ret i64 %r\n")
T("noalias-result", "define internal noalias ptr @g(ptr %p) {\n  ret ptr %p\n}\n", O + pick("%t", "%o") + "  %q = call ptr @g(ptr %o)\n" + W2, "ub", "ub")
T("sret-alias", "define internal void @g(ptr noalias sret([8 x i8]) align 8 %q, ptr %p) {\n  store i64 1, ptr %q, align 8\n  %x = load i64, ptr %p, align 8\n  store i64 %x, ptr %q, align 8\n  ret void\n}\n", O + pick("%t", "%o") + "  call void @g(ptr sret([8 x i8]) align 8 %o, ptr %p)\n  %r = load i64, ptr %o, align 8\n  ret i64 %r\n", "ub")
MAY = {"w": "  br i1 %k, label %x, label %y\ny:\n  store i64 1, ptr %p, align 8\n  br label %x\nx:\n  ret i64 0\n", "r": "  br i1 %k, label %x, label %y\ny:\n  %v = load i64, ptr %p, align 8\n  ret i64 %v\nx:\n  ret i64 0\n"}
for at, does in (("readonly", "w"), ("readnone", "w"), ("readnone", "r"), ("writeonly", "r")):
    for where in "dc": T(f"{at}-{does}-{where}", f"define internal i64 @g(ptr {at * ('d' in where)} %p, i1 %k) {{\n{MAY[does]}}}\n", O + f"  %u = call i64 @g(ptr {at * ('c' in where)} %o, i1 %k)\n  %v = load i64, ptr %o, align 8\n  %r = add i64 %u, %v\n  ret i64 %r\n", "ub")
for at, does in (("memory(none)", "w"), ("memory(none)", "r"), ("memory(read)", "w"), ("memory(write)", "r"), ("memory(argmem: read)", "w"), ("memory(inaccessiblemem: readwrite)", "w")):
    for where in "dcn": T(f"{at}-{does}-{where}", f"define internal i64 @g(ptr %p, i1 %k) {at * (where == 'n')}{'#0' * ('d' in where)} {{\n{MAY[does]}}}\nattributes #0 = {{ nounwind {at} }}\n", O + f"  %u = call i64 @g(ptr %o, i1 %k){' #0' * ('c' in where)}\n  %v = load i64, ptr %o, align 8\n  %r = add i64 %u, %v\n  ret i64 %r\n", "ub")
T("argmem-through", "define internal void @g(ptr %m, ptr %p, i1 %k) #0 {\n  br i1 %k, label %x, label %y\ny:\n  %q = load ptr, ptr %m, align 8\n  store i64 1, ptr %q, align 8\n  br label %x\nx:\n  ret void\n}\nattributes #0 = { memory(argmem: readwrite) }\n", O + "  store ptr %o, ptr %t, align 8\n  call void @g(ptr %t, ptr %t, i1 %k)\n  %v = load i64, ptr %o, align 8\n  ret i64 %v\n", "ub")
for at in ("nocapture", "captures(none)"):
    T(f"{at}", f"define internal void @g(ptr {at} %p, ptr %m, i1 %k) {{\n  br i1 %k, label %x, label %y\ny:\n  store ptr %p, ptr %m, align 8\n  br label %x\nx:\n  ret void\n}}\n", O + "  store ptr %o8, ptr %t, align 8\n  call void @g(ptr %o, ptr %t, i1 %k)\n  %q = load ptr, ptr %t, align 8\n  store i64 1, ptr %q, align 8\n  %v = load i64, ptr %o, align 8\n  ret i64 %v\n", "ub")
T("returned", "define internal i64 @g(i64 returned %p, i64 %q) {\n  %r = add i64 %p, %q\n  ret i64 %r\n}\n", "  %r = call i64 @g(i64 %b, i64 %a)\n  ret i64 %r\n", "ub")
for where in "dc": T(f"noreturn-{where}", f"define internal void @g() {'#0' * ('d' in where)} {{\n  ret void\n}}\nattributes #0 = {{ noreturn }}\n", O + f"  br i1 %k, label %x, label %y\ny:\n  call void @g(){' #0' * ('c' in where)}\n  br label %x\nx:\n  ret i64 1\n", "ub")
T("initializes", "define internal void @g(ptr initializes((0, 8)) %p, i1 %k) {\n  br i1 %k, label %y, label %x\ny:\n  store i64 1, ptr %p, align 8\n  br label %x\nx:\n  ret void\n}\n", O + "  call void @g(ptr %o, i1 %k)\n  %v = load i64, ptr %o, align 8\n  ret i64 %v\n", "ub")
T("dead_on_return", "define internal void @g(ptr dead_on_return %p) {\n  ret void\n}\n", O + pick("%t", "%o") + "  call void @g(ptr %p)\n  %v = load i64, ptr %o, align 8\n  ret i64 %v\n", "ub")
T("writable", "@c = constant i64 3, align 8\ndefine internal i64 @g(ptr writable dereferenceable(8) %p) {\n  %v = load i64, ptr %p, align 8\n  ret i64 %v\n}\n", O + pick("%o", "@c") + "  %v = call i64 @g(ptr %p)\n  ret i64 %v\n", "ub")
T("harmless", 'define internal i64 @g(i64 %p) unnamed_addr #0 {\n  ret i64 %p\n}\nattributes #0 = { inlinehint nonlazybind nounwind uwtable "probe-stack"="inline-asm" "target-cpu"="x86-64" }\nattributes #1 = { cold }\n', "  %r = call noundef i64 @g(i64 noundef %a) #1\n  ret i64 %r\n")
from promises2 import more
more(T, O, O1, pick, USE)
def promises(job, fn, HASH):
    import re
    for name, pre, body, broken, kept in L:
        calls = [("f", (a, b)) for a in (0, 1) for b in (3, 2 ** 64 - 2)]
        made = {i: (broken if c[1][0] else kept) for i, c in enumerate(calls) if (broken if c[1][0] else kept)}
        lay = {"layout": pre[:pre.index("\n") + 1]} if pre.startswith("target") else {}
        yield job("promise-" + re.sub(r"[^\w.-]+", "_", name), pre[len(lay.get("layout", "")):] + fn("f", body), calls, made, re.sub(r"-(rs|dc|[dcrsn])$", "", name), "r" if re.match("extra-[PU]|noalias|sret-alias|readonly|nocapture|captures", name) else "rc", **lay)      # C with restrict is refused by Check/Clang

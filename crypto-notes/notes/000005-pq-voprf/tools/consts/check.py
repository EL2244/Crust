#!/usr/bin/env python3
"""Fails unless SPEC.md, params/bounds.md, params/suites.json and the Lean dump of the translated Rust (tools/consts/Dump.lean) hold the
same numbers. It writes out from the dump what the documents must say, computes the parameter digests and the sampler's tables by the
rules that SPEC.md states, and uses none of the generators.
usage: check.py [selftest]"""
import functools, hashlib, itertools, json, math, pathlib, re, subprocess, sys, textwrap
root = pathlib.Path(__file__).resolve().parent.parent.parent
spec, sec = ((root / f).read_text() for f in ("writeup/SPEC.md", "params/bounds.md"))
J = json.loads((root / "params/suites.json").read_text())
lk = str(root / "tools/lk")
mods = re.findall(r"^import (\S+)", (root / "tools/consts/Dump.lean").read_text(), re.M)
subprocess.run([lk, "build", *mods], check=True, stdout=subprocess.DEVNULL)
L = json.loads(subprocess.run([lk, "env", "lean", "--run", "../tools/consts/Dump.lean"], check=True, capture_output=True, text=True).stdout)
bad = []
def same(what, a, b):
    if a != b: bad.append(f"differs: {what}: {str(a)[:160]} / {str(b)[:160]}")
def block(text, name): return re.search(f"<!-- BEGIN {name} -->\n(.*?)<!-- END {name} -->", text, re.S)[1]
def cells(text): return [[c.strip() for c in l.strip("|").split("|")] for l in text.splitlines() if l.startswith("|") and not l.startswith("|---")]
names = list(L["suites"])

R, C = L["suites"], L["caps"]
def get(s, path):
    for a in path.split("."): s = s[int(a)] if isinstance(s, list) else s[a]
    return s
def width(l):
    W = 1
    for z1, z2 in l: W = z1 * z1 * W + z2 * z2
    (v,) = {"%.2f" % (math.log2(W * x) / 2) for x in (2143.08, 2143.10)}  # the bounds on s0^2 of Sample.s0_sq_bounds
    return v
def root2(x): r = math.isqrt(x); return r if r * r == x else "not a square"
lads = ["lad_r", "lad_w", "lad_y1", "lad_y2", "lad_beta", "pk.lad_g"]
def rows(title, pairs, pre=""):
    out = [[title, "JSON key", *names]]
    for w in pairs.split():
        t, k = w.split("=") if "=" in w else (w, w); k = pre + k; sq = dict(B="b_sq", W="w_sq", CL="lc_sq").get(k)
        out.append([t, k] + [str(root2(R[n][sq])) if sq else ("2^" if t == "D" else "") + str(get(R[n], k)) for n in names])
    return out
def least(n):  # the longest request without the most siblings that l leaves can need
    l, d = R[n]["client"]["ell"], R[n]["client"]["log_d"]; c = (l - 1).bit_length()
    return L["sizes"][n]["request_max"] - 8 * C["hw"] * (l * (d - c) + 2 ** c - l)
grp = lambda g: f"{g['f2']}, {g['fb']}, {g['nb'] if g['spectral'] else '-'}"
TABLES = (rows("shape", "N=deg n d m tau G=cts ns=slots n_main reps f=fold q qb gen e bK=beta du dv")
    + rows("bounds", "L=weight J_0=j1 J_1=j2 T_0^2=t1_sq T_1^2=t2_sq zb_0=zb1 zb_1=zb2 Bd=B Wd=W CL Fh2=fh_sq kappa_beta")
    + [["log2 width of " + k.split(".")[-1], k] + [width(get(R[n], k)) for n in names] for k in lads]
    + rows("client proof", "D=log_d k nr=rows nu=mu l=ell eta gr=grind", "client.")
    + rows("key proof", "D=log_d k nr=rows l=ell eta nrep=rho gr=grind J_g=jg T_g^2=tg2 zb_g=zbg", "pk.")
    + [[f"group {i}: F2, fb, nb", "pk.groups"] + [grp(R[n]["pk"]["groups"][i]) for n in names] for i in range(3)]
    + [["bytes (informative)", "JSON key", *names]]
    + [[k, dict(body="sizes.pk", pk_max="-").get(k, "sizes." + k)] + [str(L["sizes"][n][k]) for n in names] for k in L["sizes"][names[0]]]
    + [["request_" + k, "-"] + [str(least(n) + x * 8 * C["hw"] * R[n]["client"]["ell"] * R[n]["client"]["log_d"]) for n in names] for x, k in enumerate(("least", "loose"))])
wrap = lambda t: ["    " + x for x in textwrap.wrap(t, 116)]
poly = lambda t: " ".join(f"{v:+d}" + (f" Y^{i}" if i else "") for i, v in enumerate(t) if v).lstrip("+")
one = lambda k, d=None: (lambda v: v[0] if all(x == v[0] for x in v) else "suites differ")([R[n][k] for n in names if d in (None, R[n]["d"])])
APP = wrap(f"p = {one('p')}") + wrap(f"lp = {one('l')} = " + " * ".join(map(str, L["l_factors"]))) + wrap(f"gp = {one('g')}")
for d in (256, 64): APP += wrap(f"t_{d} = {poly(one('t', d))}") + wrap(f"y_{d} = {one('y0', d)}")
APP += ["COS[0..257]:"] + wrap(" ".join(map(str, one("cos_t"))))
for n in names:
    APP += [f"**{n}.**"] + wrap("pd (hex bytes): " + L["pd"][n].to_bytes(8 * C["hw"], "little").hex())
    for k in lads: APP += wrap(k.split(".")[-1] + ": " + " ".join(f"({a},{b})" for a, b in get(R[n], k)))
    for i, g in enumerate(R[n]["pk"]["groups"]): APP += wrap(f"bd, group {i}: " + " ".join(map(str, g["bd"]))) if g["spectral"] else []
LENGTHS = [["Nh", str(8 * C["hw"])], ["Np", str((one("p").bit_length() + 7) // 8)], ["Nw", str(C["wide"])], ["bits of p", str(one("p").bit_length())]]
pmax = next(r[1:] for r in L["bounds"] if r[0] == "p_max")
PROSE = ["p_max = " + ", ".join(f"2^-{int(-float(x))} ({n})" for n, x in zip(names, pmax) if x != "-") + ".", f"kappa = {C['kappa']}. Caps: {C['blind']} Blind attempts, {C['keygen']} KeyGen attempts, {C['tag']} tag tries, {C['tries']} tries per sampled element.",
    f"shorter than {C['input']} bytes", f"tg(kind, index) = 0x{C['tag0'] >> 56:02x} * 2^56 + 0x{C['tag0'] >> 48 & 255:02x} * 2^48 + id * 2^40 + kind * 2^32 + index",
    f"The version byte (0x{C['tag0'] >> 48 & 255:02x},",
    f"sys = 0x{L['tags']['client']:02x} for the client proof and 0x{L['tags']['key']:02x} for the key proof"]
def leaves(x, path=""):
    if isinstance(x, dict): return {p: v for k in x for p, v in leaves(x[k], f"{path}.{k}").items()}
    if isinstance(x, list) and x and isinstance(x[0], dict): return {p: v for i, y in enumerate(x) for p, v in leaves(y, f"{path}.{i}").items()}
    return {path[1:]: x}
def look(s, k):
    F = J["field"]; r = F["rings"][str(s["d"])]
    v = dict(p=F["p"], l=F["l"], g=F["g"], t=r["t"], y0=r["y0"], cos_t=J["cos_t"]).get(k) or get(s, k)
    return v["steps"] if isinstance(v, dict) else v if isinstance(v, list) else int(v)
RULES = (r'SHAKE256\("([^"]*)" \|\| js\)', r"w_j = 2 \((\d+)/(\d+)\)\^\(j\^2\) for 1 <= j <= (\d+),", r"when j < (\d+) and 0 when j >= \1, and Rm = 2\^31 - sum a_j = (\d+)\.")
@functools.cache
def tables(x, y, top, cut):
    """Rm, FAST and SLOW, as the paragraph on the sampler's tables defines them."""
    w = [(2 if j else 1) * x ** (j * j) * y ** (top * top - j * j) for j in range(top + 1)]; Z = sum(w)
    a = [(v << 31) // Z * (j < cut) for j, v in enumerate(w)]; rm = 2 ** 31 - sum(a)
    b = [(((v << 31) - u * Z) << 127) // (rm * Z) for u, v in zip(a, w)]; b[0] += 2 ** 127 - sum(b)
    return rm, list(itertools.accumulate(a[:cut])), list(itertools.accumulate(b[:top]))

def check(spec, sec):
    bad.clear()
    # suites.json
    same("suite names", [s["name"] for s in J["suites"]], names); same("factors", [int(x) for x in J["field"]["l_factors"]], L["l_factors"])
    for s in J["suites"]:
        n = s["name"]
        for k, v in leaves(R[n]).items(): same(f"{n} {k}", v, look(s, k))
        same(n + " pd", L["pd"][n].to_bytes(8 * C["hw"], "little").hex(), s["pd"])
        same(n + " B, W, CL", [int(s[k]) ** 2 for k in ("B", "W", "CL")], [R[n][k] for k in ("b_sq", "w_sq", "lc_sq")])
        same(n + " sizes", {dict(pk="body").get(k, k): v for k, v in s["sizes"].items()}, {k: v for k, v in L["sizes"][n].items() if k != "pk_max"})
    # SPEC 1, 2.2, Appendix A and the constants in the text
    same("SPEC 1", [[r[0], r[1], r[2].split(",")[0], *r[3:5]] for r in cells(spec.split("## 2. Parameters")[0])[1:]],
         [[n, str(R[n]["id"]), ("plain", "verifiable", "batch")[R[n]["mode"]], ("no", "yes")[R[n]["tau"] - 1], str(R[n]["n_main"])] for n in names])
    same("SPEC 2.1", [r[:2] for r in cells(block(spec, "lengths"))[1:]], LENGTHS)
    for a, b in itertools.zip_longest(cells(block(spec, "suites")), TABLES): same("SPEC 2.2", a, b)
    app = [l.split(" Ladders")[0] for l in block(spec, "appendix").splitlines() if l.startswith(("    ", "**", "COS"))]
    for a, b in itertools.zip_longest(app, APP): same("Appendix A", a, b)
    for x in PROSE: same("SPEC text: " + x, spec.count(x), 1)
    (label,), ((x, y, top),), ((cut, rm),) = (re.findall(r, spec) for r in RULES)
    for n in names: same(n + " digest", hashlib.shake_256((label + json.dumps(R[n], sort_keys=True, separators=(",", ":"))).encode()).digest(8 * C["hw"]), L["pd"][n].to_bytes(8 * C["hw"], "little"))
    same("sampler tables", tables(*map(int, (x, y, top, cut))), (int(rm), L["fast"], L["slow"]))
    # SPEC 3.1
    T = []
    for r in cells(spec.split("### 3.1")[1].split("### 3.2")[0])[1:]:
        ks, ns = r[0].split(", "), r[1].split(", ")
        if ".." in ks: ks = [hex(i) for i in range(int(ks[0], 16), int(ks[-1], 16) + 1)]
        T += [(a, int(b.removeprefix("sys + "), 0), b.startswith("sys")) for a, b in zip(ns, ks, strict=True)]
    rs = re.findall(r"pub const (N_)?(\w+): u8", (root / "code/core/src/tags.rs").read_text())
    same("hash kinds", T, [(a, L["tags"].get(a), bool(b)) for b, a in rs if not a.startswith("SYS")])
    # params/bounds.md
    for a, b in itertools.zip_longest(cells(block(sec, "bounds")), [["log2 of", *names]] + L["bounds"]): same("bounds table", a, b)
    same("repair", [round(float(x) * 10) for x in re.search(r"searching nonces takes 2\^([\d.]+) to 2\^([\d.]+) Keccak", sec).groups()], L["repair"])
    for s, i in zip(J["suites"], L["inputs"], strict=True):
        same(i[0] + " inputs", (s["name"], s["client"]["a"], s["pk"]["a"]), (i[0], int(i[1]), int(i[2])))
    return list(bad)

out = check(spec, sec); print(*out, sep="\n")
if not out and sys.argv[1:] == ["selftest"]:  # changing a number or a name, or dropping or repeating a line, must be noticed
    kinds = "| 0x00" + spec.split("\n| 0x00")[1].split("\n\n")[0]
    for text, part in ((spec, block(spec, "suites")), (spec, block(spec, "appendix")), (spec, kinds), (sec, block(sec, "bounds"))):
        o = text.index(part); edits = []
        for m in re.finditer(r"^(\| |    ).*\n", part, re.M):
            edits += [(m.start(), m.end(), ""), (m.start(), m.end(), m[0] * 2)]
            line = "|".join(m[0].split("|")[:3]) if part is kinds else m[0]
            edits += [(m.start() + w.start(), m.start() + w.start() + 1, "7" if w[0] != "7" else "8") for w in re.finditer(r"[\w+-](?![\w.])", line)]
        for a, b, x in edits:
            t = text[:o + a] + x + text[o + b:]
            try: seen = check(*((t, sec) if text is spec else (spec, t)))
            except ValueError: seen = True
            if not seen: out.append(x); print("selftest: not noticed:", text[o + a - 30:o + b])
    for r in RULES:
        m = re.search(r, spec)
        for i in range(1, len(m.groups()) + 1):
            if not check(spec[:m.start()] + m[0].replace(m[i], m[i][:-1] + "07"[m[i][-1] == "0"]) + spec[m.end():], sec): out.append(m[i]); print("selftest: not noticed:", m[i])
print("consts:", "FAILED" if out else "SPEC.md, bounds.md, suites.json and the Rust agree"); sys.exit(bool(out))

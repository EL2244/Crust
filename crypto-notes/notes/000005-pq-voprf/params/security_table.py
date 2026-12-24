#!/usr/bin/env python3
"""Recomputes the tables of params/bounds.md from suites.json."""
import json, os, re, subprocess, sys
from math import ceil, comb, gcd
from mpmath import mp, mpf, log, exp, pi, sqrt, binomial
mp.prec = 300
here = os.path.dirname(os.path.abspath(__file__)); J = json.load(open(here + "/suites.json"))
lg = lambda x: float(log(mpf(x), 2)); s0 = pi / log(mpf(2048) / 2045)
fr = lambda a, b: mpf(a) / mpf(b)
TP = {int(d): [int(c) for c in r["t"]] for d, r in J["field"]["rings"].items()}
def rounds(z, q):
    D, k, l, th = 1 << z["log_d"], z["k"], z["ell"], z["a"]; dg = k + l
    return fr(comb(D, dg + 2), max(1, comb(th, dg + 1)) * q ** z["eta"]), fr(comb(th, l), comb(D, l) << z["grind"])
def tail(Jr, k, F2, s2, u):
    r = mpf(1)
    for i in range(k): r *= mpf(Jr + 2 * i) * (F2 + 2 * i * s2) / (2 * (2 * i + 1) * mpf(u) ** 2)
    return r
def proj(Jr, x, T2, B2, q):
    assert int(T2) * x[1] <= x[0] * int(B2) and 9 * int(B2) <= q * q
    return min(exp(fr(*tt) * fr(*x)) * fr(*m0) ** Jr for tt, m0 in J["projection_certificates"])
def ladder(z):
    W = 1
    for z1, z2 in z["steps"]:
        V = z1 * z1 * W + z2 * z2; assert gcd(z1, z2) == 1 and V <= 82 * W; W = V
    assert W == int(z["W"])
def k1star(s):
    "The key certificate's bounds imply the published sigma_1 and sigma_v"
    d, N = s["d"], s["deg"]; t = TP[d]; g = s["pk"]["groups"]
    a2 = [abs(sum(c * exp(1j * pi * (2 * i + 1) * j / d) for j, c in enumerate(t) if c)) ** 2 for i in range(d // 2)]
    G = lambda h, i: fr(int(h["bd"][i]) + int(h["e"]), 2 ** J["kappa"]) if h["spectral"] else mpf(N // 2 * int(h["f2"]))
    assert max(a2) <= fr(*s["t_s1sq"])
    assert all(a2[i] * G(g[0], i) <= mpf(s["sigma1_sq"]) and a2[i] ** 2 * G(g[1], i) <= mpf(s["sigma_v"]) ** 2 for i in range(d // 2))
out = subprocess.run([sys.executable, here + "/../tools/gen/privacy.py"], capture_output=True, text=True, check=True).stdout
THM = open(here + "/../lean/Sylvanite/Spec/ParSuites.lean").read()
LEAN = {l.split()[0]: float(l.split()[-1]) for l in out.splitlines() if "attempt with samplers" in l}
rows = {}; rep = []
def put(k, v): rows.setdefault(k, []).append(v)
b = lambda x: "%.1f" % (ceil(lg(x) * 10 - 1e-9) / 10)  # errors are rounded up
bm = lambda x: b(x * 1.002)  # with room for the rational bounds of Proof/Math/Numbers/Check.lean
for s in J["suites"]:
    q, G, N, n, m, tau, d, L = int(s["q"]), s["cts"], s["deg"], s["n"], s["m"], s["tau"], s["d"], s["weight"]
    c, p = s["client"], s["pk"]; K = mpf(q) ** s["e"];  w2 = lambda x: s0 * int(s[x]["W"]); La = lambda z: len(z["steps"]) + 1
    for z in ("lad_r", "lad_w", "lad_y1", "lad_y2", "lad_beta"): ladder(s[z])
    ladder(p["lad_g"]); k1star(s)
    prj = max(proj(s["j1"], s["x1"], s["t1_sq"], s["b_sq"], q), proj(s["j2"], s["x2"], s["t2_sq"], s["w_sq"], q)); prg = proj(p["jg"], p["xg"], p["tg2"], p["B2"], q)
    assert max(prj, prg) <= mpf(2) ** -s["lam"]; prj = prg = mpf(2) ** -s["lam"]  # the certified level
    put("eps_prj, client / key", "%s / %s" % (b(prj), b(prg)))
    e1, e4 = rounds(c, q); assert c["a"] >= c["k"] + c["ell"] and c["k"] >= 2 * c["mu"]
    put("client proof: degree / sumcheck / queries", "%s / %s / %s" % (b(e1), b(2 / K), b(e4))); put("client proof error", b(max(e1, e4, 2 / K, prj)))
    f1, f4 = rounds(p, q); assert p["a"] >= 2 * (p["k"] + p["ell"]) + p["k"] - 1
    put("key proof: degree / batching / queries", "%s / %s / %s" % (b(f1), b(mpf(q) ** -p["rho"]), b(f4))); put("eps_pk", b(max(f1, f4, mpf(q) ** -p["rho"], prg)))
    rep += [lg(fr(comb(1 << z["log_d"], z["ell"]) << z["grind"], comb(dg, z["ell"]))) for z, dg in ((c, c["k"] + c["ell"]), (p, 3 * p["k"] + 2 * p["ell"] - 1))]
    rank = (2 * c["mu"] - 2) / K; put("eps_rank", b(rank)); put("leaf min-entropy, client / key (bits)", "%d / %d" % (c["rows"] * lg(q), p["rows"] * lg(q)))
    st2 = fr(*s["t_s1sq"]); F = [int(g["f2"]) for g in p["groups"]]; s1, sv, fh, t2 = mpf(s["sigma1_sq"]), mpf(s["sigma_v"]), int(s["fh_sq"]), s["t_l2sq"]
    s2 = mpf(s["sigma2"]); assert s2 >= sv + sqrt(st2 * d / 2 * F[2])
    sM = s1 + (1 + L * L) * st2 + (tau - 1) * (1 + d // 2 * fh); FM = G * N * (min(s1, st2 * F[0]) + tau * m * (1 + L * L) * t2 + (tau - 1) * m * (1 + fh))
    FK = G * N * (min(sv, st2 * sqrt(F[1])) + sqrt(st2 * F[2] * m)) ** 2
    assert sM <= int(s["sM_sq"]) and FM <= int(s["FM_sq"]) and FK <= int(s["FK_sq"]); sM, FM, FK = (int(s[k]) for k in ("sM_sq", "FM_sq", "FK_sq"))  # rounded up
    d0, d1 = tail(s["j1"], s["k1"], FM, sM, s["u1"]), tail(s["j2"], s["k2"], FK, s2 ** 2, s["u2"]); kb = s["kappa_beta"]
    bud = 4 ** kb / w2("lad_beta") + s1 / w2("lad_r") + s2 ** 2 / w2("lad_w") + mpf(s["u1"]) ** 2 / w2("lad_y1") + mpf(s["u2"]) ** 2 / w2("lad_y2")
    Dm = G * tau * m * N; eps1 = 2 * exp(-pi / bud) * (1 + mpf(2) ** -200)
    put("4 Dm eps1 / d_0 / d_1", "%s / %s / %s" % (bm(4 * Dm * eps1), bm(d0), bm(d1)))
    calls = [m * N * La(s["lad_w"])] * G + [m * N * La(s["lad_beta"])] * G * tau + [n * N * La(s["lad_r"])] * 2 * G + [s["j1"] * La(s["lad_y1"]), s["j2"] * La(s["lad_y2"])]
    assert max(calls) <= 1 << 17
    ovf = lambda M: binomial(M + 1, 17) * fr(549, 2 ** 31) ** 17; sb = sqrt(w2("lad_beta"))
    smp = sum(M * mpf(2) ** -116 + ovf(M) for M in calls) + Dm * (pi / (4 * sb * sb) + 4 * (mpf(2) ** -64 + mpf(2) ** (kb - 128)) / sb + mpf(2) ** -150)
    put("eps_smp", bm(smp))
    put("eps_att / eps_ses over typed oracles, without eps_zk and T terms (b of the claims is simBits)", "%d / %d" % (ceil(LEAN[s["name"]]), -int(re.search(r"abbrev viewBits_%s : Nat := (\d+)" % s["name"], THM)[1])))
    H = s["slots"] - s["n_main"]
    put("p_max", "-" if s["mode"] == 0 else b(mpf(2) ** -H if s["mode"] == 1 else (1 + fr(H, 2 ** 64)) ** H / comb(H, s["reps"])))
    B, W, CL = int(s["B"]), int(s["W"]), int(s["CL"]); assert 2 * L * B < q and (tau == 1 or (1 + fh + t2) * B * B < q * q)
    put("decryption margin: (CL Bd/L + Wd)/(q/2)", "%.3f" % (-(-2000 * (CL * B + L * W) // (L * q)) / 1000))
    sg = s0 * int(p["lad_g"]["W"]); Ft = sum(F); best = min(((-p["jg"] / (2 * a) * lg(1 - pi * a * (a - 1) * Ft / sg) + s["lam"] / a, a) for a in range(2, 5000) if pi * a * (a - 1) * Ft < sg))
    put("Renyi loss at 2^-%d (bits), order a" % s["lam"], "%.2f, %d" % (ceil(best[0] * 100 + .05) / 100, best[1]))
t = "| log2 of | " + " | ".join(s["name"] for s in J["suites"]) + " |\n|" + "---|" * (1 + len(J["suites"])) + "\n" + "".join("| %s | %s |\n" % (k, " | ".join(v)) for k, v in rows.items())
est = [l for l in open(here + "/check.out") if l.startswith(("| MLWE", "| accept"))]
t2 = "| | " + " | ".join(s["name"] for s in J["suites"]) + " |\n|" + "---|" * (1 + len(J["suites"])) + "\n" + "".join(est).replace("None", "-") + "\n" + "".join(l for l in open(here + "/check.out") if l.startswith("ML-KEM"))
print(t + t2)
def once(pattern, new, x):
    x, n = re.subn(pattern, new, x, flags=re.S); assert n == 1, pattern
    return x
f = here + "/bounds.md"; x = old = open(f).read()
for name, body in (("bounds", t), ("estimates", t2)): x = once(r"(<!-- BEGIN %s -->\n).*?(<!-- END %s -->)" % (name, name), lambda mm: mm.group(1) + body + mm.group(2), x)
x = once(r"(searching nonces takes) 2\^[\d.]+ to 2\^[\d.]+", lambda mm: mm[1] + " 2^%.1f to 2^%.1f" % (int(min(rep) * 10) / 10, ceil(max(rep) * 10) / 10), x)
if x != old: open(f, "w").write(x)

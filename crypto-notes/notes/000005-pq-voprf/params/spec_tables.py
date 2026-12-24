#!/usr/bin/env python3
"""Rewrites the generated parts of writeup/SPEC.md from params/suites.json."""
import json, math, os, re, textwrap
root = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
J = json.load(open(os.path.join(root, "params/suites.json")))
S = J["suites"]

def table(title, rows):
    out = ["| %s | JSON key | %s |" % (title, " | ".join(s["name"] for s in S)), "|---" * (len(S) + 2) + "|"]
    for name, key, f in rows:
        out.append("| %s | %s | %s |" % (name, key, " | ".join(str(f(s)) for s in S)))
    return "\n".join(out) + "\n"

def get(path):
    def f(s):
        for k in path.split("."):
            s = s[int(k)] if isinstance(s, list) else s[k]
        return s
    return f
R = lambda *pairs: [(n, k, get(k)) for n, k in pairs]
grp = lambda i: ("group %d: F2, fb, nb" % i, "pk.groups", lambda s: "%s, %s, %s" % (s["pk"]["groups"][i]["f2"], s["pk"]["groups"][i]["fb"], s["pk"]["groups"][i]["nb"] if s["pk"]["groups"][i]["spectral"] else "-"))
lads = [("lad_r", "lad_r"), ("lad_w", "lad_w"), ("lad_y1", "lad_y1"), ("lad_y2", "lad_y2"), ("lad_beta", "lad_beta"), ("lad_g", "pk.lad_g")]

F, nh = J["field"], len(S[0]["pd"]) // 2
words = re.search(r"FP_WORDS: usize = (\d+)", open(os.path.join(root, "code/core/src/params.rs")).read())[1]
lengths = "| name | value | meaning |\n|---|---|---|\n" + "".join("| %s | %s | %s |\n" % r for r in (("Nh", nh, "bytes of a digest, a seed and an output"),
    ("Np", F["p_bytes"], "bytes of an element of F_p"), ("Nw", words, "words reduced mod p to hash or sample into F_p"), ("bits of p", int(F["p"]).bit_length(), "")))
def least(s):  # the longest request less the most siblings that l leaves of a tree of depth log D can need
    l, d = s["client"]["ell"], s["client"]["log_d"]; c = (l - 1).bit_length()
    return s["sizes"]["request_max"] - nh * (l * (d - c) + 2 ** c - l)
bits = lambda s: s["slots"] - s["n_main"] if s["mode"] == 1 else int(math.log2(math.comb(s["slots"] - s["n_main"], s["reps"])))

body = table("shape", R(("N", "deg"), ("n", "n"), ("d", "d"), ("m", "m"), ("tau", "tau"), ("G", "cts"), ("ns", "slots"), ("n_main", "n_main"),
    ("reps", "reps"), ("f", "fold"), ("q", "q"), ("qb", "qb"), ("gen", "gen"), ("e", "e"), ("bK", "beta"), ("du", "du"), ("dv", "dv"))) + "\n"
body += table("bounds", R(("L", "weight"), ("J_0", "j1"), ("J_1", "j2"), ("T_0^2", "t1_sq"), ("T_1^2", "t2_sq"), ("zb_0", "zb1"), ("zb_1", "zb2"),
    ("Bd", "B"), ("Wd", "W"), ("CL", "CL"), ("Fh2", "fh_sq"), ("kappa_beta", "kappa_beta"))
    + [("log2 width of " + n, k, (lambda k: lambda s: "%.2f" % get(k)(s)["log2_s"])(k)) for n, k in lads]) + "\n"
body += table("client proof", [("D", "client.log_d", lambda s: "2^%d" % s["client"]["log_d"])] + R(("k", "client.k"), ("nr", "client.rows"), ("nu", "client.mu"),
    ("l", "client.ell"), ("eta", "client.eta"), ("gr", "client.grind"))) + "\n"
body += table("key proof", [("D", "pk.log_d", lambda s: "2^%d" % s["pk"]["log_d"])] + R(("k", "pk.k"), ("nr", "pk.rows"), ("l", "pk.ell"), ("eta", "pk.eta"),
    ("nrep", "pk.rho"), ("gr", "pk.grind"), ("J_g", "pk.jg"), ("T_g^2", "pk.tg2"), ("zb_g", "pk.zbg")) + [grp(0), grp(1), grp(2)])
body += "\nA group with nb = \"-\" is not spectral. Ladders and the tables bd are in Appendix A.\n"
if all("sizes" in s for s in S):
    body += "\n" + table("bytes (informative)", [("body" if k == "pk" else k, "sizes." + k, get("sizes." + k)) for k in S[0]["sizes"]]
        + [("pk_max", "-", lambda s: 2 + s["sizes"]["pk"] + s["sizes"]["pi_pk_max"]), ("request_least", "-", least),
           ("request_loose", "-", lambda s: least(s) + nh * s["client"]["ell"] * s["client"]["log_d"])])
body += "\nA wrong answer passes the check slots with probability about p_max = %s.\n" % ", ".join("2^-%d (%s)" % (bits(s), s["name"]) for s in S if s["mode"])

wrap = lambda t: "\n".join(textwrap.wrap(t, 120, initial_indent="    ", subsequent_indent="    ", break_long_words=True))
def poly(c): return " ".join(("%+d" % v if i == 0 else "%+d Y^%d" % (v, i)) for i, v in enumerate(c) if v).lstrip("+")
app = "## Appendix A. Constants\n\nIntegers are decimal. t'_d is determined by t_d t'_d = p.\n\n"
for n, v in (("p", F["p"]), ("lp", F["l"] + " = " + " * ".join(F["l_factors"])), ("gp", F["g"])): app += wrap("%s = %s" % (n, v)) + "\n"
for dd in ("256", "64"):
    r = F["rings"][dd]; app += wrap("t_%s = %s" % (dd, poly(r["t"]))) + "\n" + wrap("y_%s = %s" % (dd, r["y0"])) + "\n"
app += "\nCOS[0..257]:\n\n" + wrap(" ".join(map(str, J["cos_t"]))) + "\n"
for s in S:
    app += "\n**%s.** Ladders as (z1,z2) pairs; bd[0..d/2] of the spectral groups.\n\n" % s["name"]
    if "pd" in s: app += wrap("pd (hex bytes): %s" % s["pd"]) + "\n"
    for n, k in lads: app += wrap("%s: %s" % (n, " ".join("(%d,%d)" % tuple(x) for x in get(k)(s)["steps"]))) + "\n"
    for i, g in enumerate(s["pk"]["groups"]):
        if g["spectral"]: app += wrap("bd, group %d: %s" % (i, " ".join(map(str, g["bd"])))) + "\n"

path = os.path.join(root, "writeup/SPEC.md"); t = open(path).read()
for tag, new in (("lengths", lengths), ("suites", body), ("appendix", app)):
    t, c = re.subn(r"(<!-- BEGIN %s -->\n).*?(<!-- END %s -->)" % (tag, tag), lambda m: m.group(1) + new + m.group(2), t, flags=re.S)
    assert c == 1
open(path, "w").write(t)

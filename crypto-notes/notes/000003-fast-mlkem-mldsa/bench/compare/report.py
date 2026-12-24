#!/usr/bin/env python3
"""Pools the runs of compare.py, and prints tables.

  report.py tsv "CPU NAME=DIR[,DIR..]" ..      writes results/speed.tsv from the out/ folders of one or more machines per CPU
  report.py warm "CPU NAME=DIR[,DIR..]" ..     writes results/warm.tsv: the least time of this library over warm runs
  report.py forced "CPU NAME=DIR[,DIR..]" ..   writes results/forced512.tsv from runs with FORCE=3
  report.py builds                             writes results/builds.tsv from plugs/*/lib.json
  report.py summary                            prints short tables and summary figures
"""
import csv, glob, json, math, os, statistics as st, sys
from collections import Counter

DOCS = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../results")
# A cell takes, for each build, the fastest of the operations of pqb.c listed.
CELLS = {
    "k": [("keygen", ["keygen"]), ("encaps", ["parse+encaps"]), ("encaps, precomputed key", ["encaps_pre", "encaps"]),
          ("decaps", ["parse+decaps"]), ("decaps, precomputed key", ["decaps"]), ("keygen and decaps", ["keygen+decaps"])],
    "d": [("keygen", ["keygen"]), ("sign", ["import+sign"]), ("sign, parsed key", ["sign_once"]),
          ("sign, precomputed key", ["sign_ready", "sign_once"]), ("verify", ["verify"]),
          ("verify, precomputed key", ["verify_pre", "verify"])],
}
OPS = ",".join(dict.fromkeys(o for f in CELLS.values() for _, ops in f for o in ops))
ALGS = dict(kem512="ML-KEM-512", kem768="ML-KEM-768", kem1024="ML-KEM-1024", dsa44="ML-DSA-44", dsa65="ML-DSA-65",
            dsa87="ML-DSA-87")
MODES = {"warm": "warm", "coldL2": "out of L2", "memory": "from memory", "gap1ms": "after a pause"}
# Prefix of the builds, short name, name.
LIBS = [("vg011", "vg", "verified-garbage"), ("mlk21", "mlk", "mlkem-native"), ("mld21", "mld", "mldsa-native"),
        ("wolf594", "wolf", "wolfSSL"), ("liboqs", "oqs", "liboqs"), ("awslc", "aws", "AWS-LC"),
        ("formosa", "form", "formosa-libjade"), ("libcrux", "crux", "libcrux"), ("graviola", "grav", "Graviola"),
        ("boringssl", "bssl", "BoringSSL"), ("haclpulse", "hacl", "hacl-pulse"), ("purecrypto", "pure", "purecrypto"),
        ("symcrypt", "sym", "SymCrypt"), ("openssl", "ossl", "OpenSSL"), ("libsodium", "sodium", "libsodium"),
        ("gcrypt", "gcry", "libgcrypt"), ("nss", "nss", "NSS"), ("botan", "botan", "Botan"), ("circl", "circl", "CIRCL"),
        ("zigstd", "zig", "Zig"), ("integritychain", "fips", "fips203, fips204"), ("mbedtls", "mbed", "Mbed TLS"),
        ("rustcrypto", "rc", "RustCrypto"), ("gostd", "go", "Go"), ("libressl", "libre", "LibreSSL")]
ENCODED = {"keygen", "encaps", "decaps", "sign", "verify"}
FULL = 8  # builds with this many runs represent their library


def cells(dirs, cpu=""):
    """(cpu, mode, algorithm, cell) -> microseconds, and for each build the ratio of its time to ours in each run."""
    res = {}
    for f in sorted(f for d in dirs for f in glob.glob(d + "/*.txt")):
        t, r, lines = {}, 0, list(map(str.split, open(f, errors="replace")))
        idle = any(p[:2] == ["#", "idle"] for p in lines)
        for p in lines:
            if p[:1] == ["RUN"]:
                r = p[1]
            elif p[:1] == ["T"] and len(p) == 7:
                t.setdefault((p[1], p[2]), {}).setdefault(p[4], {}).setdefault(p[3], {})[r] = float(p[5])
        for (mode, alg), w in t.items():
            for cell, ops in CELLS[alg[0]]:
                best = {l: min((x[o] for o in ops if o in x), key=lambda v: st.median(v.values()), default=None)
                        for l, x in w.items()}
                if not (ours := best.pop("ours", None)):
                    continue
                c = res.setdefault((cpu, mode, alg, cell), {"libs": {}, "idle": {}})
                c.setdefault("alone" if idle else "long" if len(ours) >= FULL else "short", []).extend(ours.values())
                for l, x in best.items():
                    if x:
                        c["idle" if idle else "libs"].setdefault(l, []).extend(x[k] / ours[k] for k in x if k in ours)
    for c in res.values():
        # Runs with IDLE take the place of the other runs of a library.
        c["idle"] = {b: v for b, v in c["idle"].items() if len(v) >= FULL}
        again = tuple(l[0] for l in LIBS if any(b.startswith(l[0]) for b in c["idle"]))
        c["libs"] = {b: v for b, v in c["libs"].items() if not b.startswith(again)} | c["idle"]
        v = sorted(c["idle"] and c["alone"] or c.get("long") or c.get("short") or c["alone"])  # short series may sign fewer messages
        c["us"], c["least"] = v[len(v) // 8], v[0]
        c["forced"] = {l: c["libs"].pop(l) for l in list(c["libs"]) if "@" in l}  # this library with its target forced
    return res


def near(cs):
    """For each algorithm, the builds within 10% of the fastest other one in some cell."""
    res = {a: set() for a in ALGS}
    for (_, _, alg, _), c in cs.items():
        m = {l: st.median(v) for l, v in c["libs"].items()}
        res[alg] |= {l for l, x in m.items() if x <= 1.1 * min(m.values())}
    return res


def table(name, head):
    w = csv.writer(open(f"{DOCS}/{name}", "w"), delimiter="\t", lineterminator="\n", quoting=csv.QUOTE_NONE, quotechar=None)
    w.writerow(head)
    return w


def pooled(args):
    """CPU, state, algorithm, operation and cell, in the order of the tables."""
    for arg in args:
        cpu, dirs = arg.split("=")
        cs = cells(dirs.split(","), cpu) or sys.exit(f"no runs in {dirs}")
        yield from ((cpu, MODES[m], ALGS[a], op, cs[cpu, m, a, op]) for m in MODES for a in ALGS for op, _ in CELLS[a[0]]
                    if (cpu, m, a, op) in cs)


def tsv(args):
    head = ["cpu", "state", "algorithm", "operation", "this library, us", "runs", "fastest other", "its ratio", "ahead", "IDLE"]
    w = table("speed.tsv", head + [l[2] for l in LIBS])
    for *cell, c in pooled(args):
        med = {l: st.median(v) for l, v in c["libs"].items()}
        name = lambda b: next(l[2] for l in LIBS if b.startswith(l[0]))
        per = {name(x): x for x in sorted(med, key=lambda x: (len(c["libs"][x]) >= FULL, -med[x]))}
        b = min(per.values(), key=med.get)
        # Ahead: over 3% faster in the median and in four runs of five.
        ahead = [name(l) for l, v in c["libs"].items() if med[l] < 1 / 1.03 and 5 * sum(x < 1 / 1.03 for x in v) >= 4 * len(v)]
        w.writerow([*cell, f"{c['us']:.2f}", len(c["libs"][b]), name(b), f"{med[b]:.3f}",
                    "".join(ahead[:1]), "yes" if b in c["idle"] else ""]
                   + [f"{med[per[l[2]]]:.3f}" if l[2] in per else "" for l in LIBS])


def warm(args):
    w = table("warm.tsv", ["cpu", "algorithm", "operation", "us"])
    w.writerows([cpu, a, op, f"{c['least']:.2f}"] for cpu, s, a, op, c in pooled(args) if s == "warm" and "parsed" not in op)


def forced(args):
    w = table("forced512.tsv", ["cpu", "state", "algorithm", "operation", "us in 256 bits", "runs", "512 over 256"])
    w.writerows([*cell, f"{c['us']:.2f}", len(v), f"{st.median(v):.3f}"] for *cell, c in pooled(args)
                if (v := c["forced"].get("ours@3")))


def builds(_):
    def text(x):
        return "; ".join(f"{k}: {text(v)}" for k, v in x.items()) if isinstance(x, dict) else " ".join(x) if isinstance(x, list) else x

    w = table("builds.tsv", ["plug", "library", "version", "compiler", "flags x86-64", "flags AArch64", "other builds"])
    for f in sorted(glob.glob(f"{DOCS}/../compare/plugs/*/lib.json")):
        if "version" in (j := json.load(open(f))):
            tuned = [f"{k}: {text(x[k])}" for x in (j["flags"], j) for k in ("tuned", "shipped") if k in x]
            more = [n + (f" ({text(x)})" if (x := {k: v[k] for k in v if k != "api"}) else "") for n, v in j.get("variants", {}).items()]
            w.writerow([j["name"], j["library"], j["version"], text(j["compiler"]), j["flags"]["x86"], j["flags"].get("arm", ""),
                        "; ".join(more + tuned)])


def rows():
    return list(csv.DictReader(open(f"{DOCS}/speed.tsv"), delimiter="\t"))


gm = lambda v: math.exp(st.mean(map(math.log, v)))
us = lambda x: f"{x:.0f}" if x >= 100 else f"{x:.1f}"
times = lambda x: f"{x:.0f}×" if x >= 10 else f"{x:.1f}×" if x >= 1.5 else f"{x:.2f}×"
md = lambda head, body: "\n".join(["| " + " | ".join(head) + " |", "|:--|" + "--:|" * (len(head) - 1)]
                                  + ["| " + " | ".join(r) + " |" for r in body]) + "\n"


def summary(_):
    rs, fams = rows(), ("ML-KEM", "ML-DSA")
    cpus = list(dict.fromkeys(r["cpu"] for r in rs))
    pick = lambda s, f, c=None, ops=ENCODED: [r for r in rs if r["state"] == s and r["algorithm"].startswith(f)
                                              and r["operation"] in ops and c in (None, r["cpu"])]
    col = lambda v, k: [float(r[k]) for r in v if r[k]]
    print("Fastest other library over this library, encoded keys\n")
    print(md(["State before the call", *fams], [[s] + [times(gm(col(pick(s, f), "its ratio"))) for f in fams]
                                                for s in MODES.values()]))
    print(md(["Warm, by core"] + cpus, [[f] + [times(gm(col(pick("warm", f, c), "its ratio"))) for c in cpus] for f in fams]))
    print(f"cells {len(rs)}; another library ahead in the median {sum(float(r['its ratio']) < 1 for r in rs)}; "
          f"over 3% in four runs of five {sum(bool(r['ahead']) for r in rs)}; lowest {min(col(rs, 'its ratio')):.2f}; "
          f"runs {min(col(rs, 'runs')):.0f} to {max(col(rs, 'runs')):.0f}")
    print("ahead, by core and library:", dict(Counter((r["cpu"], r["ahead"]) for r in rs if r["ahead"])))
    for f in fams:
        print(f, "fastest other, warm, encoded keys:", dict(Counter(r["fastest other"] for r in pick("warm", f)).most_common()))
    at = {(r["cpu"], r["algorithm"], r["operation"]): float(r["this library, us"]) for r in rs if r["state"] == "warm"}
    print("\nMicroseconds, warm\n")
    print(md([""] + cpus, [[f"{a} {p}"] + [us(at[c, a, p]) for c in cpus] for a, k in (("ML-KEM-768", "k"), ("ML-DSA-65", "d"))
                           for p, _ in CELLS[k] if p not in ("keygen and decaps", "sign, parsed key")]))
    print("Encoded key over precomputed key, warm\n")
    for f, ps in zip(fams, (("encaps", "decaps"), ("sign", "verify"))):
        al = [a for a in ALGS.values() if a.startswith(f)]
        print(md([""] + al, [[p] + [times(gm([at[c, a, p] / at[c, a, p + ", precomputed key"] for c in cpus])) for a in al] for p in ps]))
    print("Library by library, warm; in brackets with precomputed keys, without key generation\n")
    kept = {"encaps, precomputed key", "decaps, precomputed key", "sign, precomputed key", "verify, precomputed key"}
    two = lambda f, l: (f"{times(gm(x))} ({times(gm(col(pick('warm', f, ops=kept), l)))})"
                        if (x := col(pick("warm", f), l)) else "")
    print(md(["Library", "Cores", *fams],
             [[l, str(len({r["cpu"] for r in rs if r[l]}))] + [two(f, l) for f in fams]
              for l in [x[2] for x in LIBS] if col(rs, l)]))


if __name__ == "__main__":
    cmd, *args = sys.argv[1:] or ["help"]
    steps = {"tsv": tsv, "warm": warm, "forced": forced} if args else {"builds": builds, "summary": summary}
    steps.get(cmd, lambda _: sys.exit(__doc__))(args)

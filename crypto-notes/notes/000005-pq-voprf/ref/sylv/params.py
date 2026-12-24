"""Loads params/suites.json under the names SPEC.md uses and recomputes the derived values."""
import json
import os
from types import SimpleNamespace as NS
import numpy as np
from . import arith, hashing

PATH = os.path.join(os.path.dirname(__file__), "..", "..", "params", "suites.json")
RAW = json.load(open(PATH))
KAPPA = 8
COS = arith.cos_table()
PLAIN, VERIFIABLE, BATCH = 0, 1, 2


def cdiv(a, b):
    return -(-a // b)


def load(name):
    j = next(s for s in RAW["suites"] if s["name"] == name)
    f = RAW["field"]
    ring = f["rings"][str(j["d"])]
    P = NS(name=name, id=j["id"], mode=j["mode"], N=j["deg"], n=j["n"], d=j["d"], m=j["m"], tau=j["tau"],
           G=j["cts"], n_main=j["n_main"], reps=j["reps"], f=j["fold"], q=int(j["q"]), e=j["e"],
           du=j["du"], dv=j["dv"], L=j["weight"], J=(j["j1"], j["j2"]), T2=(int(j["t1_sq"]), int(j["t2_sq"])),
           zb=(j["zb1"], j["zb2"]), Bd2=int(j["b_sq"]), Wd2=int(j["w_sq"]), CL2=int(j["lc_sq"]), Fh2=int(j["fh_sq"]),
           kappa_beta=j["kappa_beta"], pd=bytes.fromhex(j.get("pd", "00" * hashing.NH)))
    assert len(P.pd) == hashing.NH
    for lad in ("lad_r", "lad_w", "lad_y1", "lad_y2", "lad_beta"):
        setattr(P, lad, [tuple(map(int, s)) for s in j[lad]["steps"]])
    P.F = F = arith.Field(P.q, P.e, j["beta"])
    P.prf = arith.Prf(int(f["p"]), int(f["l"]), int(f["g"]), [int(x) for x in ring["t"]],
                      [int(x) for x in ring["t_prime"]], int(ring["y0"]))
    P.p, P.qb, P.s = P.prf.p, F.qb, P.N // P.d
    P.S = P.G * P.m * P.s
    P.n_c = 0 if P.mode == PLAIN else cdiv(P.S - P.n_main, P.f)
    P.t = arith.embed(P.prf.t, P.N)
    P.that = F.ntt(F.of(P.t))
    P.tinv = F.inv(P.that)
    P.tg = lambda kind, index=0: hashing.tg(P.id, kind, index)

    c = j["client"]
    C = P.client = NS(sys=hashing.SYS_CLIENT, D=1 << c["log_d"], k=c["k"], l=c["ell"], eta=c["eta"], gr=c["grind"])
    C.nr = cdiv(P.G * P.N * (P.n + P.tau * P.m) + sum(P.J), C.k)
    C.mu = next(u for u in range(1, 32) if C.nr + 2 * u <= 1 << u)
    C.D1, C.nq, C.no = C.k + C.l + 1, C.nr + 2 * P.e, C.nr + P.e
    C.nt = C.nq + C.eta

    c = j["pk"]
    K = P.key = NS(sys=hashing.SYS_KEY, D=1 << c["log_d"], k=c["k"], l=c["ell"], eta=c["eta"], gr=c["grind"],
                   rho=c["rho"], Jg=c["jg"], Tg2=int(c["tg2"]), zbg=c["zbg"],
                   lad_g=[tuple(map(int, s)) for s in c["lad_g"]["steps"]])
    tm, Hf = P.tau * P.m, P.N // 2
    K.Hf, K.ne = Hf, 2 * P.n * tm + tm * P.m + P.tau
    first = [0, 2 * P.n * tm, 2 * P.n * tm + P.m * tm, K.ne]
    assert len(c["groups"]) == 3
    K.groups = [NS(F2=g["f2"], fb=g["fb"], spectral=g["spectral"], nb=g["nb"], bd=g["bd"], lo=first[i], hi=first[i + 1])
                for i, g in enumerate(c["groups"])]
    spectral = [g for g in K.groups if g.spectral]
    K.g_off = K.ne * P.N
    K.y_off = K.g_off + Hf * len(spectral)
    K.bo = cdiv(K.y_off + K.Jg, K.k) * K.k
    K.nr = cdiv(K.bo + sum(g.fb for g in K.groups) + sum(g.nb * Hf for g in spectral), K.k)
    dg = K.k + K.l
    K.D1, K.DQ1 = dg + 1, 2 * dg + K.k
    K.ex = cdiv(K.DQ1 - K.D1, K.k)
    K.sh = [min((u + 1) * K.k, K.DQ1 - K.D1) for u in range(K.ex)]
    K.no = K.nr + K.rho * K.ex
    K.nq = K.no + K.rho
    K.nt = K.nq + K.eta
    K.Tm = np.array([[arith.T(COS, P.N, jj * (2 * i + 1)) if jj else 1 << KAPPA for jj in range(Hf)]
                     for i in range(Hf)], np.int64)

    # the redundant values in the file agree with the text
    pr = P.prf
    assert RAW["kappa"] == KAPPA and RAW["cos_t"] == COS
    assert pr.p - 1 == pr.l * pr.g and (pr.p.bit_length() + 7) // 8 == hashing.NP
    assert pow(pr.y0, P.d, pr.p) == pr.p - 1 and pr.pi(pr.t) == 0
    assert list(pr.Tobj.dot(np.array(pr.tp, dtype=object))) == [pr.p] + [0] * (P.d - 1)
    assert (j["s"], j["slots"], j["qb"], j["gen"]) == (P.s, P.S, P.qb, F.gen)
    assert j["psi"] and all(F.root(int(M)) == int(v) for M, v in j["psi"].items())
    assert (j["client"]["rows"], j["client"]["mu"]) == (C.nr, C.mu) and 2 * C.mu <= C.k
    assert (c["rows"], c["bit_row"]) == (K.nr, K.bo // K.k) and Hf % K.k == 0
    assert all((g["first"], g["count"]) == (h.lo, h.hi - h.lo) for g, h in zip(c["groups"], K.groups))
    assert all(len(g.bd) == P.d // 2 for g in spectral)
    for lad in [j[x] for x in ("lad_r", "lad_w", "lad_y1", "lad_y2", "lad_beta")] + [c["lad_g"]]:
        w = 1
        for z1, z2 in lad["steps"]:
            w = z1 * z1 * w + z2 * z2
        assert w == int(lad["W"])
    return P


NAMES = [s["name"] for s in RAW["suites"]]

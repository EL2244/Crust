"""python3 _margins.py FILE.json ... [WORD ...] [COUNT=VALUE ...] : levels and margins of the entries (see README).

level  = min over W of log2(W / bound(W)), with Adv(W) = W / 2^price put into the design's theorem, from one hash call up;
         terms that grow only with the capped number of runs are left out and given apart (the online error)
margin = level of the design - level of single-party ML-DSA-65 by its own proof, in the same cost model
"""
import glob
import json
import math
import os
import sys
from functools import lru_cache

import _model as model

HERE = os.path.dirname(os.path.abspath(__file__))
NEG = -1e9
BEYOND = 512.0  # price given to an instance that lies beyond the estimator's largest block size
CHALLENGE_BITS = {4: 192.76, 6: 225.35, 8: 257.01}  # log2 of the number of challenges, by the number of rows of A
DEPTH_NAMES = ("D", "Qd", "Dmax", "Dp")  # names that entries use for log2 of the depth in hash calls
STOCK = ("mlwe-65", "stmsis-65", "msis-65", "mldsa-65", "mldsa-65-suf")  # what a stock key rests on too
FREE_NAMES = ("eta", "Eta", "E", "Cx")  # free constants c of a split (x + y)^2 <= (1 + c) x^2 + (1 + 1/c) y^2


class Model:
    """A cost model: lattice prices, log2 gates of one call of SHA-3 and of AES, and NIST's limit on the depth in gates."""

    def __init__(self, table, hash_cost=0, cipher_cost=0, maxdepth=None):
        self.table, self.hash_cost, self.cipher_cost, self.maxdepth = table, hash_cost, cipher_cost, maxdepth
        self.quantum = maxdepth is not None
        self.depth = self.calls(hash_cost) if self.quantum else None
        self.partial = {}  # instance key: attacks of the estimator that gave no result

    def calls(self, cost):
        """log2 of the calls in sequence. Gates times depth of a call is 2^31, so that a search among 2^k values takes
        2^(k + 29) / MAXDEPTH gates, as NIST counts for AES."""
        return self.maxdepth - (31 - cost)

    def price(self, inst):
        row = self.table[model.key(inst)]
        return min(list(row.values()) + [BEYOND])


def models():
    """Core-SVP counts a hash call as one operation. NIST's lines give 2^18 classical gates for a call of SHA-3 and 2^15
    for AES. A quantum call of SHA-3 takes 2^21 gates at depth 2^10 (Jang et al., ePrint 2024/513, Table 11, rounded)."""
    p = json.load(open(os.path.join(HERE, "_data", "prices.json")))
    out = {
        "core": Model(p["core-classical"]),
        "rough": Model({k: {**v, **{"estimator " + a: x for a, x in p["estimator-rough"].get(k, {}).items()}} for k, v in p["core-classical"].items()}),
        "gates": Model(p["estimator-default"], 18, 15),
        "q40": Model(p["estimator-default-q"], 21, 19, maxdepth=40),
        "q64": Model(p["estimator-default-q"], 21, 19, maxdepth=64),
    }
    for name, setting in (("rough", "rough"), ("gates", "default"), ("q40", "default-q"), ("q64", "default-q")):
        out[name].partial = p.get("partial", {}).get(setting, {})
    return out


def lsum(xs):
    """log2 of a sum of powers of two."""
    top = max(xs, default=NEG)
    return NEG if top <= NEG else top + math.log2(sum(2.0 ** (x - top) for x in xs))


def weak(d):
    """The constant of weak tests at depth 2^d (proofs/adaptive-quantum-kem.md)."""
    x = d * math.log(2) / 2
    return 1 + (min(j * math.sinh(x / j) / math.sqrt(math.cosh(x / j)) for j in range(1, 60)) if d > 0 else 0)


def subsets(n, k):
    """The number of subsets of at most k among n."""
    return sum(math.comb(int(n), j) for j in range(int(k) + 1))


FUNCS = {"weak": weak, "subsets": subsets,
         "nested": lambda n, f, t: sum(math.comb(int(n), c) * subsets(n - c, t - c - 1) for c in range(int(f) + 1)),
         "log2": lambda x: math.log2(x) if x > 0 else NEG, "binom": lambda a, b: math.comb(int(a), int(b)),
         "sqrt": math.sqrt, "max": max, "min": min, "ln": math.log, "log": math.log, "exp": math.exp,
         "ceil": math.ceil, "floor": math.floor, "abs": abs, "int": int, "__builtins__": {}}


@lru_cache(maxsize=None)
def _code(expr):
    return compile(expr, "<entry>", "eval")


def ev(expr, env):
    return float(expr) if isinstance(expr, (int, float)) else float(eval(_code(expr), FUNCS, env))


def total(loss, env):
    return sum(ev(x, env) for x in (loss or {}).values())


class Pricer:
    def __init__(self, instances, designs, m, root_rule=False):
        """With root_rule, work W buys an advantage of sqrt(W / 2^price) against a decision problem."""
        self.instances, self.designs, self.m, self.root_rule = instances, designs, m, root_rule

    def search(self, bits, w, cost):
        """Generic search for one of 2^bits values: classical, or Grover under the depth limit."""
        q = w - cost
        return (2 + q + min(q, self.m.calls(cost)) if self.m.quantum else q) - bits

    def collision(self, bits, w):
        q = w - self.m.hash_cost
        return (3 + 2 * q + min(q, self.m.depth) if self.m.quantum else 2 * q - 1) - bits

    def lattice(self, inst, w, self_target):
        a = [(w - self.m.price(inst)) / (2 if self.root_rule and inst["kind"] not in ("MSIS", "SIS") else 1)]
        if self_target:  # SelfTargetMSIS also falls to a search on the challenge
            a.append(self.search(CHALLENGE_BITS[inst["rows"]], w, self.m.hash_cost))
        return lsum(a)

    def standard(self, name, w):
        """The best known attacks on a standardized primitive."""
        if name.startswith("AES-"):
            return self.search(int(name[4:]), w, self.m.cipher_cost)
        if name.startswith("SHA"):
            bits, kind = name.split("-")[-2:]
            return self.collision(int(bits), w) if kind == "collision" else self.search(int(bits), w, self.m.hash_cost)
        strong = name.endswith("-suf")
        parts = model.STANDARD[name[:-4] if strong else name]
        a = [self.lattice(i, w, p == "stmsis") for p, i in parts.items() if p != "msis" or strong]
        if self.root_rule and name.startswith("ML-DSA"):  # forging is a search problem
            a = [min(x, 0) * (2 if p == "mlwe" else 1) for x, p in zip(a, parts)]
        return lsum(a + [self.search(256, w, self.m.hash_cost)])  # and a search for the 32-byte seed of the key

    def adv(self, name, w):
        """log2 of the assumed advantage against the instance at work 2^w."""
        inst = self.instances[name]
        if inst["kind"] == "SYM":
            f = self.collision(inst["bits"], w) if inst["type"] == "collision" else self.search(inst["bits"], w, self.m.hash_cost)
        elif inst["kind"] == "STD":
            f = self.standard(inst["name"], w)
        else:
            f = self.lattice(inst, w, inst.get("self_target", False))
        return min(0.0, f)

    def is_partial(self, name):
        inst = self.instances.get(name)
        return bool(inst) and inst["kind"] not in ("STD", "SYM") and model.key(inst) in self.m.partial

    def find(self, ref, env, strong=False):
        want = "QROM" if self.m.quantum else "ROM"
        hits = [d for d in self.designs if ref in (d.get("entry"), d["id"]) and d["model"] == want]
        hits = [d for d in hits if is_strong(d) == strong] or hits
        same = [d for d in hits if all(d["setting"].get(k) == env.get(k) for k in ("T", "N"))]
        return (same or hits)[0]

    def env(self, d, w, over):
        """The numbers of an entry at work 2^w. Counts named under online are queries of the attacker, each of which
        costs it at least a hash call. With w = None they stand at their caps."""
        env = {**d.get("setting", {}), **d.get("counts", {}), **over}
        env = {k: v for k, v in env.items() if isinstance(v, (int, float))}
        env["Qh"] = 0.0 if w is None else max(0.0, w - self.m.hash_cost)
        for k in d.get("online", ["Qs"]) if w is not None else []:
            if k in env:
                env[k] = min(env[k], env["Qh"])
        for k in DEPTH_NAMES:
            env[k] = min(env["Qh"], self.m.depth) if self.m.quantum else 0.0
        for k, x in d.get("let", {}).items():
            env[k] = ev(x, env)
        return env

    def join(self, d, items, env):
        """items: (label, outer loss, inner value, under the free Renyi step, outside the square root)."""
        orders = [None]
        if d.get("renyi_fn"):
            lo, hi = d.get("renyi_range", [2, 2 ** 16])
            orders = [lo * 2 ** (i / 2) for i in range(int(2 * math.log2(hi / lo)) + 1)]
        split = any(k in env for k in FREE_NAMES)  # the entry has opened its square itself
        best = None
        for a in orders:
            r = ev(d["renyi_fn"], {**env, "a": a}) if a else 0.0
            vals = [(loss + ((r + x) * (a - 1) / a if under and a else x), label, root and not split)
                    for label, loss, x, under, root in items]
            s = lsum([v for v, _, root in vals if not root])
            if any(root for _, _, root in vals):
                s = 2 * lsum([s / 2] + [v / 2 for v, _, root in vals if root])
            if best is None or s < best[0]:
                best = (s, [(v, label) for v, label, _ in vals])
        return best

    def bound(self, d, w, over, only=None):
        """log2 of the part of the bound that grows with the work 2^w, and its items. only is None, "core" (lattice and
        signature terms of the core), or a tuple of names of terms that are left out."""
        free = [k for k in FREE_NAMES if k in {**d.get("setting", {}), **d.get("counts", {})}]
        runs = [self._bound(d, w, {**over, **{k: x for k in free}}, only) for x in (range(-24, 25, 3) if free else [0])]
        return min(runs, key=lambda r: r[0])

    def _bound(self, d, w, over, only):
        env, items = self.env(d, w, over), []
        for t in d.get("terms", []):
            name, at = t["instance"], w + ev(t.get("runs", 0), env)
            if name.startswith("design:"):  # another design as a black box, with the counts that this one gives it
                inner = self.find(name[7:], env, t.get("strong", False))
                x, parts = self.bound(inner, at, {k: ev(v, env) for k, v in t.get("with", {}).items()}, only)
                if x <= NEG:
                    continue
                x, name = min(0.0, x), max(parts)[1]
            elif only == "core" and t["role"] != "core" or isinstance(only, tuple) and name in only:
                continue
            else:
                x = self.adv(name, at)
            items.append((name, total(t.get("loss"), env), ev(t.get("power", 1), env) * x + total(t.get("loss_in"), env),
                          t.get("under_renyi"), t.get("root")))
        for h in d.get("hash", []) if only != "core" else []:
            name = "hash: " + h.get("short", "hash queries")
            if "part_of" not in h and not (isinstance(only, tuple) and name in only):
                items.append((name, total(h.get("under"), env),
                              min(0.0, ev(h["log2"], env)) + total(h.get("under_in"), env), h.get("under_renyi"), h.get("root")))
        return self.join(d, items, env)

    def level(self, d, over=None, only=None, power=1):
        """(level, work at which it is reached, the term that binds, work at which the bound reaches 1). With power = 2
        the level is work over the square of the bound."""
        over, start = over or {}, self.m.hash_cost
        caps = self.env(d, None, over)
        kinks = [caps[k] + start for k in d.get("online", ["Qs"]) if k in caps] + [start + (self.m.depth or 0)]
        seen = {}

        def at(w):
            if w not in seen:
                seen[w] = self.bound(d, w, over, only)
            return seen[w]
        if at(start)[0] <= NEG:
            return None
        w = start
        while at(w)[0] < 0 and w < 600:
            w += 6
        lo, hi = max(start, w - 6), w
        while hi - lo > 0.02:  # the work at which the bound reaches 1
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if at(mid)[0] < 0 else (lo, mid)
        for k in kinks:
            if k < hi:
                at(k)
        ratio = lambda w: w - power * min(0.0, at(w)[0])
        best = min(seen, key=ratio)
        for step in (3, 1.5, 0.75, 0.25):
            best = min((x for x in (best - step, best, best + step) if start <= x <= hi), key=ratio)
        return ratio(best), best, max(at(best)[1])[1], hi

    def online(self, d, over=None):
        """log2 of the terms that grow only with the capped counts, at their caps."""
        env = self.env(d, None, over or {})
        items = [("stat", total(h.get("under"), env), min(0.0, ev(h["log2"], env)) + total(h.get("under_in"), env),
                  h.get("under_renyi"), h.get("root")) for h in d.get("stat", [])]
        items += [("inner", total(t.get("loss"), env), self.online(self.find(t["instance"][7:], env, t.get("strong", False)), {
            k: ev(x, env) for k, x in t.get("with", {}).items()}), False, False) for t in d["terms"] if t["instance"].startswith("design:")]
        return self.join(d, items, env)[0]

    def plateau(self, d, over=None):
        """log2 of the terms that the reduction's own fixed work adds, where the entry states that work."""
        env = self.env(d, None, over or {})
        return lsum([total(t.get("loss"), env) + self.adv(t["instance"], ev(t["work"], env) + self.m.hash_cost)
                     for t in d.get("fixed_work", [])])

    def price(self, name):
        """The level of a lone term on the instance."""
        return self.level({"terms": [{"instance": name, "role": "core"}]})[0]


def is_strong(d):
    return d.get("strong", any(x in d["notion"].lower()[:40] for x in ("suf", "strong")))


def load(files):
    instances, designs, seen = {}, [], []
    for f in files:  # a file may go on in parts: further.json has further-1.json and further-2.json
        seen += [g for g in map(os.path.abspath, sorted(glob.glob(f[:-5] + "-[0-9].json")) + [f]) if g not in seen]
    for f in seen:
        j = json.load(open(f))
        for name, i in j.get("instances", {}).items():
            if i["kind"] == "MSIS" and ("challenge_bits" in i or "selftarget" in i.get("text", "").lower()[:60]):
                i.setdefault("self_target", True)
            instances[name] = i
        for d in j.get("designs", []):
            for cell in d.get("cells") if "setting" not in d else [d["setting"]]:
                fill = lambda items: [dict(t, instance=t["instance"].format(**cell)) for t in items]
                designs.append(dict(d, setting=cell, terms=fill(d.get("terms", [])), fixed_work=fill(d.get("fixed_work", []))))
    return instances, designs


@lru_cache(maxsize=None)
def yardstick(p, strong):
    d = next(d for d in p.designs if d["id"] == ("mldsa-65-suf" if strong else "mldsa-65")
             and (d["model"] == "QROM") == p.m.quantum)
    return p.level(d)[0]


def row(d, pricers, over=None, parts=True):
    out = {}
    for name in (("q40", "q64") if d["model"] == "QROM" else ("core", "rough", "gates")):
        p = pricers[name]
        level, at, binds, void = p.level(d, over)
        base = yardstick(p, is_strong(d))
        out[name] = {"level": level, "base": base, "margin": level - base, "binds": binds, "at": at, "void": void,
                     "online": p.online(d, over), "plateau": p.plateau(d, over), "partial": p.is_partial(binds)}
        if parts:
            out[name].update({"core": p.level(d, over, "core"), "added": p.level(d, over, STOCK + (binds,))})
    return out


if __name__ == "__main__":
    files = [a for a in sys.argv[1:] if a.endswith(".json")]
    over = {k: float(v) for k, v in (a.split("=") for a in sys.argv[1:] if "=" in a)}
    want = [a for a in sys.argv[1:] if a not in files and "=" not in a]
    instances, designs = load(files)
    pricers = {name: Pricer(instances, designs, m) for name, m in models().items()}
    f = lambda x: "-" if x <= NEG else "%.1f" % x
    for d in designs:
        tag = "%s@%s/%s/%s%s" % (d.get("entry") or d["id"], d["setting"].get("T"), d["setting"].get("N"), d["model"], "/strong" if is_strong(d) else "")
        if want and not any(w in tag for w in want):
            continue
        try:
            print(tag, "|", " | ".join("%s %.1f (%+.1f) binds %s at %.0f; void at %.1f; added %s; online %s; plateau %s" % (
                name, r["level"], r["margin"], r["binds"], r["at"], r["void"],
                "%+.1f %s" % (r["added"][0] - r["base"], r["added"][2]) if r["added"] else "-", f(r["online"]), f(r["plateau"]))
                for name, r in row(d, pricers, over).items()), flush=True)
        except (KeyError, IndexError) as e:
            print(tag, "| no price or entry for", e, flush=True)

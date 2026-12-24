"""The parties of section 2 (Table B): the host goes first, two leaves with no proof, and sent challenges."""
from _kept_inputs import *


def pads(gid, l, sd, count): return np.frombuffer(hashlib.shake_256(b"pad" + gid + bytes([l]) + sd).digest(3072*count), np.uint16).astype(np.int64).reshape(count, 1536) % 1024
def place(d, kind, j, k): return j*d["b"] + k if d["form"] == "two" else 1 + 2*(j*d["b"] + k) + (kind == "rule")      # the digest of the block stands at 0
def count(d): return d["K"]*d["b"] if d["form"] == "two" else 1 + 2*d["K"]*d["b"]
def slot(d, j, k): return j % d["nw"]*d["b"] + k
def beside(g, bare, hi=0): return [bare, hi + 0*bare] + [0*bare]*(g.T - 2)
def sums(net, g, total): return Tree(net, [net.leaf("sum", g.gid, 0, 0, j, v, b"") for j, v in enumerate(total)])


class Rime(Signer):
    band = None      # a wider band of soft outcomes, for the plays that need one

    @step("form", "K", "b", "nw", "options")
    def join(s, **d):
        g = s.g
        base(d["form"] in ("proved", "two", "sent") and not d["options"] and g.T < d["K"] and d["b"] >= 1 and 1 <= d["nw"] <= 4 and d["K"]*d["b"] <= g.top and (d["form"] != "sent" or d["b"] == 1))
        if d["form"] == "two":
            s.need(two_leaves=d["b"] == 2, room=g.M > 2)
        s.d = d
        return True

    @step()
    def offer(s):
        hd = s.net.h("handle", s.fresh(48))
        s.states[hd] = dict(role=None, stage=0)
        return hd

    def take(s, hd, role, stage):
        st, once = s.states.get(hd), "once " + dict(remote=("commit", "reveal", "sign", "respond"), host=("commit", "host reveal", "pick", "prove"))[role][stage]
        base(st and (stage == 0 or st["role"] == role) and st["stage"] >= stage)
        s.need(**{once: st["stage"] == stage})
        if s.keeps(once):
            del s.states[hd]
        st.update(role=role, stage=stage + 1)
        return st

    def members(s, S): return len(S) == s.g.T and list(S) == sorted(set(S)) and set(S) <= set(range(1, s.g.N + 1)) and s.i in S
    def spot(s, d, kind, j, k):
        """The position of a leaf under rt. An address outside the sizes of the description has none."""
        s.need(address_range=k < s.d["b"])
        return place(d, kind, j, k)

    def wanted(s, d, want): return len({j % d["nw"] for j in want}) == len(want) if d["form"] == "proved" else len(want) <= 4

    def bind(s, st, S, h, cms, nm, rt, sr, msg, mu):
        s.need(approval=msg in s.net.approved)
        mu = s.g.mu(msg) if s.keeps("mu") or mu is None else mu
        st.update(S=S, h=h, cms=cms, nm=nm, rt=rt, sr=sr, mu=mu, ssid=s.net.h("session", s.g.gid, mu, S, h, cms, nm, rt, sr))

    def unpad(s, st, sds, rule):
        rest = [l for l in st["S"] if l != st["h"]]
        base(len(sds) == len(rest))
        s.need(**{rule: lambda: all(s.net.h("commit", s.g.gid, l, x) == c for l, x, c in zip(rest, sds, st["cms"]))})
        return sum((pads(s.g.gid, l, x, s.d["K"]) for l, x in zip(rest, sds)), np.zeros((s.d["K"], 1536), np.int64))

    def mask(s, l, lb, j): return K.stream(s.g.pair[min(l, s.i), max(l, s.i)], "mask", lb, j).integers(0, Q, 1280)*(1 if l > s.i else -1)

    def answer(s, st, y, j, firm):
        g, c = s.g, ball(st["cts"][j])
        x = g.share(s.i, st["S"])
        if not s.corrupt:
            s.net.answered(y, c, (g.L*y[:1280] + times(c, x[:1280])) % Q, x[:1280])
            s.net.events |= {"not firm"} if not firm else {"other share"} if (x != np.rint(g.L*st["t"].x)).any() else set()
        return (y[:1280] + times(c, x[:1280])*pow(g.L, -1, Q) + sum(s.mask(l, st["lb"], j) for l in st["S"] if l != s.i)) % Q

    # ---- a remote signer ----
    @step("hd", "salt")
    def commit(s, hd, salt):
        st, g = s.take(hd, "remote", 0), s.g
        tk = s.draw("token", hd, salt)
        y = [np.rint(K.stream(s.kappa, "nonce", tk, j).standard_normal(2816)*np.sqrt(g.var)).astype(np.int64) for j in range(s.d["K"])]
        sd = s.draw("sd", tk, size=48)
        s.states[hd] = st | dict(tk=tk, y=y, sd=sd, cm=s.net.h("commit", g.gid, s.i, sd, owner=s.i))
        return dict(cm=s.states[hd]["cm"], sw=(np.array([cell(g.image(v)) for v in y]) + pads(g.gid, s.i, sd, s.d["K"])) % 1024)

    @step("hd", "S", "h", "cms", "nm", "rt", "sr", "msg", "mu?")
    def reveal(s, hd, S, h, cms, nm, rt, sr, msg, mu=None):
        st = s.take(hd, "remote", 1)
        base(s.members(S) and ((h, nm, rt) == (None,)*3) == (s.d["form"] == "sent"))
        if h is not None:
            s.need(host_in_set=h in S, not_host=h != s.i)
        rest = [l for l in S if l != h]
        base(len(cms) == len(rest) and s.i in rest)
        s.need(own_digest=cms[rest.index(s.i)] == st["cm"])
        s.bind(st, S, h, cms, nm, rt, sr, msg, mu)
        s.net.opens(st["cm"])
        st.setdefault("t0", s.net.tick())
        s.states[hd] = st | dict(t=s.tester(s.g.share(s.i, S)/s.g.L, s.g.var, s.g.M, False, 0, 0))
        return st["sd"]

    @step("hd", "cts", "lb?")
    def sign(s, hd, cts, lb=None):
        st = s.take(hd, "remote", 2)
        base(len(cts) == s.d["K"] and all(len(x) == 48 for x in cts))
        lb = s.net.h("challenges", st["ssid"], cts) if s.keeps("lb") or lb is None else lb
        coin = lambda j: K.stream(s.kappa, "coin", st["tk"], lb, j).exponential()
        flags = [x != NONE and (ST.admissible(ps, ball(x)) or not s.keeps("filter")) and s.outcome(st["t"], st["y"][j], coin(j), np.zeros(257, np.int64), x, False) == "firm" for j, x in enumerate(cts)]
        s.states[hd] = st | dict(cts=cts, lb=lb, flags=flags)
        return [bool(f) for f in flags]

    @step("hd", "want", "sds", "sums", "ks", "cells", "rules", "pf", "form?", "rows?")
    def respond(s, hd, want, sds, sums, ks, cells, rules, pf, form=None, rows=None):
        st, g, out, todo = s.take(hd, "remote", 3), s.g, {}, []
        d = s.d if s.keeps("form") or form is None else s.d | form
        base(list(want) == sorted(set(want)) and all(0 <= j < d["K"] for j in want) and set(sums) == set(want) and set(ks) == (set() if d["form"] == "sent" else set(want)))
        s.need(wanted_again=s.wanted(d, want))
        base(set(cells) == {(j, m) for j, k in ks.items() for m in (range(k + 1) if d["form"] == "proved" else [k])})
        pad, h, nm = s.unpad(st, sds, "seeds"), st["h"], st["nm"]
        for j in want:
            bare = (s.leaf("sum_path", st["sr"], d["K"], j, "sum", 0, 0, j, sums[j], 1536, 1024) - pad[j]) % 1024
            k, seen = ks.get(j, 0), set()
            base(k >= 0)
            s.need(leaf_range=k < d["b"])
            for m in range(k + 1) if d["form"] == "proved" else [k]:
                hi = 0 if d["form"] == "sent" else s.leaf("cell_path", st["rt"], count(s.d), s.spot(s.d, "cell", j, m), "cell", h, nm, (j, m), cells.get((j, m)), 1536, 1024)
                x, pick = g.run(st["mu"], g.point(beside(g, bare, hi)))
                s.need(repeats=not seen & set(x))
                seen |= set(x)
                if pick and d["form"] == "proved" and (m < k and s.keeps("no before") or m == k != d["b"] - 1 and s.keeps("yes at stop")):
                    todo.append(((j, m), pick[1], "no" if m < k else "yes"))
            s.need(kept_value=pick and pick[1] == st["cts"][j])
        if not s.keeps("own picks") and rows is not None:
            todo = [(a, rows.get(a, ct), said) for a, ct, said in todo]
        base(set(rules) == {a for a, _, _ in todo} and bool(pf) == bool(todo))
        if todo:
            s.under("block_path", st["rt"], count(d), 0, pf["digest"], pf)
            s.proof(pf, st["ssid"], h, nm, False, [(a, slot(d, *a), s.leaf("rule_path", st["rt"], count(d), s.spot(d, "rule", *a), "rule", h, nm, a, rules[a], 257, P), ct, said) for a, ct, said in todo])
        for j in want:
            if st["flags"][j] or not s.keeps("own flag"):
                out[j] = s.answer(st, st["y"][j], j, st["flags"][j])
                if not s.corrupt:
                    x = picks(s.net, g, s.d, st, j, st["t0"], s.i, True).get(st["cts"][j])
                    s.net.events |= {"choice"} if x is None else {"old"} if s.net.asked.get(x, np.inf) <= st["t0"] else set()
        return out

    # ---- the host ----
    def pieces(s, st, t, tk, d):
        """Nonces, exponentials, cells and rules. A cheater puts others in their place."""
        at = [(j, k) for j in range(d["K"]) for k in range(d["b"])]
        y, E, r = t.draw(len(at), tk, lambda m: at[m] if s.net.on("draw labels") else at[m][:1])
        return {a: dict(y=y[m], E=E[m], r=r[m], hi=cell(s.g.image(y[m]))) for m, a in enumerate(at)}

    def plant(s, st):
        """Leaves and tree from the pieces of the state."""
        net, g, d, own = s.net, s.g, s.d, None if s.corrupt else s.i
        leaves = [bytes(32)]*count(d)
        if d["form"] == "proved":
            st["u"] = s.masks(st["tk"], 0, d["nw"]*d["b"])
            leaves[0] = st["digest"] = net.leaf("block", g.gid, s.i, st["nm"], 0, (st["u"], None), b"", own)
        for a, p in st["p"].items():
            for kind, v in (("cell", p["hi"]),) + ((("rule", (p["r"] - st["u"][p.get("slot", slot(d, *a))]) % P),) if "u" in st else ()):
                p[kind] = dict(v=v, salt=s.draw("salt", kind, st["tk"], a), pos=place(d, kind, *p.get("put", a)))
                leaves[p[kind]["pos"]] = p[kind]["leaf"] = net.leaf(kind, g.gid, s.i, st["nm"], p.get("at", a), v, p[kind]["salt"], own)
        st["tree"] = Tree(net, leaves)
        st["rt"] = st["tree"].root

    @step("hd", "salt", "S")
    def hcommit(s, hd, salt, S):
        st, g, d = s.take(hd, "host", 0), s.g, s.d
        base(d["form"] != "sent" and s.i in S)
        s.need(host_set=s.members(S))
        tk = s.draw("token", hd, salt)
        t = s.tester(g.share(s.i, S)/g.L, g.var, g.M, False, *((2**-16, s.band or 2**-15 + g.nu2/2) if d["form"] == "proved" else (0, 0)))
        st.update(tk=tk, t=t, S=S, nm=s.net.h("name", tk))
        st["p"] = s.pieces(st, t, tk, d)
        s.plant(st)
        s.states[hd] = st
        return dict(nm=st["nm"], rt=st["rt"])

    @step("hd", "S", "h", "cms", "nm", "rt", "sr", "total", "msg", "mu?")
    def hreveal(s, hd, S, h, cms, nm, rt, sr, total, msg, mu=None):
        st = s.take(hd, "host", 1)
        s.need(same_set=S == st["S"], host_is_me=h == s.i, own_root=(nm, rt) == (st["nm"], st["tree"].root))
        base(s.i in S and len(cms) == len(set(S) - {h}) and total.shape == (s.d["K"], 1536) and vector(total.ravel(), total.size, 1024))
        s.need(sum_root=lambda: sums(s.net, s.g, total).root == sr)
        own = st["nm"]
        s.bind(st, S, h, cms, nm, rt, sr, msg, mu)
        s.states[hd] = st | dict(total=total, own=own)
        return True

    @step("hd", "sds")
    def pick(s, hd, sds):
        st, g, d = s.take(hd, "host", 2), s.g, s.d
        bare, cts, stop = (st["total"] - s.unpad(st, sds, "seeds_at_pick")) % 1024, [NONE]*d["K"], {}
        for (j, k), p in st["p"].items():
            if j not in stop:
                p["ct"] = (g.run(st["mu"], g.point(beside(g, bare[j], p["hi"])))[1] or (0, None))[1]
                if p["ct"]:
                    E = p["E"] if d["form"] == "proved" else K.stream(s.kappa, "coin", st["tk"], st["ssid"], j, k).exponential()
                    p["out"] = s.outcome(st["t"], p["y"], E, p["r"], p["ct"], d["form"] == "proved")
                    if p["out"] != "no":
                        stop[j], cts[j] = k, p["ct"]
        s.states[hd] = st | dict(cts=cts, stop=stop, lb=s.net.h("challenges", st["ssid"], cts))
        return cts

    def show(s, st, kind, a):
        p = st["p"][a][kind]
        s.net.opens(p["leaf"])
        return dict(v=p["v"], salt=p["salt"], path=st["tree"].path(p["pos"]))

    @step("hd", "want")
    def prove(s, hd, want):
        st, d = s.take(hd, "host", 3), s.d
        base(list(want) == sorted(set(want)) and all(0 <= j < d["K"] for j in want))
        s.need(wanted=s.wanted(d, want))
        p, stop = st["p"], st["stop"]
        want = [j for j in want if j in stop and (p[j, stop[j]]["out"] == "firm" or not s.keeps("firm"))]
        rows = [(j, k) for j in want for k in range(stop[j] + 1) if d["form"] == "proved" and p[j, k]["ct"] and k < d["b"] - 1]
        said = [(a, slot(d, *a), p[a]["rule"]["v"], p[a]["ct"], K.verdict(p[a]["r"], ball(p[a]["ct"]))) for a in rows]
        for a, k, v, _, _ in said:
            s.net.unmasked(st["digest"], k, a, v, p[a]["r"])
        return dict(ks={j: stop[j] for j in want}, cells={(j, k): s.show(st, "cell", (j, k)) for j in want for k in (range(stop[j] + 1) if d["form"] == "proved" else [stop[j]])},
                    rules={a: s.show(st, "rule", a) for a in rows}, z={j: s.answer(st, p[j, stop[j]]["y"], j, p[j, stop[j]]["out"] == "firm") for j in want},
                    pf=dict(digest=st["digest"], path=st["tree"].path(0), pi=s.net.prove(st["digest"], st["ssid"], s.i, st["own"], False, said, SIZES)) if rows else None)


def picks(net, g, d, st, j, t, me, choice):
    """From the log at time t, under the digests and roots of the session: the values on which the proof lets a response leave (choice), or the picks of all leaves. Gives value -> input."""
    rest, out, seen, last = [l for l in st["S"] if l != st["h"]], {}, set(), None
    sds, total = [net.pre(c, t, me) for c in st["cms"]], net.read(st["sr"], j, depth(d["K"]), "sum", g.gid, 0, 0, j, t, me)
    if total is None or not all(x and x[:3] == ("commit", g.gid, l) for l, x in zip(rest, sds)):
        return out
    bare = (total - sum(pads(g.gid, l, x[3], d["K"])[j] for l, x in zip(rest, sds))) % 1024
    read = lambda kind, a, pos: net.read(st["rt"], pos, depth(count(d)), kind, g.gid, st["h"], st["nm"], a, t, me)
    for k in range(min(d["b"], 2, int(g.M)) if d["form"] == "two" and choice else d["b"]):      # with no proof, cheaters may pick among M values at most
        hi = 0 if d["form"] == "sent" else read("cell", (j, k), place(d, "cell", j, k))
        x, pick = g.run(st["mu"], g.point(beside(g, bare, hi)), log=False) if hi is not None else ((), None)
        if d["form"] != "proved" or not choice:
            out |= {pick[1]: x[pick[0]]} if pick else {}
            continue
        if hi is None or seen & set(x):
            break
        seen, last = seen | set(x), {pick[1]: x[pick[0]]} if pick else {}
        block, v = read("block", 0, 0), read("rule", (j, k), place(d, "rule", j, k))
        if pick and (block is None or v is None or K.verdict((v + block[0][slot(d, j, k)]) % P, ball(pick[1])) != "no"):
            return last
    return out or last or {}
